"""A launchd SIGTERM stop must settle its managed turn and finish inside the watchdog leash.

Observed on a launchd-managed gateway (2026-12-09): a ``launchctl bootout`` arrived while a kanban turn ran an
in-process ``terminal`` call (187s in). ``restart_drain_timeout: 180`` was capped to 50s under the
per-user launchd clamp (ExitTimeOut 60), the drain waited all 50s on that managed turn, the settle
phase got 0s ("23 authority task(s) did not settle within 0s"), and the teardown got the 8s left before
the 58s leash. On this gateway the teardown does not fit in 8s: the api_server disconnect hits its 5s
bound on every stop and ~5s more pass before the first adapter disconnect. The watchdog hard-exited.

Each case drives the real ``GatewayRunner.stop()`` with that shape: a managed turn that settles only
after its Stop (``ACK_S``, inside STOP_ACK_SECONDS), an api_server adapter whose disconnect never
completes (the real bounded teardown times it out), and an idle cached agent whose cleanup takes
``CLEANUP_S``. pytest never arms the watchdog, so each stop is measured against the leash it would
have been armed with. A managed turn is not in ``_running_agents``; the drain logs must still count it.
"""

import asyncio
import logging
import threading
import time
from unittest.mock import patch

import pytest

import gateway.run as gateway_run
import gateway.run_runtime as run_runtime
import gateway.run_shutdown as run_shutdown
import gateway.session_runtime_workers as runtime_workers
from browser import session_lifecycle as bt_lifecycle
from gateway.config import Platform
from tests.gateway.restart_test_helpers import RestartTestAdapter, make_restart_runner

EXIT_TIMEOUT_S = 60.0  # live `launchctl print gui/501/ai.hermes.gateway-main` -> exit timeout = 60
ACK_S = 8.0
CLEANUP_S = 5.0


class _ApiServerAdapter(RestartTestAdapter):
    """The api_server shape seen live: ``disconnect`` never returns, so the bounded teardown times out."""

    async def disconnect(self):
        await asyncio.Event().wait()


class _ManagedTurn:
    """A kanban turn executing under the session authority: it settles ACK_S after its Stop."""

    def __init__(self):
        self.stopped_at = None
        self.settled_at = None
        self.settled = asyncio.Event()

    def live(self, _runner=None) -> int:
        return 0 if self.settled.is_set() else 1

    def stop(self, _runner, reason=None) -> int:
        if self.stopped_at is None and not self.settled.is_set():
            self.stopped_at = time.monotonic()
            asyncio.get_running_loop().call_later(ACK_S, self._settle)
        return self.live()

    def _settle(self):
        self.settled_at = time.monotonic()
        self.settled.set()


def _launchd_gateway_runner(monkeypatch, tmp_path, drain: float):
    runner, telegram = make_restart_runner()
    runner._restart_drain_timeout = drain
    runner._stop_requested_by_signal = True  # bootout / kickstart -k / pkill (run_bootstrap.py)
    runner._launchd_exit_timeout_s = EXIT_TIMEOUT_S
    runner.adapters[Platform.API_SERVER] = _ApiServerAdapter()
    runner._agent_cache = {"agent:main:telegram:group:-1001234567890:2": (object(), None)}
    runner._agent_cache_lock = threading.Lock()

    async def _slow_idle_cleanup(agent, *, context="", session_key=None):
        await asyncio.sleep(CLEANUP_S)

    runner._cleanup_agent_resources_off_loop = _slow_idle_cleanup

    turn = _ManagedTurn()
    settle_task = None

    def _authorities(_runner):
        nonlocal settle_task
        if settle_task is None:
            settle_task = asyncio.get_running_loop().create_task(turn.settled.wait())
        return [type("Authority", (), {"sessions": {}, "_pending_retry_tasks": [settle_task],
                                       "_bot_receipt_tasks": (), "profile_id": str(tmp_path)})()]

    async def _join(authority, timeout):
        try:
            await asyncio.wait_for(turn.settled.wait(), timeout=max(0.0, timeout))
        except TimeoutError:
            raise TimeoutError("Profile workers did not stop; ownership retained") from None

    monkeypatch.setattr(gateway_run, "_hermes_home", tmp_path)
    monkeypatch.setattr(run_shutdown, "managed_turn_count", turn.live)
    monkeypatch.setattr(run_shutdown, "stop_managed_turns", turn.stop)
    monkeypatch.setattr(run_runtime, "stop_managed_turns", turn.stop)
    monkeypatch.setattr(run_runtime, "_authorities", _authorities)
    monkeypatch.setattr(runtime_workers, "join_authority_work", _join)
    monkeypatch.setattr("gateway.session_acp_lifecycle.end_idle_acp_sessions", lambda authority: None)
    import terminal_backends.process_registry as _pr
    import tools.terminal_tool as _tt
    from terminal_backends import lifecycle as terminal_tool_lifecycle
    monkeypatch.setattr(_pr.process_registry, "kill_all", lambda *a, **k: 0)
    monkeypatch.setattr(_tt, "cleanup_all_environments", lambda: None)
    monkeypatch.setattr(terminal_tool_lifecycle, "cleanup_all_environments", lambda: None)
    monkeypatch.setattr(bt_lifecycle, "cleanup_all_browsers", lambda: None)
    return runner, telegram, turn


async def _timed_stop(runner):
    leash = run_shutdown._effective_watchdog_leash(runner)
    started = time.monotonic()
    with patch("gateway.status.remove_pid_file"), patch("gateway.status.publish_runtime_status"):
        await runner.stop()
    return time.monotonic() - started, leash


@pytest.mark.asyncio
async def test_drain_180_reproduces_the_watchdog_kill(monkeypatch, tmp_path, caplog):
    """Today's config: capped to 50s, the drain eats the leash; settle gets 0s, teardown overruns 58s."""
    runner, _telegram, turn = _launchd_gateway_runner(monkeypatch, tmp_path, drain=180.0)
    with caplog.at_level(logging.INFO):
        elapsed, leash = await _timed_stop(runner)
    messages = [r.getMessage() for r in caplog.records]
    assert leash == EXIT_TIMEOUT_S - 2.0
    assert elapsed > leash, f"stop took {elapsed:.1f}s; the watchdog would not have fired at {leash:.0f}s"
    assert any("did not settle within 0s" in m for m in messages)
    assert any("still has live writers at shutdown" in m for m in messages)
    # The drain line now names what it waited on (was "active_at_start=0 ... 0 active agent(s)").
    assert any("timed_out=True" in m and "managed_at_start=1" in m for m in messages)
    assert any("1 managed/authority turn(s); interrupting remaining work" in m for m in messages)


@pytest.mark.asyncio
@pytest.mark.parametrize("drain", [20.0, 0.0], ids=["recommended-20s", "upstream-default-0s"])
async def test_short_signal_drain_settles_the_turn_and_exits_inside_the_leash(monkeypatch, tmp_path, caplog, drain):
    runner, telegram, turn = _launchd_gateway_runner(monkeypatch, tmp_path, drain=drain)
    disconnected = []
    original_disconnect = telegram.disconnect

    async def _record_disconnect():
        disconnected.append(time.monotonic())
        await original_disconnect()

    telegram.disconnect = _record_disconnect
    with caplog.at_level(logging.INFO):
        elapsed, leash = await _timed_stop(runner)
    messages = [r.getMessage() for r in caplog.records]
    assert elapsed < leash - 2.0, f"stop took {elapsed:.1f}s against a {leash:.0f}s leash"
    assert turn.settled.is_set() and turn.settled_at <= disconnected[0], "turn settled before teardown"
    assert not any("did not settle" in m for m in messages)
    assert not any("still has live writers" in m for m in messages)
    assert any("Gateway stopped (total teardown" in m for m in messages)
    assert runner.adapters == {}


@pytest.mark.asyncio
async def test_in_band_restart_waits_for_the_managed_turn_instead_of_interrupting_it(monkeypatch):
    """``hermes gateway restart`` (control socket / SIGUSR1) is not launchd-timed: it serves on until
    the kanban turn finishes, then stops with nothing left to drain or interrupt."""
    runner, _adapter = make_restart_runner()
    turn_live = [1]
    monkeypatch.setattr(run_shutdown, "managed_turn_count", lambda _runner: turn_live[0])
    stopped = asyncio.Event()

    async def _stop(**kwargs):
        stopped.set()

    runner.stop = _stop
    runner._restart_after_turn_timeout = 30.0
    assert runner.request_restart(detached=False, via_service=True) is True
    await asyncio.sleep(1.0)
    assert not stopped.is_set(), "restart must not begin the stop while the managed turn runs"
    assert runner._draining is False
    turn_live[0] = 0
    await asyncio.wait_for(runner._restart_task, timeout=10.0)
    assert stopped.is_set()


def test_watchdog_snapshot_names_managed_turns_and_the_phase(monkeypatch):
    """The dump that said "appears wedged" now says what the stop was waiting on and where it was."""
    runner, _adapter = make_restart_runner()
    ctx = run_shutdown.GatewayShutdownMixin._StopContext(deferred_count=lambda: 0)
    ctx.phase = "finalize_agents_and_adapters"
    monkeypatch.setattr(run_shutdown, "managed_turn_count", lambda _runner: 1)
    snapshot = run_shutdown.GatewayShutdownMixin._shutdown_watchdog_snapshot(runner, ctx)
    assert snapshot["active_managed_turns"] == 1 and snapshot["phase"] == "finalize_agents_and_adapters"

    def _changed_size(_runner):
        raise RuntimeError("dictionary changed size during iteration")

    monkeypatch.setattr(run_shutdown, "managed_turn_count", _changed_size)
    snapshot = run_shutdown.GatewayShutdownMixin._shutdown_watchdog_snapshot(runner, ctx)
    assert snapshot["active_managed_turns"] == -1 and snapshot["active_agents"] == 0
