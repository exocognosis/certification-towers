"""Tests for scripts/desktop/sweep.py: planning, sizing, limits, resume and summaries."""

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts" / "desktop"))
import sweep as SW  # noqa: E402

LINUX_ROOMY = {"system": "Linux", "uid": 1000, "user": "u", "threads_max": 4_000_000, "pid_max": 4_194_304,
               "nproc_hard": 4_000_000, "cgroup_pids_max": None, "tasks_max": None, "nofile_hard": 1_048_576,
               "max_map_count": 1_048_576, "somaxconn": 4096, "overcommit_memory": 0, "ephemeral_low": 32768,
               "user_threads_now": 500}


class PlanTest(unittest.TestCase):
    def test_default_plan_is_odd_n_both_protocols_audit_first(self):
        rows = SW.plan_rows(SW.DEFAULT_PARTIES, [SW.SEMI_HONEST, SW.MALICIOUS], include_random=True)
        self.assertEqual([r["n"] for r in rows], [63, 63, 63, 127, 127, 127, 255, 255, 255, 511, 511, 511])
        self.assertEqual([r["mode"] for r in rows[:3]], ["audit", "audit", "random"])
        self.assertEqual(rows[2]["protocol"], SW.SEMI_HONEST)

    def test_even_n_needs_the_flag(self):
        with self.assertRaises(ValueError):
            SW.plan_rows([4], [SW.SEMI_HONEST])
        rows = SW.plan_rows([4, 3], [SW.SEMI_HONEST], even=True)
        self.assertEqual([r["n"] for r in rows], [3, 4])

    def test_small_n_and_max_n(self):
        with self.assertRaises(ValueError):
            SW.plan_rows([1], [SW.SEMI_HONEST])
        rows = SW.plan_rows([63, 127, 255], [SW.SEMI_HONEST], max_n=127)
        self.assertEqual([r["n"] for r in rows], [63, 127])

    def test_parse_lists(self):
        self.assertEqual(SW.parse_int_list("63, 127,,255"), [63, 127, 255])
        self.assertEqual(SW.parse_int_list_str("atlas-party.x, malicious-atlas-party.x"),
                         ["atlas-party.x", "malicious-atlas-party.x"])

    def test_arguments(self):
        with contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit):
                SW.main(["--check-limits", "--parties", "4"])  # even without --even
            with self.assertRaises(SystemExit):
                SW.main(["--check-limits", "--protocols", "mascot-party.x"])
            with self.assertRaises(SystemExit):
                SW.main(["--parties", "3"])  # --mpspdz is required to run


class SizingTest(unittest.TestCase):
    def test_prior_grows_with_n_and_covers_the_measurements(self):
        for protocol, points in SW.RSS_PRIOR_MB.items():
            for n, mb in points:
                self.assertGreaterEqual(SW.rss_per_party_mb(protocol, n), mb)
        self.assertLess(SW.rss_per_party_mb(SW.SEMI_HONEST, 63), SW.rss_per_party_mb(SW.SEMI_HONEST, 511))
        self.assertGreater(SW.rss_per_party_mb(SW.MALICIOUS, 63), SW.rss_per_party_mb(SW.SEMI_HONEST, 63))

    def test_host_measurements_replace_the_prior(self):
        # two points: extrapolate from the two largest
        self.assertAlmostEqual(SW.rss_per_party_mb(SW.SEMI_HONEST, 255, [(63, 70.0), (127, 90.0)]),
                               90.0 + 20.0 / 64 * 128)
        # a falling measurement never extrapolates below the largest reading
        self.assertEqual(SW.rss_per_party_mb(SW.SEMI_HONEST, 255, [(63, 90.0), (127, 80.0)]), 80.0)
        # one point: the prior slope
        self.assertAlmostEqual(SW.rss_per_party_mb(SW.SEMI_HONEST, 127, [(63, 70.0)]),
                               70.0 + SW.PRIOR_SLOPE_MB * 64)

    def test_memory_verdict(self):
        fits, need, budget = SW.memory_verdict(SW.SEMI_HONEST, 63, available_gb=60.0)
        self.assertTrue(fits)
        self.assertEqual(budget, 60.0 - SW.MAX_RESERVE_GB)
        self.assertEqual(SW.default_reserve_gb(8), 1.0)
        self.assertEqual(SW.default_reserve_gb(128), SW.MAX_RESERVE_GB)
        fits, need, _ = SW.memory_verdict(SW.MALICIOUS, 511, available_gb=60.0)
        self.assertFalse(fits)
        self.assertGreater(need, 100)
        # the compile peak is the floor, unless the programs are compiled already
        _, need, _ = SW.memory_verdict(SW.SEMI_HONEST, 3, available_gb=60.0)
        self.assertEqual(need, SW.COMPILE_PEAK_GB)
        _, need, _ = SW.memory_verdict(SW.SEMI_HONEST, 3, available_gb=60.0, compiles=False)
        self.assertLess(need, 1)

    def test_compiled_already_needs_all_three_audit_stamps(self):
        with tempfile.TemporaryDirectory() as d:
            sched = pathlib.Path(d) / "Programs" / "Schedules"
            sched.mkdir(parents=True)
            for name in ("key-7-random", "b-7-random"):
                (sched / f"mldsa65_sign_attempt-{name}-0.stamp").write_text("x")
            self.assertFalse(SW.compiled_already(d, 7, "audit"))
            (sched / "mldsa65_sign_attempt-a-7-audit-0.stamp").write_text("x")
            self.assertTrue(SW.compiled_already(d, 7, "audit"))
            self.assertFalse(SW.compiled_already(d, 7, "random"))

    def test_threads(self):
        # measured on Linux at n = 3, 4, 7 and 15
        self.assertEqual([SW.threads_per_party(n) for n in (3, 4, 7, 15)], [11, 15, 27, 59])
        self.assertEqual(SW.threads_per_party(511, extra=10), 4 * 510 + 10)

    def test_timeouts_scale_with_n(self):
        small = SW.run_timeout_s(SW.SEMI_HONEST, 63, 32, 1)
        large = SW.run_timeout_s(SW.SEMI_HONEST, 511, 32, 1)
        self.assertGreaterEqual(small, 3600)
        self.assertGreater(large, 10 * small / 2)
        self.assertEqual(SW.run_timeout_s(SW.SEMI_HONEST, 63, 32, 1, hours=2), 7200)
        self.assertAlmostEqual(SW.predicted_attempt_s(SW.SEMI_HONEST, 126, 32, [(63, 100.0)]), 400.0)


class LimitsTest(unittest.TestCase):
    def test_roomy_linux_host_passes_511(self):
        blocking, warnings = SW.limit_problems(511, LINUX_ROOMY)
        self.assertEqual(blocking, [])
        self.assertEqual(warnings, [])

    def test_default_linux_thread_limits_block_511(self):
        limits = dict(LINUX_ROOMY, threads_max=513_000, nproc_hard=256_000, cgroup_pids_max=100_000)
        blocking, _ = SW.limit_problems(511, limits)
        text = " ".join(m for m, _ in blocking)
        for name in ("kernel.threads-max", "RLIMIT_NPROC", "pids.max"):
            self.assertIn(name, text)
        fixes = " ".join(f for _, f in blocking)
        self.assertIn("sysctl -w kernel.threads-max=", fixes)
        self.assertIn("TasksMax=infinity", fixes)
        self.assertEqual(SW.limit_problems(63, limits)[0], [])

    def test_warnings_carry_sysctl_commands(self):
        limits = dict(LINUX_ROOMY, somaxconn=128, max_map_count=2048, overcommit_memory=2)
        blocking, warnings = SW.limit_problems(255, limits)
        self.assertEqual(blocking, [])
        fixes = [f for _, f in warnings]
        self.assertIn("sudo sysctl -w net.core.somaxconn=4096", fixes)
        self.assertIn("sudo sysctl -w vm.max_map_count=1048576", fixes)
        self.assertIn("sudo sysctl -w vm.overcommit_memory=0", fixes)

    def test_macos_thread_table(self):
        mac = {"system": "Darwin", "num_threads": 20480, "num_taskthreads": 4096, "nofile_hard": None,
               "somaxconn": 128, "ephemeral_low": 49152}
        self.assertEqual(SW.limit_problems(63, mac)[0], [])
        self.assertTrue(SW.limit_problems(127, mac)[0])

    def test_ports_stay_below_the_ephemeral_range(self):
        window = SW.port_window(32768)
        self.assertEqual(window, (SW.PORT_FLOOR, 32767))
        for seq in range(200):
            for n in (3, 63, 511):
                start = SW.first_port(seq, n, window)
                self.assertGreaterEqual(start, window[0])
                self.assertLessEqual(start + n, window[1])
        self.assertNotEqual(SW.first_port(0, 63, window), SW.first_port(1, 63, window))
        blocking, _ = SW.limit_problems(511, dict(LINUX_ROOMY, ephemeral_low=11000))
        self.assertTrue(any("ip_local_port_range" in f for _, f in blocking))


class ResultsTest(unittest.TestCase):
    def test_resume_skips_only_successes_and_tolerates_a_torn_line(self):
        with tempfile.TemporaryDirectory() as d:
            path = pathlib.Path(d) / "results.jsonl"
            path.write_text(json.dumps({"key": "n63-atlas-audit", "success": True}) + "\n"
                            + json.dumps({"key": "n127-atlas-audit", "success": False}) + "\n"
                            + '{"key": "n255-atl')
            rows = SW.load_results(path)
            self.assertEqual(len(rows), 2)
            self.assertEqual(SW.completed_keys(rows), {"n63-atlas-audit"})
        self.assertEqual(SW.load_results("/nonexistent/results.jsonl"), [])

    def test_row_keys(self):
        self.assertEqual(SW.row_key(63, SW.SEMI_HONEST, "audit"), "n63-atlas-audit")
        self.assertEqual(SW.row_key(63, SW.MALICIOUS, "random"), "n63-malicious-atlas-random")

    def test_report_summary(self):
        report = {"measurements": [
            {"phase": "key", "per_party_mb": 0.5, "rounds": 10, "wall_s": 1.0, "max_rss_mb": 30.0},
            {"phase": "a", "per_party_mb": 30.0, "rounds": 2000, "wall_s": 100.0, "max_rss_mb": 70.0},
            {"phase": "b", "per_party_mb": 20.0, "rounds": 400, "wall_s": 50.0, "max_rss_mb": 65.0}]}
        s = SW.summarize_report(report)
        self.assertEqual(s["attempts"], 1)
        self.assertEqual(s["rounds_per_attempt"], 2400)
        self.assertEqual(s["mb_per_party_per_attempt"], 50.0)
        self.assertEqual(s["wall_per_attempt_s"], 150.0)
        self.assertEqual(s["peak_rss_party_mb"], 70.0)
        self.assertEqual(s["key_phase_mb_per_party"], 0.5)

    def test_host_measurements_feed_the_model(self):
        rows = [{"success": True, "protocol": SW.SEMI_HONEST, "n": 7, "peak_rss_party_mb": 45.0,
                 "wall_per_attempt_s": 5.0, "threads_per_party": 4 * 6 + 12},
                {"success": False, "protocol": SW.SEMI_HONEST, "n": 15, "peak_rss_party_mb": 999.0}]
        rss, walls, extra = SW.host_measurements(rows)
        self.assertEqual(rss, {SW.SEMI_HONEST: [(7, 45.0)]})
        self.assertEqual(walls, {SW.SEMI_HONEST: [(7, 5.0)]})
        self.assertEqual(extra, 12)

    def test_summary_labels_limits_even_n_and_skips(self):
        host = {"cpu_model": "x", "cores": 32, "mem_total_gb": 128, "os": "Ubuntu", "kernel": "6.8"}
        rows = [{"key": "n4-atlas-audit", "n": 4, "protocol": SW.SEMI_HONEST, "mode": "audit", "success": True,
                 "even_n": True, "rounds_per_attempt": 2312, "byte_identical": True, "finished_at": "1"},
                {"key": "n511-atlas-audit", "n": 511, "protocol": SW.SEMI_HONEST, "mode": "audit",
                 "success": False, "status": "skipped", "reason": "memory", "finished_at": "2"}]
        md = SW.summary_markdown(rows, host)
        self.assertIn("Single host", md)
        self.assertIn("malicious-with-abort", md)
        self.assertIn("n = 2t + 1", md)
        self.assertIn("no outside review", md)
        self.assertIn("even n, untested", md)
        self.assertIn("n511-atlas-audit skipped: memory", md)


class NetemTest(unittest.TestCase):
    def test_netem_touches_only_the_probe_ports(self):
        cmds = SW.netem_commands(50)
        flat = [" ".join(c) for c in cmds]
        self.assertTrue(flat[0].startswith("tc qdisc replace dev lo root handle 1: prio bands 4 priomap 0"))
        self.assertIn("netem delay 50ms", flat[1])
        filters = [c for c in flat if " filter " in c]
        self.assertEqual(len(filters), 4)  # sport and dport, IPv4 and IPv6
        port, mask = SW.LATENCY_PORTS
        self.assertLessEqual(port, 15000)
        self.assertGreaterEqual(port + ((~mask) & 0xFFFF), 15999)
        self.assertEqual(SW.netem_off_command(), ["tc", "qdisc", "del", "dev", "lo", "root"])


class BinaryPassTest(unittest.TestCase):
    PARTIES = [63, 95, 127, 191, 255]

    def test_semi_honest_binary_skips_above_gf2_8_limit(self):
        rows = SW.plan_rows(self.PARTIES, [SW.SEMI_HONEST, SW.GF128], theta=SW.BINARY)
        skipped = {r["n"] for r in rows if r.get("skip")}
        self.assertEqual(skipped, {191, 255})
        self.assertTrue(all(r["protocol"] == SW.SEMI_HONEST for r in rows if r.get("skip")))
        self.assertEqual(len([r for r in rows if r["protocol"] == SW.GF128 and not r.get("skip")]), 5)

    def test_parity_plan_and_keys_unchanged(self):
        rows = SW.plan_rows([63], [SW.SEMI_HONEST])
        self.assertFalse(any(r.get("skip") for r in rows))
        self.assertEqual(SW.plan_key(rows[0]), "n63-atlas-audit")
        self.assertEqual(SW.row_key(63, SW.SEMI_HONEST, "audit"), "n63-atlas-audit")

    def test_binary_keys_are_distinct(self):
        self.assertEqual(SW.row_key(63, SW.GF128, "audit", SW.BINARY), "n63-malicious-atlas-gf128-audit-binary")
        self.assertNotEqual(SW.row_key(63, SW.SEMI_HONEST, "audit", SW.BINARY),
                            SW.row_key(63, SW.SEMI_HONEST, "audit"))

    def test_binary_priors_exist_and_gf128_grows_fast(self):
        for prof in (SW.profile(SW.SEMI_HONEST, SW.BINARY), SW.profile(SW.GF128, SW.BINARY),
                     SW.profile(SW.MALICIOUS, SW.BINARY)):
            self.assertIn(prof, SW.RSS_PRIOR_MB)
            self.assertIn(prof, SW.ATTEMPT_WALL_PRIOR)
            SW.memory_verdict(prof, 255, available_gb=60.0)
        gf = SW.profile(SW.GF128, SW.BINARY)
        self.assertGreater(SW.rss_per_party_mb(gf, 255), 1500)
        self.assertGreater(SW.rss_per_party_mb(gf, 255), SW.rss_per_party_mb(SW.MALICIOUS, 255))

    def test_compiled_already_binary_stamps(self):
        with tempfile.TemporaryDirectory() as d:
            sched = pathlib.Path(d) / "Programs" / "Schedules"
            sched.mkdir(parents=True)
            for name in ("key-7-random", "b-7-random", "a-7-audit"):
                (sched / f"mldsa65_sign_attempt-{name}-0.stamp").write_text("x")
            self.assertFalse(SW.compiled_already(d, 7, "audit", SW.BINARY))
            for name in ("key-7-random", "b-7-random", "a-7-audit"):
                (sched / f"mldsa65_sign_attempt-{name}-0-binary.stamp").write_text("x")
            self.assertTrue(SW.compiled_already(d, 7, "audit", SW.BINARY))

    def test_host_measurements_split_by_theta(self):
        rows = [{"success": True, "protocol": SW.SEMI_HONEST, "n": 63, "peak_rss_party_mb": 80.0,
                 "wall_per_attempt_s": 300.0},
                {"success": True, "protocol": SW.SEMI_HONEST, "theta": SW.BINARY, "n": 63,
                 "peak_rss_party_mb": 120.0, "wall_per_attempt_s": 200.0}]
        rss, walls, _ = SW.host_measurements(rows)
        self.assertEqual(rss[SW.SEMI_HONEST], [(63, 80.0)])
        self.assertEqual(rss[SW.profile(SW.SEMI_HONEST, SW.BINARY)], [(63, 120.0)])

    def test_summary_labels_binary_rows(self):
        host = {"cpu_model": "x", "cores": 8, "mem_total_gb": 64, "os": "Linux", "kernel": "6", "wsl": False}
        rows = [{"key": "n63-malicious-atlas-gf128-audit-binary", "n": 63, "protocol": SW.GF128,
                 "theta": SW.BINARY, "mode": "audit", "success": True}]
        text = SW.summary_markdown(rows, host)
        self.assertIn("binary GF(2^128), library checks", text)
        self.assertIn("internal, unreviewed", text)

    def test_binchk_is_the_binary_default_and_has_priors(self):
        prof = SW.profile(SW.BINCHK, SW.BINARY)
        self.assertIn(prof, SW.RSS_PRIOR_MB)
        self.assertIn(prof, SW.ATTEMPT_WALL_PRIOR)
        need = SW.memory_estimate_gb(prof, 255)
        self.assertLess(need, SW.memory_estimate_gb(SW.profile(SW.GF128, SW.BINARY), 255))
        rows = SW.plan_rows([63, 255], [SW.SEMI_HONEST, SW.BINCHK], theta=SW.BINARY)
        self.assertEqual([r for r in rows if r["protocol"] == SW.BINCHK and r.get("skip")], [])

    def test_binchk_requires_binary_theta(self):
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            SW.main(["--protocols", SW.BINCHK, "--check-limits"])

    def test_gf128_requires_binary_theta(self):
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            SW.main(["--protocols", SW.GF128, "--check-limits"])


if __name__ == "__main__":
    unittest.main()
