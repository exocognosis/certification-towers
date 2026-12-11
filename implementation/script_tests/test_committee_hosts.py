"""Tests for scripts/committee_signing/hosts.py (party placement for the orchestrator)."""

import json
import pathlib
import sys
import tempfile
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts" / "committee_signing"))
import hosts as HOSTS  # noqa: E402


class HostsTest(unittest.TestCase):
    def test_party_ranges(self):
        self.assertEqual(HOSTS.parse_parties("0-2,5"), [0, 1, 2, 5])
        self.assertEqual(HOSTS.parse_parties(7), [7])

    def write(self, spec):
        f = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False)
        json.dump(spec, f)
        f.close()
        return f.name

    def test_load_checks_every_party_is_placed_once(self):
        path = self.write({"hosts": [{"root": "/a", "ssh": "x@a", "parties": "0-2"},
                                     {"root": "/b", "ssh": "x@b", "parties": "3-6"}]})
        hosts = HOSTS.load(path, 7)
        self.assertEqual([h.parties for h in hosts], [[0, 1, 2], [3, 4, 5, 6]])
        with self.assertRaises(ValueError):
            HOSTS.load(path, 8)
        overlap = self.write({"hosts": [{"root": "/a", "parties": "0-3"}, {"root": "/b", "parties": "3-6"}]})
        with self.assertRaises(ValueError):
            HOSTS.load(overlap, 7)

    def test_the_example_places_63_parties(self):
        hosts = HOSTS.load(REPO / "scripts" / "committee_signing" / "hosts.example.json", 63)
        self.assertEqual(len(hosts), 3)
        self.assertTrue(all(h.ssh for h in hosts))

    def test_ssh_command_runs_in_the_host_directory(self):
        host = HOSTS.Host("/opt/mp spdz", "10.0.0.2", "member@10.0.0.2", [0])
        argv = host._argv(["./atlas-party.x", "-p", "0"], {"LD_LIBRARY_PATH": "/opt/mp spdz"})
        self.assertEqual(argv[:4], ["ssh", "-o", "BatchMode=yes", "member@10.0.0.2"])
        self.assertIn("cd '/opt/mp spdz' && env LD_LIBRARY_PATH='/opt/mp spdz' ./atlas-party.x -p 0", argv[4])

    def test_peak_memory_from_either_time(self):
        self.assertEqual(HOSTS.max_rss_mb("  52428800  maximum resident set size\n"), 50.0)
        self.assertEqual(HOSTS.max_rss_mb("\tMaximum resident set size (kbytes): 51200\n"), 50.0)
        self.assertIsNone(HOSTS.max_rss_mb("nothing"))

    def test_cpu_seconds_from_either_time(self):
        mac = "        0.10 real         0.25 user         0.05 sys\n             1163264  maximum resident set size\n"
        self.assertAlmostEqual(HOSTS.cpu_seconds(mac), 0.30)
        # a party's stderr from the 2026-10-20 desktop run (WSL2, /usr/bin/time -v)
        linux = ('\tCommand being timed: "./atlas-party.x -N 255 -p 0 -pn 13794 -h localhost -b 100000 '
                 '-OF . mldsa65_sign_attempt-a-255-audit-0"\n'
                 "\tUser time (seconds): 36.36\n\tSystem time (seconds): 10.07\n"
                 "\tPercent of CPU this job got: 26%\n"
                 "\tElapsed (wall clock) time (h:mm:ss or m:ss): 2:56.64\n"
                 "\tMaximum resident set size (kbytes): 221796\n")
        self.assertAlmostEqual(HOSTS.cpu_seconds(linux), 46.43)
        self.assertIsNone(HOSTS.cpu_seconds("nothing"))


if __name__ == "__main__":
    unittest.main()
