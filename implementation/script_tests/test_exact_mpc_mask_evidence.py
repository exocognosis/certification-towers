import copy
import importlib.util
import json
import pathlib
import shutil
import tempfile
import unittest


ROOT = pathlib.Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "assess_lattice_hypothesis.py"


def load_module():
    spec = importlib.util.spec_from_file_location("assess_lattice_hypothesis", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def copy_exact_mask_inputs(module, root):
    """Copy the circuit, proof note, and run manifests into a scratch root."""
    relatives = [module.EXACT_MPC_MASK_CIRCUIT, module.EXACT_MPC_MASK_LEMMA_DOC]
    relatives += [relative for _, relative in module.EXACT_MPC_MASK_RUNS]
    for relative in relatives:
        target = root / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / relative, target)


def rewrite_manifest(root, relative, edit):
    path = root / relative
    manifest = json.loads(path.read_text(encoding="utf-8"))
    edited = edit(copy.deepcopy(manifest))
    path.write_text(json.dumps(edited), encoding="utf-8")


class ExactMpcMaskEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.module = load_module()

    def test_repository_evidence_opens_gate_without_closure_claims(self):
        evidence = self.module.exact_mpc_mask_evidence(ROOT)

        self.assertTrue(evidence["gate"], evidence["missing"])
        self.assertEqual(evidence["attempts_checked"], 7)
        self.assertEqual(evidence["coefficients_checked"], 7 * 1280)
        self.assertEqual(evidence["rejected_attempts_observed"], 3)
        self.assertEqual(evidence["max_parties"], 5)
        self.assertFalse(evidence["claims_epsilon_mask_closed"])
        self.assertFalse(evidence["claims_mask_secrecy"])
        self.assertFalse(evidence["claims_quorum_scale_execution"])
        for run in evidence["runs"]:
            self.assertTrue(run["all_attempts_exact_and_malicious_verified"])
            self.assertTrue(run["standard_verifier_accepted"])

    def test_gate_closes_when_any_attempt_is_not_exact(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_exact_mask_inputs(self.module, root)

            def break_one_attempt(manifest):
                manifest["sign"]["per_kappa_equivalence"][-1]["exact_equivalence"] = False
                return manifest

            rewrite_manifest(root, self.module.EXACT_MPC_MASK_RUNS[1][1], break_one_attempt)
            evidence = self.module.exact_mpc_mask_evidence(root)

            self.assertFalse(evidence["gate"])

    def test_gate_closes_when_an_accepted_signature_fails_verification(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_exact_mask_inputs(self.module, root)

            def reject_signature(manifest):
                manifest["result"]["standard_verifier_accepted"] = False
                return manifest

            rewrite_manifest(root, self.module.EXACT_MPC_MASK_RUNS[0][1], reject_signature)

            self.assertFalse(self.module.exact_mpc_mask_evidence(root)["gate"])

    def test_gate_requires_the_proof_note_and_every_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_exact_mask_inputs(self.module, root)
            (root / self.module.EXACT_MPC_MASK_LEMMA_DOC).unlink()

            evidence = self.module.exact_mpc_mask_evidence(root)
            self.assertFalse(evidence["gate"])
            self.assertIn(self.module.EXACT_MPC_MASK_LEMMA_DOC, evidence["missing"])

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_exact_mask_inputs(self.module, root)
            (root / self.module.EXACT_MPC_MASK_RUNS[2][1]).unlink()

            self.assertFalse(self.module.exact_mpc_mask_evidence(root)["gate"])

    def test_gate_requires_an_exercised_rejection(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_exact_mask_inputs(self.module, root)

            def no_rejections(manifest):
                manifest["sign"]["rejected_attempts"] = 0
                return manifest

            rewrite_manifest(root, self.module.EXACT_MPC_MASK_RUNS[1][1], no_rejections)

            self.assertFalse(self.module.exact_mpc_mask_evidence(root)["gate"])

    def test_party_contributed_rnd_runs_are_counted(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_exact_mask_inputs(self.module, root)
            self.assertEqual(
                self.module.exact_mpc_mask_evidence(root)["party_contributed_rnd_runs"],
                0,
            )

            def mark_party_contributed(manifest):
                manifest["rnd_mode"] = "party_contributed"
                return manifest

            rewrite_manifest(root, self.module.EXACT_MPC_MASK_RUNS[0][1], mark_party_contributed)

            self.assertEqual(
                self.module.exact_mpc_mask_evidence(root)["party_contributed_rnd_runs"],
                1,
            )

    def write_blind_run(self, root, **overrides):
        relative = self.module.EXACT_MPC_MASK_BLIND_RUNS[0][1]
        path = root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        manifest = {
            "rnd_mode": "party_contributed",
            "orchestrator_preselected_accepted_attempt": False,
            "private_material_removed": ["party-secrets/"],
            "topology": {"real_parties_N": 3},
            "sign": {
                "rejected_attempts": 2,
                "per_kappa_equivalence": [
                    {"kappa": kappa, "exact_equivalence": "not_checkable_blind",
                     "malicious_verified": True}
                    for kappa in (0, 5, 10)
                ],
            },
            "result": {"standard_verifier_accepted": True},
        }
        manifest.update(overrides)
        path.write_text(json.dumps(manifest), encoding="utf-8")
        return path.parent

    def test_valid_blind_run_counts_as_party_contributed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_exact_mask_inputs(self.module, root)
            self.write_blind_run(root)

            evidence = self.module.exact_mpc_mask_evidence(root)

            self.assertTrue(evidence["gate"])
            self.assertEqual(evidence["party_contributed_rnd_runs"], 1)
            self.assertEqual(evidence["blind_rejected_attempts_observed"], 2)

    def test_blind_run_with_leftover_private_material_closes_gate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_exact_mask_inputs(self.module, root)
            run_dir = self.write_blind_run(root)
            leftover = run_dir / "kappa-0" / "Player-Data" / "Input-P0-0"
            leftover.parent.mkdir(parents=True)
            leftover.write_text("1 2 3\n", encoding="utf-8")

            evidence = self.module.exact_mpc_mask_evidence(root)

            self.assertFalse(evidence["gate"])
            self.assertIn(
                "kappa-0/Player-Data/Input-P0-0",
                evidence["blind_runs"][0]["private_material_left"],
            )

    def test_blind_run_with_leftover_mpc_state_closes_gate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_exact_mask_inputs(self.module, root)
            run_dir = self.write_blind_run(root)
            (run_dir / "kappa-0").mkdir()
            (run_dir / "kappa-0" / "Memory-MM2p-P0").write_bytes(b"\x00")

            evidence = self.module.exact_mpc_mask_evidence(root)

            self.assertFalse(evidence["gate"])
            self.assertEqual(
                evidence["blind_runs"][0]["private_material_left"],
                ["kappa-0/Memory-MM2p-P0"],
            )

    def test_blind_run_must_not_be_preselected_or_unverified(self):
        for overrides in (
            {"orchestrator_preselected_accepted_attempt": True},
            {"rnd_mode": "audit_known_rnd"},
            {"result": {"standard_verifier_accepted": False}},
            {"private_material_removed": []},
        ):
            with tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp)
                copy_exact_mask_inputs(self.module, root)
                self.write_blind_run(root, **overrides)

                self.assertFalse(
                    self.module.exact_mpc_mask_evidence(root)["gate"], overrides
                )

    def test_party_rnd_contribution_is_reused_and_never_printed(self):
        spec = importlib.util.spec_from_file_location(
            "contribute_party_rnd", ROOT / "scripts" / "contribute_party_rnd.py"
        )
        contributor = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(contributor)
        dealer_line = " ".join(str(value) for value in range(64)) + " 7 7\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            secret = root / "secrets" / "P0.rnd"
            first = root / "first"
            second = root / "second"
            first.write_text(dealer_line, encoding="utf-8")
            second.write_text(dealer_line, encoding="utf-8")

            self.assertEqual(contributor.main(["--input-file", str(first), "--secret-file", str(secret)]), 0)
            self.assertEqual(contributor.main(["--input-file", str(second), "--secret-file", str(secret)]), 0)

            contribution = secret.read_bytes()
            values = [int(token) for token in first.read_text().split()]
            self.assertEqual(first.read_text(), second.read_text())
            self.assertEqual(values[:32], list(range(32)))
            self.assertEqual(values[32:64], [v ^ c for v, c in zip(range(32, 64), contribution)])
            self.assertEqual(values[64:], [7, 7])
            self.assertEqual(secret.stat().st_mode & 0o777, 0o600)

    def test_criterion_one_uses_exact_route_residual_blockers(self):
        report = self.module.build_report(ROOT, run_commands=False)
        criteria = {item["id"]: item for item in report["criteria"]}
        mask = criteria["aggregate_mask_distribution"]
        joined = " ".join(mask["blockers"])

        self.assertEqual(mask["status"], "partially_met")
        self.assertEqual(report["overall_verdict"], "partially_proven")
        self.assertNotIn("a proof or protocol producing exact", joined)
        self.assertNotIn("Renyi-divergence evidence for epsilon_mask is still", joined)
        self.assertIn("Mask secrecy is not decentralized", joined)
        self.assertIn("quorum-scale execution is not verified", joined)
        self.assertIn("independent external cryptographic review", joined)

        rejection = " ".join(criteria["aggregate_rejection_equivalence"]["blockers"])
        self.assertIn("Rejection checks run outside the MPC", rejection)
        # The committed blind runs exercise assumption A4 and remove oracle
        # pre-selection; the out-of-MPC retry loop remains a blocker.
        self.assertNotIn("assumption A4", joined)
        abort = " ".join(criteria["abort_retry_bias"]["blockers"])
        self.assertNotIn("pre-select the accepted attempt", abort)
        self.assertIn("orchestrator that sees rejected candidates", abort)


if __name__ == "__main__":
    unittest.main()
