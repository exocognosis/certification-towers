"""The checker of the MP-SPDZ facts behind the committee security proofs (A4).

Needs an MP-SPDZ checkout at 6a2256e with the overlay: set LATAGG_MPSPDZ to its
directory, or the tests are skipped. Each mutation test breaks one fact in a
temporary copy and checks that the checker reports it. The binary-path tests
need the binchk overlay and both patches of mpc/mp-spdz-patches in that
directory (as in a build of malicious-atlas-party-binchk.x)."""
import os
import pathlib
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts" / "committee_signing"))
import check_mpspdz_invariants as C  # noqa: E402

ROOT = os.environ.get("LATAGG_MPSPDZ")
FILES = sorted({rel for rel, *_ in C.CHECKS + C.BINARY_CHECKS} | set(C.BINCHK_MARKERS) | {C.PROGRAM})
MUTATIONS = [
    ("Protocols/Atlas.hpp", "shamir.get_randoms(G, 0)", "shamir.get_randoms(G, ShamirMachine::s().threshold)"),
    ("Protocols/Atlas.hpp", "next_king = (next_king + 1) % P.num_players();", "next_king = next_king;"),
    ("Protocols/Atlas.hpp", "PRNG G2 = G;", "SeededPRNG G2;"),
    ("Protocols/Shamir.hpp", "get_randoms(secure_prng, threshold)", "get_randoms(secure_prng, 0)"),
    ("Protocols/ShamirInput.hpp", "randomness[offset].randomize(this->send_prngs[i]);", "randomness[offset] = 0;"),
    ("Protocols/MaliciousShamirMC.hpp", 'throw mac_fail("inconsistent Shamir secret sharing");', "(void) 0;"),
    ("Processor/Online-Thread.hpp", "          // make sure values used in other threads are safe\n          Proc.check();",
     "          // make sure values used in other threads are safe"),
]


EXT = "Extension (binary circuits)"
# (file, old, new, a substring of the proof step the failure must name)
BINARY_MUTATIONS = [
    ("GC/VectorProtocol.hpp", "part_protocol.prepare_mul(x.get_reg(i), y.get_reg(i), 1);",
     "(void) x; (void) y;", "every binary AND reaches the part protocol"),
    ("GC/VectorProtocol.hpp", "res.get_reg(i) = part_protocol.finalize_mul(1);",
     "res.get_reg(i) = {};", "every binary AND reaches the part protocol"),
    ("GC/VectorProtocol.h", "typename T::part_type::Protocol part_protocol;",
     "typename T::part_type::BasicProtocol part_protocol;", "the part share's Protocol"),
    ("GC/MaliciousAtlasBitShare.h", "typedef MaliciousAtlas<This> Protocol;",
     "typedef Atlas<This> Protocol;", "the part protocol is MaliciousAtlas"),
    ("Protocols/MaliciousAtlas.hpp", "    store.n_products++;\n    internal.prepare(product);",
     "    internal.prepare(product);\n    store.n_products++;", "the ATLAS multiplication of its operands"),
    ("Protocols/MaliciousAtlas.hpp", "    store.z.push_back(res);\n    return res;",
     "    return res;", "each AND is recorded for the product check"),
    ("Protocols/CheckedShamirMC.h", "store.values.push_back(this->values[before + i]);",
     "(void) before;", "every binary king opening is recorded"),
    ("Protocols/CheckedShamirMC.h", "IndirectShamirMC<T>::exchange(P);",
     "ShamirMC<T>::exchange(P);", "every binary king opening is recorded"),
    ("GC/MaliciousAtlasBitShare.h", "#else\n    typedef CheckedShamirMC<This> MAC_Check;",
     "#else\n    typedef IndirectShamirMC<This> MAC_Check;", "binary openings use CheckedShamirMC"),
    ("GC/MaliciousAtlasBitShare.h", "typedef MAC_Check Direct_MC;",
     "typedef IndirectShamirMC<This> Direct_MC;", "binary openings use CheckedShamirMC"),
    ("GC/TinyMC.h", "part_MC = new typename T::part_type::Direct_MC(mac_key);",
     "part_MC = new ShamirMC<typename T::part_type>(mac_key);", "TinyMC opens through the part share's MC"),
    ("Protocols/MaliciousAtlas.hpp", "    if (OpenStore<T>::local().size())\n        verify_openings();",
     "", "check() verifies the recorded openings"),
    ("GC/MaliciousAtlasBitShare.h", "        this->get_part().check();", "",
     "the GC protocol forwards check()"),
    ("GC/MaliciousAtlasBitShare.h", "typedef CheckedVectorProtocol<This> Protocol;",
     "typedef VectorProtocol<This> Protocol;", "uses CheckedVectorProtocol"),
    ("GC/ShareThread.hpp", "    protocol->check();\n    MC->Check(*this->P);",
     "    MC->Check(*this->P);", "ShareThread::check() runs the protocol's check()"),
    ("GC/ShareSecret.hpp", "    auto& party = ShareThread<U>::s();\n    party.check();",
     "    auto& party = ShareThread<U>::s();", "check() before every binary reveal"),
    ("GC/MaliciousAtlasBitShare.h",
     "        ShareSecret<MaliciousAtlasBitSecret<T>>::reveal_inst(processor, args);\n"
     "        ShareThread<MaliciousAtlasBitSecret<T>>::s().check();",
     "        ShareThread<MaliciousAtlasBitSecret<T>>::s().check();\n"
     "        ShareSecret<MaliciousAtlasBitSecret<T>>::reveal_inst(processor, args);",
     "check() right after every binary reveal"),
    ("GC/TinySecret.h", "        T::reveal_inst(processor, args);", "        Secret<T>::reveal_inst(processor, args);",
     "dispatches to the part share's reveal_inst"),
    ("GC/instructions.h", "X(REVEAL, T::reveal_inst(PROC, EXTRA))", "X(REVEAL, PROC.reveal(EXTRA))",
     "the REVEAL instruction calls the share's reveal_inst"),
    ("GC/MaliciousAtlasBitShare.h", "    typedef VectorInput<This> Input;\n",
     "    typedef VectorInput<This> Input;\n    template<class U> static void reveal_inst(U&, const ArgVector&) {}\n",
     "must not shadow VectorSecret::reveal_inst"),
    ("GC/MaliciousAtlasBitShare.h",
     '        throw runtime_error("malicious ATLAS binary circuit: random binary bits are "\n'
     '                "not implemented (use daBits)");',
     "        ReplicatedPrep<T>::buffer_bits();", "the part prep refuses them"),
    ("GC/MaliciousAtlasBitShare.h", "typedef MaliciousAtlasBitPrep<This> LivePrep;",
     "typedef ReplicatedPrep<This> LivePrep;", "the part share's prep"),
    ("GC/CcdPrep.h", "part_prep.get_one_no_count(DATA_BIT, tmp);", "tmp.randomize(G);",
     "binary bits come from the part prep"),
    ("Machines/malicious-atlas-party-binchk.cpp", "#define MALICIOUS_ATLAS_BINCHK", "",
     "the binchk machine selects"),
    ("Protocols/MaliciousAtlasShare.h", "    typedef MaliciousAtlasPrep<This> LivePrep;\n#else",
     "    typedef AtlasPrep<This> LivePrep;\n#else", "makes daBits with MaliciousAtlasPrep"),
    ("Protocols/MaliciousAtlasShare.h", "typedef GC::MaliciousAtlasBitSecret<gf2n_long> bit_type;",
     "typedef GC::MaliciousAtlasBitSecret<gf2n_short> bit_type;", "MaliciousAtlasBitSecret over GF(2^128)"),
    ("Protocols/MaliciousAtlasPrep.h", "    input.exchange();\n    for (int i = 0; i < n_relevant; i++)\n",
     "    for (int i = 0; i < n_relevant; i++)\n", "exchanged before the coin"),
    # Lemma 9's order
    ("Protocols/MaliciousAtlasPrep.h",
     "    // bitness of every binary half, for the binary product check\n"
     "    for (auto& b : bin)\n        MaliciousAtlas<BT>::record_product(b, b, b);\n",
     "", "Lemma 9 step 1"),
    ("Protocols/MaliciousAtlasPrep.h",
     "    SeededPRNG G;\n    PRNG G2 = G;\n    vector<vector<BT>> player_bits;\n"
     "    binary_bits_from_players(player_bits, G, bproc, total);\n",
     "    SeededPRNG G;\n    PRNG G2 = G;\n    vector<vector<BT>> player_bits;\n",
     "Lemma 9 steps 2-6"),
    ("Protocols/MaliciousAtlasPrep.h", "    octetStream seed = protocol.coin_seed();\n    PRNG G3;\n"
     "    G3.SetSeed(seed.get_data());", "    PRNG G3;\n    G3.SetSeed(G.get_seed());",
     "Lemma 9 steps 2-6"),
    ("Protocols/MaliciousAtlasPrep.h", "        for (size_t i = 0; i < N; i++)\n            if (G3.get_bit())",
     "        for (size_t i = 0; i < total; i++)\n            if (G3.get_bit())", "Lemma 9 steps 2-6"),
    ("Protocols/MaliciousAtlasPrep.h",
     "    // check all products in both domains before opening anything that depends on them\n"
     "    protocol.check();\n    bproc.protocol.check();\n", "", "Lemma 9 steps 2-6"),
    ("Protocols/MaliciousAtlasPrep.h",
     "    bproc.MC.POpen(opened_bin, parities, P);\n", "", "Lemma 9 steps 2-6"),
    ("Protocols/MaliciousAtlasPrep.h",
     "    // and the openings, before the values are compared\n"
     "    protocol.check();\n    bproc.protocol.check();\n", "", "Lemma 9 steps 2-6"),
    ("Protocols/MaliciousAtlasPrep.h", "        else\n            ok = false;\n", "", "Lemma 9 steps 2-6"),
    ("Protocols/MaliciousAtlasPrep.h", "ok &= opened[k] == minus_one;", "ok &= true;", "Lemma 9 steps 2-6"),
    ("Protocols/MaliciousAtlasPrep.h", "        throw mac_fail(\"daBit check failed",
     "        fprintf(stderr, \"daBit check failed", "Lemma 9 steps 2-6"),
    ("Protocols/MaliciousAtlasPrep.h", "    for (size_t i = 0; i < N; i++)\n        this->dabits.push_back(",
     "    for (size_t i = 0; i < total; i++)\n        this->dabits.push_back(", "Lemma 9 steps 2-6"),
    ("GC/TinyMC.h", "part_MC->finalize_raw().get_bit(0)", "part_MC->finalize_raw()",
     "TinyMC keeps only bit 0"),
    ("Protocols/MaliciousAtlas.hpp", "if (U::degree() < 128)", "if (U::degree() < 40)",
     "refuses GF(2^k) with k < 128"),
    ("Protocols/MaliciousAtlas.hpp", "void MaliciousAtlas<T>::verify()\n{\n    CODE_LOCATION\n    check_field();",
     "void MaliciousAtlas<T>::verify()\n{\n    CODE_LOCATION", "the product check calls check_field()"),
    ("Protocols/MaliciousAtlas.hpp", "    // again with error detection\n    check_field();\n",
     "    // again with error detection\n", "the opening check calls check_field()"),
    ("Protocols/MaliciousAtlas.hpp", "octetStream MaliciousAtlas<T>::coin_seed()\n{\n    check_field();",
     "octetStream MaliciousAtlas<T>::coin_seed()\n{", "the coin calls check_field()"),
    ("Protocols/MaliciousAtlas.h", "::value ? 6 : 1;", "::value ? 6 : 2;", "K = 1 (E_2 = F_2)"),
    ("Protocols/Shamir.hpp", "res *= (U(other + 1) - U(target + 1)) / (U(other + 1) - U(i + 1));",
     "res *= U(other - target) / U(other - i);", "reconstruction factors from field differences"),
    ("Protocols/ShamirInput.hpp", "x *= (i + 1);", "x *= typename T::open_type(i) + 1;",
     "the share points are the field elements"),
    ("Protocols/Shamir.hpp", '                throw runtime_error("field too small for hyper-invertible "\n',
     '                (void) runtime_error("field too small for hyper-invertible "\n', "the patched get_hyper"),
    ("Protocols/Shamir.hpp", "inverses[{j, k}] = (points[j] - points[k]).invert();",
     "inverses[{j, k}] = U(j - k).invert();", "the patched get_hyper"),
    (C.PROGRAM, "    s1 = sint.get_input_from(0, size=L * N)\n",
     "    s1 = sint.get_input_from(0, size=L * N)\n    xb = sbits.get_type(64).get_input_from(0)\n",
     "no binary inputs from parties"),
    (C.PROGRAM, "    s1 = sint.get_input_from(0, size=L * N)\n",
     "    s1 = sint.get_input_from(0, size=L * N)\n    xb = sb(64).get_input_from(1)\n",
     "no binary inputs from parties"),
    (C.PROGRAM, "    s1 = sint.get_input_from(0, size=L * N)\n",
     "    s1 = sint.get_input_from(0, size=L * N)\n    xb = sbitvec.get_raw_input_from(0)\n",
     "no binary inputs from parties"),
    (C.PROGRAM, "    s1 = sint.get_input_from(0, size=L * N)\n",
     "    s1 = sint.get_input_from(0, size=L * N)\n    xb = sb(64).Array(4)\n    xb.input_from(1)\n",
     "no binary inputs from parties"),
    (C.PROGRAM, "    s1 = sint.get_input_from(0, size=L * N)\n",
     "    s1 = sint.get_input_from(0, size=L * N)\n    xs = sbits.get_type(64).Array(4).input_from(1)\n",
     "no binary inputs from parties"),
]


@unittest.skipUnless(ROOT and pathlib.Path(ROOT, "Protocols/Atlas.hpp").exists(), "set LATAGG_MPSPDZ")
class InvariantsTest(unittest.TestCase):
    def copy(self):
        tmp = pathlib.Path(tempfile.mkdtemp())
        for rel in FILES:
            if pathlib.Path(ROOT, rel).exists():
                (tmp / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(pathlib.Path(ROOT, rel), tmp / rel)
        self.addCleanup(shutil.rmtree, tmp, True)
        return tmp

    def mutate(self, tmp, rel, old, new):
        text = (tmp / rel).read_text()
        self.assertIn(old, text, f"{rel}: mutation anchor not found")
        (tmp / rel).write_text(text.replace(old, new, 1))

    def remove_binchk(self, tmp):
        for m in C.BINCHK_MARKERS:
            (tmp / m).unlink(missing_ok=True)

    def unpatch_hyper(self, tmp):
        patch = pathlib.Path(__file__).resolve().parents[1] / "mpc/mp-spdz-patches/shamir-hyper-field.patch"
        p = tmp / "Protocols/Shamir.hpp"
        text = p.read_text()
        for hunk in patch.read_text().split("\n@@")[1:]:
            lines = hunk.split("\n")[1:]
            old = "\n".join(l[1:] for l in lines if l[:1] in (" ", "+"))
            new = "\n".join(l[1:] for l in lines if l[:1] in (" ", "-"))
            self.assertIn(old, text)
            text = text.replace(old, new, 1)
        p.write_text(text)

    def test_pinned_code_passes(self):
        self.assertEqual(C.run(self.copy()), [])

    def test_each_mutation_is_caught(self):
        for rel, old, new in MUTATIONS:
            with self.subTest(file=rel, change=old):
                tmp = self.copy()
                text = (tmp / rel).read_text()
                self.assertIn(old, text)
                (tmp / rel).write_text(text.replace(old, new, 1))
                self.assertTrue(C.run(tmp), f"mutation not caught: {old}")

    def test_binchk_dir_is_binchk(self):
        self.assertTrue(C.binchk_present(ROOT), "LATAGG_MPSPDZ has no binchk files")

    def test_each_binary_mutation_is_caught_with_its_step(self):
        for rel, old, new, step in BINARY_MUTATIONS:
            with self.subTest(file=rel, change=old[:60]):
                tmp = self.copy()
                self.mutate(tmp, rel, old, new)
                failures = C.run(tmp)
                self.assertTrue(any(step in f and EXT in f for f in failures),
                                f"mutation not caught with step '{step}': {failures}")

    def test_claims_after_coin_still_pass(self):
        # Lemma 9 needs both the claims and the coin after the contributions, in either order
        tmp = self.copy()
        claims = ("    for (auto& b : bin)\n        MaliciousAtlas<BT>::record_product(b, b, b);\n")
        coin = "    octetStream seed = protocol.coin_seed();\n"
        self.mutate(tmp, "Protocols/MaliciousAtlasPrep.h", claims, "")
        self.mutate(tmp, "Protocols/MaliciousAtlasPrep.h", coin, coin + claims)
        self.assertEqual(C.run(tmp), [])

    def test_binary_facts_not_applicable_without_binchk(self):
        tmp = self.copy()
        self.remove_binchk(tmp)
        self.assertFalse(C.binchk_present(tmp))
        # a binary-path mutation is then out of scope
        self.mutate(tmp, "GC/TinyMC.h", "part_MC->finalize_raw().get_bit(0)", "part_MC->finalize_raw()")
        self.assertEqual(C.run(tmp), [])

    def test_unpatched_hyper_passes_prime_only(self):
        tmp = self.copy()
        self.unpatch_hyper(tmp)
        self.remove_binchk(tmp)
        self.assertEqual(C.run(tmp), [])

    def test_unpatched_hyper_fails_binchk(self):
        tmp = self.copy()
        self.unpatch_hyper(tmp)
        failures = C.run(tmp)
        self.assertTrue(failures)
        self.assertTrue(all("the patched get_hyper" in f for f in failures), failures)

    def test_hyper_in_neither_form_is_caught(self):
        tmp = self.copy()
        self.remove_binchk(tmp)
        self.mutate(tmp, "Protocols/Shamir.hpp", "*= (points[n + i] - points[k])", "*= (points[i] - points[k])")
        self.assertTrue(any("neither the unpatched nor the patched" in f for f in C.run(tmp)))

    def test_repo_program_is_checked(self):
        tmp = self.copy()
        (tmp / C.PROGRAM).unlink()
        prog = tmp / "repo.mpc"
        prog.write_text("x = sbitvec.get_input_from(0)\n")
        self.assertTrue(any("repo mpc/" in f for f in C.run(tmp, repo_program=prog)))
        self.assertTrue(any("missing" in f for f in C.run(tmp, repo_program=tmp / "none.mpc")))

    def test_single_check_around_open_is_caught(self):
        tmp = self.copy()
        p = tmp / "Processor/Processor.hpp"
        text = p.read_text()
        sig = "SubProcessor<T>::POpen(const Instruction& inst)"
        b = C.body(text, sig)
        p.write_text(text.replace(b, b.replace("check();", "", 1), 1))
        self.assertTrue(any("before and after" in f for f in C.run(tmp)))

    def test_zero_thread_schedule_is_caught(self):
        tmp = self.copy()
        (tmp / "Programs/Schedules").mkdir(parents=True)
        (tmp / "Programs/Schedules/mldsa65_sign_attempt-a-3-audit-0.sch").write_text("0\n1\nx:1\n")
        self.assertTrue(any("nthreads" in f for f in C.run(tmp)))


if __name__ == "__main__":
    unittest.main()
