#!/usr/bin/env python3
"""Check the MP-SPDZ code facts that the committee security proofs rely on.

docs/cryptography/malicious-committee-security.md proves Lemmas 1, 4, 5, 8 and
the theorem against MP-SPDZ at 6a2256e (assumption A4). This script checks, in
a built MP-SPDZ directory, that each fact the proofs use still holds. It exits
nonzero, naming the fact, if any fails. A failure means a proof must be redone,
not that the code is wrong.

The binary-path facts of the extension to malicious-atlas-party-binchk.x
(section "Extension: binary circuits", its "A4, additions") are checked when
DIR has the binchk overlay files (GC/MaliciousAtlasBitShare.h or
Machines/malicious-atlas-party-binchk.cpp), and reported as not applicable
otherwise. The overlay facts are checked in DIR's copies of the overlay.

    check_mpspdz_invariants.py --mpspdz DIR      # also checks compiled schedules
"""
import argparse
import pathlib
import re
import sys


def body(text, signature):
    """The text of the function whose definition contains `signature`, up to its closing brace."""
    m = re.search(r"\s*".join(re.escape(tok) for tok in signature.split()), text)
    if not m:
        return None
    i = m.start()
    if signature.startswith("#"):  # a preprocessor line: the rest of the file
        return text[i:]
    j = text.find("{", i)
    depth = 0
    for k in range(j, len(text)):
        depth += {"{": 1, "}": -1}.get(text[k], 0)
        if depth == 0:
            return text[j:k + 1]
    return None


def flat(s):
    return re.sub(r"\s+", " ", s or "")


HYPER = "Shamir<T>::get_hyper(vector<vector<typename T::open_type> >& hyper,"

# get_hyper's matrix entries, unpatched (integer differences U(a - b), correct over a large
# prime field) or with mpc/mp-spdz-patches/shamir-hyper-field.patch (field differences);
# either is the matrix of Lemma 5 over F_q.
HYPER_FORMS = {
    "unpatched": ["dividends.at(n + i - k)", "* inverses.at(j - k);"],
    "patched": ["*= (points[n + i] - points[k]) * inverses.at({j, k});"],
}

CHECKS = [
    # (file, function signature, required substrings, proof step)
    ("Protocols/Atlas.hpp", "Atlas<T>::get_double_sharing()",
     ["shamir.get_randoms(G, 0)", "shamir2.get_randoms(G2, 0)", "PRNG G2 = G;",
      "assert(random.size() % P.num_players() == 0);"],
     "Lemma 1: all n masks per batch, same value at degree t and 2t, batches of exactly n"),
    ("Protocols/Atlas.hpp", "Atlas<T>::prepare(const typename T::open_type& product)",
     ["auto r = get_double_sharing();", "(product + r[0]).pack(oss2[next_king]);",
      "next_king = (next_king + 1) % P.num_players();"],
     "Lemma 1: one mask per product, sent to one king, kings rotating once per product"),
    ("Protocols/Shamir.hpp", HYPER,
     ["for (int i = 0; i < n - t; i++)"],
     "Lemmas 1 and 5: the Lagrange extraction matrix, n - t rows"),
    ("Protocols/Shamir.hpp", "Shamir<T>::buffer_random()",
     ["get_randoms(secure_prng, threshold)"],
     "Lemma 5: coins extracted with n - t outputs"),
    ("Protocols/ShamirInput.hpp", "ShamirInput<T>::add_mine(const typename T::open_type& input, int n_bits)",
     ["randomness[offset].randomize(this->send_prngs[i]);"],
     "Lemma 1: sharing coefficients from the instance's pairwise PRNGs, not from G"),
    ("Protocols/MaliciousShamirMC.hpp", "MaliciousShamirMC<T>::reconstruct(",
     ["for (size_t j = threshold + 2; j <= shares.size(); j++)",
      'throw mac_fail("inconsistent Shamir secret sharing");'],
     "Lemmas 4 and 8: full error detection over all n shares"),
    ("Processor/Processor.hpp", "SubProcessor<T>::POpen(const Instruction& inst)",
     ["check();"],
     "Theorem: check() around every opening instruction"),
    ("Processor/Online-Thread.hpp", "void thread_info<sint, sgf2n>::Sub_Main_Func()",
     ["progs[program].execute(Proc); // make sure values used in other threads are safe Proc.check();"],
     "Lemma 10 (composition): a check after every program, before the phase completes"),
]


BINCHK_MARKERS = ["GC/MaliciousAtlasBitShare.h", "Machines/malicious-atlas-party-binchk.cpp"]
PROGRAM = "Programs/Source/mldsa65_sign_attempt.mpc"
REPO_PROGRAM = pathlib.Path(__file__).resolve().parents[2] / "mpc" / PROGRAM

EXT = "Extension (binary circuits)"
BITSHARE = "GC/MaliciousAtlasBitShare.h"
PREP = "Protocols/MaliciousAtlasPrep.h"
MA = "Protocols/MaliciousAtlas.hpp"
CHECK_PAIR = "protocol.check(); bproc.protocol.check();"

# Facts of the binary path under malicious-atlas-party-binchk.x, checked only when the binchk
# files are present: (file, signature, required substrings, proof step, in order?, forbidden).
BINARY_CHECKS = [
    # the binary AND path into MaliciousAtlas::prepare_mul / finalize_mul
    ("GC/VectorProtocol.hpp", "VectorProtocol<T>::prepare_mul(const T& x,",
     ["part_protocol.prepare_mul(x.get_reg(i), y.get_reg(i), 1);"],
     f"{EXT}, protocol step 1 and Lemmas 1-2 over F_2: every binary AND reaches the part protocol"),
    ("GC/VectorProtocol.hpp", "VectorProtocol<T>::finalize_mult(T& res, int n)",
     ["res.get_reg(i) = part_protocol.finalize_mul(1);"],
     f"{EXT}, protocol step 1 and Lemmas 1-2 over F_2: every binary AND reaches the part protocol"),
    ("GC/VectorProtocol.h", "class VectorProtocol : public ProtocolBase<T>",
     ["typename T::part_type::Protocol part_protocol;"],
     f"{EXT}, protocol step 1 and Lemmas 1-2 over F_2: the GC protocol's part protocol is the "
     "part share's Protocol"),
    (BITSHARE, "class MaliciousAtlasBitShare : public ShamirShare<T>,",
     ["typedef MaliciousAtlas<This> Protocol;"],
     f"{EXT}, protocol step 1 and Lemma 2 over F_2: the part protocol is MaliciousAtlas"),
    (MA, "MaliciousAtlas<T>::prepare_mul(const T& x, const T& y, int)",
     ["operands.push_back({{x, y}});", "U product = x * y;", "store.n_products++;",
      "internal.prepare(product);"],
     f"{EXT}, Lemma 2 over F_2: each AND is the ATLAS multiplication of its operands", True),
    (MA, "MaliciousAtlas<T>::finalize_mul(int)",
     ["T res = internal.finalize_mul();", "auto& op = operands.at(next_operand++);",
      "store.x.push_back(op[0]);", "store.y.push_back(op[1]);", "store.z.push_back(res);"],
     f"{EXT}, Lemma 2 over F_2: each AND is recorded for the product check", True),
    # king openings recorded in CheckedShamirMC
    ("Protocols/CheckedShamirMC.h", "void exchange(const Player& P)",
     ["IndirectShamirMC<T>::exchange(P);", "store.shares.push_back(this->secrets[i]);",
      "store.values.push_back(this->values[before + i]);"],
     f"{EXT}, Lemmas 3 and 8 over F_2: every binary king opening is recorded for the opening check",
     True),
    (BITSHARE, "class MaliciousAtlasBitShare : public ShamirShare<T>,",
     ["#else typedef CheckedShamirMC<This> MAC_Check;", "typedef MAC_Check Direct_MC;"],
     f"{EXT}, Lemmas 3 and 8 over F_2: binary openings use CheckedShamirMC"),
    ("GC/TinyMC.h", "TinyMC(typename T::mac_key_type mac_key)",
     ["part_MC = new typename T::part_type::Direct_MC(mac_key);",
      "part_MC = new typename T::part_type::MAC_Check(mac_key);"],
     f"{EXT}, Lemmas 3 and 8 over F_2: TinyMC opens through the part share's MC "
     "(CheckedShamirMC)"),
    (MA, "MaliciousAtlas<T>::check()",
     ["if (OpenStore<T>::local().size()) verify_openings();"],
     f"{EXT}, Lemmas 3 and 8 over F_2: check() verifies the recorded openings"),
    # check() forwarding (CheckedVectorProtocol)
    (BITSHARE, "class CheckedVectorProtocol : public VectorProtocol<T>",
     ["void check() { this->get_part().check(); }"],
     f"{EXT}, Theorem step 7 and Lemma 7(b): the GC protocol forwards check() "
     "(VectorProtocol's is empty)"),
    (BITSHARE, "class MaliciousAtlasBitSecret : public VectorSecret<MaliciousAtlasBitShare<T>>",
     ["typedef CheckedVectorProtocol<This> Protocol;", "typedef TinyMC<This> MC;"],
     f"{EXT}, Theorem step 7 and Lemma 7(b, d): the binary secret uses CheckedVectorProtocol "
     "and TinyMC"),
    ("GC/ShareThread.hpp", "void ShareThread<T>::check()",
     ["protocol->check();"],
     f"{EXT}, Theorem step 7 and Lemma 7(b): ShareThread::check() runs the protocol's check()"),
    # the checks before and after a binary reveal
    ("GC/ShareSecret.hpp", "void ShareSecret<U>::reveal_inst(Processor<U>& processor,",
     ["party.check();", "party.MC->POpen(opened, shares, *party.P);"],
     f"{EXT}, Theorem step 7 and Lemma 7(b): check() before every binary reveal", True),
    (BITSHARE, "static void reveal_inst(U& processor, const ArgVector& args)",
     ["ShareSecret<MaliciousAtlasBitSecret<T>>::reveal_inst(processor, args);",
      "ShareThread<MaliciousAtlasBitSecret<T>>::s().check();"],
     f"{EXT}, Theorem step 7 and Lemma 7(b): check() right after every binary reveal "
     "(shadowed reveal_inst)", True),
    ("GC/TinySecret.h", "class VectorSecret : public Secret<T>",
     ["static void reveal_inst(U& processor, const ArgVector& args) { T::reveal_inst(processor, args); }"],
     f"{EXT}, Theorem step 7: a binary reveal dispatches to the part share's reveal_inst"),
    ("GC/instructions.h", "#define GC_INSTRUCTIONS_H_",
     ["X(REVEAL, T::reveal_inst(PROC, EXTRA))"],
     f"{EXT}, Theorem step 7: the REVEAL instruction calls the share's reveal_inst"),
    (BITSHARE, "class MaliciousAtlasBitSecret : public VectorSecret<MaliciousAtlasBitShare<T>>",
     [], f"{EXT}, Theorem step 7: the binary secret must not shadow VectorSecret::reveal_inst",
     False, ["reveal_inst"]),
    # the part prep refuses random binary bits
    (BITSHARE, "class MaliciousAtlasBitPrep : public ReplicatedPrep<T>",
     ["void buffer_bits() { throw runtime_error("],
     f"{EXT}, Lemma 7(a) and Theorem premise (no random binary bits): the part prep refuses them"),
    (BITSHARE, "class MaliciousAtlasBitShare : public ShamirShare<T>,",
     ["typedef MaliciousAtlasBitPrep<This> LivePrep;"],
     f"{EXT}, Lemma 7(a) and Theorem premise (no random binary bits): the part share's prep"),
    ("GC/CcdPrep.h", "void buffer_bits()",
     ["part_prep.get_one_no_count(DATA_BIT, tmp);"],
     f"{EXT}, Lemma 7(a) and Theorem premise (no random binary bits): binary bits come from the "
     "part prep"),
    # the wiring of the binchk build
    ("Machines/malicious-atlas-party-binchk.cpp", "#define MALICIOUS_ATLAS_BINCHK",
     [], f"{EXT}: the binchk machine selects the checked binary circuit and daBits"),
    ("Protocols/MaliciousAtlasShare.h", "#ifdef MALICIOUS_ATLAS_BINCHK",
     ["typedef MaliciousAtlasPrep<This> LivePrep; #else"],
     f"{EXT}, Lemma 9: the binchk build makes daBits with MaliciousAtlasPrep"),
    ("Protocols/MaliciousAtlasShare.h", "#if defined(MALICIOUS_ATLAS_BINCHK)",
     ["typedef GC::MaliciousAtlasBitSecret<gf2n_long> bit_type; #elif"],
     f"{EXT}, Setting: the binchk build's binary circuit is MaliciousAtlasBitSecret over GF(2^128)"),
    # MaliciousAtlasPrep's order (Lemma 9)
    (PREP, "void MaliciousAtlasPrep<T>::binary_bits_from_players(",
     ["input.add_mine(tmp);", "input.exchange();", "input.finalize("],
     f"{EXT}, Lemma 9 step 2: the binary daBit contributions are exchanged before the coin", True),
    # two chains over the same function: the bitness claims and the coin each come after the
    # contributions are fixed, in either order relative to each other
    (PREP, "void MaliciousAtlasPrep<T>::buffer_dabits(ThreadQueues*)",
     ["binary_bits_from_players(player_bits, G, bproc, total);",
      "for (auto& b : bin) MaliciousAtlas<BT>::record_product(b, b, b);",
      CHECK_PAIR],
     f"{EXT}, Lemma 9 step 1 and Lemma 7(a): bitness claims on the fixed binary halves, "
     "checked before the openings", True),
    (PREP, "void MaliciousAtlasPrep<T>::buffer_dabits(ThreadQueues*)",
     ["size_t total = N + L;",
      "binary_bits_from_players(player_bits, G, bproc, total);",
      "this->buffer_ring_bits_without_check(int_bits, G2, total);",
      "octetStream seed = protocol.coin_seed();",
      "G3.SetSeed(seed.get_data());",
      "for (size_t i = 0; i < N; i++) if (G3.get_bit()) subsets[k].push_back(i);",
      "factors[k].push_back(phi(int_bits[N + k]));",
      "parities[k] = bin[N + k];",
      CHECK_PAIR,
      "proc.MC.POpen(opened, products, P);",
      "bproc.MC.POpen(opened_bin, parities, P);",
      CHECK_PAIR,
      "if (opened_bin[k].is_zero()) ok &= opened[k] == one; "
      "else if (opened_bin[k].is_one()) ok &= opened[k] == minus_one; else ok = false;",
      'throw mac_fail("daBit check failed',
      "for (size_t i = 0; i < N; i++) this->dabits.push_back({int_bits[i], bin[i]});"],
     f"{EXT}, Lemma 9 steps 2-6: contributions fixed, then coin and subsets of [N], checks, "
     "openings, checks, p' in {{0,1}} and P = (-1)^p', only the first N kept",
     True),
    # TinyMC's bit-0 truncation
    ("GC/TinyMC.h", "typename T::open_type finalize_raw()",
     ["opened += typename T::open_type(part_MC->finalize_raw().get_bit(0)) << i;"],
     f"{EXT}, Lemma 7(d): TinyMC keeps only bit 0 of each opened element"),
    # check_field refuses k < 128
    (MA, "void MaliciousAtlas<T>::check_field()",
     ["if constexpr (K == 1) if (U::degree() < 128) throw runtime_error("],
     f"{EXT}, Setting and Lemmas 2, 3, 8: the binary check refuses GF(2^k) with k < 128"),
    (MA, "void MaliciousAtlas<T>::verify()", ["check_field();"],
     f"{EXT}, Lemma 2 over F_2: the product check calls check_field()"),
    (MA, "void MaliciousAtlas<T>::verify_openings()", ["check_field();"],
     f"{EXT}, Lemmas 3 and 8 over F_2: the opening check calls check_field()"),
    (MA, "octetStream MaliciousAtlas<T>::coin_seed()", ["check_field();"],
     f"{EXT}, Lemma 5 and Lemma 9 step 2: the coin calls check_field()"),
    ("Protocols/MaliciousAtlas.h", "constexpr int ext_degree()",
     ["return std::remove_cv_t<decltype(U::prime_field)>::value ? 6 : 1;"],
     f"{EXT}, Setting: K = 1 (E_2 = F_2) in characteristic 2"),
    # field-difference reconstruction and the patched extraction matrix
    ("Protocols/Shamir.hpp", "Shamir<T>::get_rec_factor(int i, const vector<int>& points, int target)",
     ["res *= (U(other + 1) - U(target + 1)) / (U(other + 1) - U(i + 1));"],
     f"{EXT}, Lemmas 1 and 4 over F_2: reconstruction factors from field differences"),
    ("Protocols/ShamirInput.hpp", "ShamirInput<T>::get_vandermonde(",
     ["x *= (i + 1);"],
     f"{EXT}, Lemma 1 over F_2: the share points are the field elements U(i + 1)"),
    ("Protocols/Shamir.hpp", HYPER,
     ["vector<U> points(2 * n - t);",
      "for (int i = 0; i < 2 * n - t; i++) { points[i] = i; for (int j = 0; j < i; j++) "
      "if (points[j] == points[i]) throw runtime_error(\"field too small for hyper-invertible",
      "inverses[{j, k}] = (points[j] - points[k]).invert();",
      "*= (points[n + i] - points[k]) * inverses.at({j, k});"],
     f"{EXT}, Lemmas 1 and 5 over F_2: the patched get_hyper, field differences and distinct "
     "points (shamir-hyper-field.patch)", True),
]

# calls that read a party's private input in an .mpc program; in the signing program every one
# must be on sint (Lemma 7(d) premise: no binary inputs from parties)
INPUT_CALL = re.compile(
    r"(\w+)\s*(?:\([^()]*\))?\s*\.\s*(get_input_from|get_raw_input_from|input_tensor_from"
    r"|input_tensor_via|get_input_from_player|input_from)\s*\(")
BINARY_INPUT_INSTR = re.compile(r"\b(inputb|inputbvec|INPUTB|INPUTBVEC)\b")


def binchk_present(root):
    return any((pathlib.Path(root) / m).exists() for m in BINCHK_MARKERS)


def in_order(b, needles):
    """Index of the first needle not found after the previous one, or None if all are."""
    pos = 0
    for i, needle in enumerate(needles):
        k = b.find(flat(needle), pos)
        if k < 0:
            return i
        pos = k + len(flat(needle))
    return None


def check_facts(root, checks, failures):
    for rel, sig, needles, step, *rest in checks:
        ordered = rest[0] if rest else False
        forbidden = rest[1] if len(rest) > 1 else []
        path = root / rel
        if not path.exists():
            failures.append(f"{rel}: missing ({step})")
            continue
        b = flat(body(path.read_text(), sig))
        if not b:
            failures.append(f"{rel}: '{sig}' not found ({step})")
            continue
        name = sig.split("(")[0]
        if ordered:
            i = in_order(b, needles)
            if i is not None:
                failures.append(f"{rel}: '{needles[i]}' not found in {name}"
                                + (f" after '{needles[i - 1]}'" if i else "") + f" ({step})")
        else:
            for needle in needles:
                if flat(needle) not in b:
                    failures.append(f"{rel}: '{needle}' not found in {name} ({step})")
        for word in forbidden:
            if word in b:
                failures.append(f"{rel}: '{word}' found in {name} ({step})")


def program_failures(path, label):
    text = "\n".join(line.split("#")[0] for line in path.read_text().splitlines())
    out = []
    for m in INPUT_CALL.finditer(text):
        if m.group(1) != "sint":
            line = text.count("\n", 0, m.start()) + 1
            out.append(f"{label}:{line}: '{m.group(0).strip()}' reads a party input that is not "
                       "sint (Extension (binary circuits), Lemma 7(d) and Theorem premise: no binary "
                       "inputs from parties)")
    for m in BINARY_INPUT_INSTR.finditer(text):
        line = text.count("\n", 0, m.start()) + 1
        out.append(f"{label}:{line}: binary input instruction '{m.group(0)}' (Extension (binary "
                   "circuits), Lemma 7(d) and Theorem premise: no binary inputs from parties)")
    return out


def run(root, repo_program=REPO_PROGRAM):
    root = pathlib.Path(root)
    failures = []
    check_facts(root, CHECKS, failures)
    hyper_path = root / "Protocols/Shamir.hpp"
    hyper = flat(body(hyper_path.read_text(), HYPER)) if hyper_path.exists() else ""
    if hyper and not any(all(flat(n) in hyper for n in form) for form in HYPER_FORMS.values()):
        failures.append("Protocols/Shamir.hpp: get_hyper's entries match neither the unpatched nor "
                        "the patched form (Lemmas 1 and 5: the Lagrange extraction matrix)")
    pos = flat(body((root / "Processor/Processor.hpp").read_text(), "SubProcessor<T>::POpen(const Instruction& inst)")) \
        if (root / "Processor/Processor.hpp").exists() else ""
    if pos and len(re.findall(r"(?<![A-Za-z_])check\(\);", pos)) < 2:  # not maybe_check()
        failures.append("Processor/Processor.hpp: POpen must call check() before and after the opening (Theorem)")
    if pos and "BaseMachine::s().nthreads > 0" not in pos:
        failures.append("Processor/Processor.hpp: POpen's check condition changed (Theorem, A4 runtime premise)")
    for sch in sorted((root / "Programs" / "Schedules").glob("mldsa65_sign_attempt*.sch")):
        first = sch.read_text().split()[:1]
        if not first or not first[0].isdigit() or int(first[0]) < 1:
            failures.append(f"{sch.name}: nthreads {first} < 1, so check() would not run (A4)")
    if binchk_present(root):
        check_facts(root, BINARY_CHECKS, failures)
        programs = [(root / PROGRAM, f"DIR/{PROGRAM}"), (pathlib.Path(repo_program), "repo mpc/" + PROGRAM)]
        programs = [(p, label) for p, label in programs if p and p.exists()]
        if not programs:
            failures.append(f"{PROGRAM}: missing (Extension (binary circuits), Lemma 7(d) premise)")
        for p, label in programs:
            failures += program_failures(p, label)
    return failures


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--mpspdz", required=True)
    root = ap.parse_args().mpspdz
    failures = run(root)
    if binchk_present(root):
        print(f"binary-path facts: checked ({len(BINARY_CHECKS)} code facts and the signing "
              "program's inputs)")
    else:
        print("binary-path facts: not applicable (no " + " or ".join(BINCHK_MARKERS) + " in DIR)")
    for f in failures:
        print("FAIL", f)
    print("all MP-SPDZ invariants hold" if not failures else f"{len(failures)} invariant(s) failed")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
