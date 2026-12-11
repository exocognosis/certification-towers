/*
 * MaliciousAtlasPrep.h
 *
 * ATLAS preprocessing with checked daBits, for malicious-atlas-party-binchk.x.
 *
 * MP-SPDZ's AtlasPrep makes daBits without a check: each of t + 1 parties
 * contributes a bit in both domains, and the daBit is their XOR in each. A
 * corrupt party can contribute different bits to the two domains, or a non-bit
 * to the binary one. Here:
 *
 * - Bitness of the binary halves. Every binary half r' is recorded as a product
 *   claim r' r' = r' for the binary product check: in GF(2^k), x^2 = x exactly
 *   for x in {0, 1}. (The program's own test opens r'^2 + r' through TinyMC,
 *   which keeps only the lowest bit of the opened element; for a non-bit offset
 *   a of degree below k / 2, a^2 + a has lowest bit 0, so that test does not
 *   catch it. The claim does.)
 * - Consistency. N + lambda daBits are made; after they are fixed (all inputs
 *   exchanged), a coin of the arithmetic check seeds lambda random subsets S_k
 *   of the first N. For each k, with the mask daBit m_k = (m, m'):
 *       P_k  = phi(m) prod_{i in S_k} phi(r_i)     (phi(x) = 1 - 2x, recorded products)
 *       p'_k = m' + sum_{i in S_k} r'_i            (in GF(2^k), local)
 *   The products are checked, then P_k and p'_k are opened through the king,
 *   the openings are checked, and every party requires P_k = (-1)^(p'_k) with
 *   p'_k in {0, 1}. The masks are discarded.
 *
 *   With psi_i = phi(r_i) (-1)^(r'_i) (psi_i = 1 for a consistent daBit with
 *   bit halves), the test is psi_m prod_{i in S_k} psi_i = 1. If psi_j != 1 for
 *   some j < N, the subsets S and S xor {j} cannot both pass, so each subset
 *   passes with probability at most 1/2, and all lambda pass with probability at
 *   most 2^-lambda. Each test opens one bit, p'_k, which is uniform when the
 *   mask is honest-uniform (its honest contribution), and P_k is a function of
 *   it. Only the N checked daBits are used.
 *
 * DZK_DABIT_LAMBDA sets lambda (default 128, so the daBit term 2^-lambda stays below the
 * product check's 2^-121). The test build reads
 * DZK_INJECT_DABIT=party:index[:x]: that party flips its binary input bit for
 * daBit number index (counted over the run), or with ":x" adds the field element
 * X to it, making the binary half a non-bit.
 */

#ifndef PROTOCOLS_MALICIOUSATLASPREP_H_
#define PROTOCOLS_MALICIOUSATLASPREP_H_

#include "AtlasPrep.h"
#include "MaliciousAtlas.h"
#include "Tools/Exceptions.h"

#include <cstdio>
#include <cstdlib>
#include <memory>

template<class T>
class MaliciousAtlasPrep : public AtlasPrep<T>
{
    typedef typename T::bit_type::part_type BT;

    // the binary part, as RingPrep::get_bit_part_proc() (private there)
    SubProcessor<BT>* bit_proc = 0;

    SubProcessor<BT>& get_bit_proc();

    void binary_bits_from_players(vector<vector<BT>>& player_bits, PRNG& G,
            SubProcessor<BT>& proc, size_t size);

public:
    static int lambda()
    {
        const char* spec = getenv("DZK_DABIT_LAMBDA");
        return spec ? atoi(spec) : 128;
    }

    MaliciousAtlasPrep(SubProcessor<T>* proc, DataPositions& usage) :
            BufferPrep<T>(usage), BitPrep<T>(proc, usage),
            ReplicatedRingPrep<T>(proc, usage),
            RingPrep<T>(proc, usage),
            SemiHonestRingPrep<T>(proc, usage),
            AtlasPrep<T>(proc, usage)
    {
    }

    ~MaliciousAtlasPrep()
    {
        if (bit_proc)
            delete bit_proc;
    }

    void buffer_dabits(ThreadQueues*);
};

template<class T>
SubProcessor<typename MaliciousAtlasPrep<T>::BT>& MaliciousAtlasPrep<T>::get_bit_proc()
{
    if (bit_proc == 0)
    {
        auto& party = GC::ShareThread<typename T::bit_type>::s();
        assert(this->proc);
        bit_proc = new SubProcessor<BT>(party.MC->get_part_MC(),
                this->proc->bit_prep, this->proc->P);
    }
    return *bit_proc;
}

template<class T>
void MaliciousAtlasPrep<T>::binary_bits_from_players(
        vector<vector<BT>>& player_bits, PRNG& G, SubProcessor<BT>& proc,
        size_t size)
{
    // as buffer_bits_from_players() (ReplicatedPrep.hpp), one bit per value,
    // drawing G in the same order as the arithmetic side draws its copy
    typedef typename BT::open_type F;
    auto& P = proc.P;
    int n_relevant = proc.protocol.get_n_relevant_players();
    player_bits.resize(n_relevant);
    auto& input = proc.input;
    input.reset_all(P);
#ifdef DZK_TEST_INJECTION
    static thread_local long count = 0;
    int party = -1;
    long index = -1;
    char mode[8] = "";
    const char* spec = getenv("DZK_INJECT_DABIT");
    if (spec)
        sscanf(spec, "%d:%ld:%7s", &party, &index, mode);
#endif
    for (int i = 0; i < n_relevant; i++)
    {
        int input_player = (this->base_player + i) % P.num_players();
        if (input.is_me(input_player))
        {
            for (size_t j = 0; j < size; j++)
            {
                F tmp = G.get_bit();
#ifdef DZK_TEST_INJECTION
                if (P.my_num() == party and count + long(j) == index)
                {
                    fprintf(stderr, "DZK test: party %d %s its binary daBit input %ld\n",
                            party, mode[0] == 'x' ? "adds X to" : "flips", index);
                    tmp += mode[0] == 'x' ? F(2) : F(1);
                }
#endif
                input.add_mine(tmp);
            }
        }
        else
            for (size_t j = 0; j < size; j++)
                input.add_other(input_player);
    }
#ifdef DZK_TEST_INJECTION
    count += size;
#endif
    input.exchange();
    for (int i = 0; i < n_relevant; i++)
        for (size_t j = 0; j < size; j++)
            player_bits[i].push_back(
                    input.finalize((this->base_player + i) % P.num_players()));
}

template<class T>
void MaliciousAtlasPrep<T>::buffer_dabits(ThreadQueues*)
{
    CODE_LOCATION
    assert(this->proc and this->protocol);
    auto& proc = *this->proc;
    auto& P = proc.P;
    auto& protocol = *this->protocol;
    auto& bproc = get_bit_proc();
    typedef typename BT::open_type F;

    const int L = lambda();
    if (L < 1)
        throw runtime_error("DZK_DABIT_LAMBDA must be at least 1");
    size_t N = BaseMachine::batch_size<T>(DATA_DABIT, this->buffer_size);
    size_t total = N + L;

    // generation, as RingPrep::buffer_dabits_without_check(): the same bits
    // from the same PRNG in both domains, XORed over t + 1 parties
    SeededPRNG G;
    PRNG G2 = G;
    vector<vector<BT>> player_bits;
    binary_bits_from_players(player_bits, G, bproc, total);
    vector<T> int_bits;
    this->buffer_ring_bits_without_check(int_bits, G2, total);
    assert(int_bits.size() == total);
    vector<BT> bin(total);
    for (size_t i = 0; i < total; i++)
    {
        bin[i] = player_bits[0][i];
        for (size_t j = 1; j < player_bits.size(); j++)
            bin[i] += player_bits[j][i];
    }

    // bitness of every binary half, for the binary product check
    for (auto& b : bin)
        MaliciousAtlas<BT>::record_product(b, b, b);

    // the subsets, from a coin opened after all contributions are fixed
    octetStream seed = protocol.coin_seed();
    PRNG G3;
    G3.SetSeed(seed.get_data());
    vector<vector<size_t>> subsets(L);
    for (int k = 0; k < L; k++)
        for (size_t i = 0; i < N; i++)
            if (G3.get_bit())
                subsets[k].push_back(i);

    // P_k = phi(m_k) prod phi(r_i), by a product tree over all k at once
    auto phi = [&](const T& x)
    {
        return T::constant(1, P.my_num()) - x * typename T::open_type(2);
    };
    vector<vector<T>> factors(L);
    for (int k = 0; k < L; k++)
    {
        factors[k].push_back(phi(int_bits[N + k]));
        for (auto i : subsets[k])
            factors[k].push_back(phi(int_bits[i]));
    }
    while (true)
    {
        bool more = false;
        for (auto& f : factors)
            more |= f.size() > 1;
        if (not more)
            break;
        protocol.init_mul();
        for (auto& f : factors)
            for (size_t i = 0; i + 1 < f.size(); i += 2)
                protocol.prepare_mul(f[i], f[i + 1]);
        protocol.exchange();
        for (auto& f : factors)
        {
            vector<T> next;
            for (size_t i = 0; i + 1 < f.size(); i += 2)
                next.push_back(protocol.finalize_mul());
            if (f.size() % 2)
                next.push_back(f.back());
            f.swap(next);
        }
    }

    // p'_k = m'_k + sum r'_i
    vector<BT> parities(L);
    for (int k = 0; k < L; k++)
    {
        parities[k] = bin[N + k];
        for (auto i : subsets[k])
            parities[k] += bin[i];
    }

    // check all products in both domains before opening anything that depends on them
    protocol.check();
    bproc.protocol.check();
    vector<T> products;
    for (auto& f : factors)
        products.push_back(f.at(0));
    vector<typename T::open_type> opened;
    proc.MC.POpen(opened, products, P);
    vector<F> opened_bin;
    bproc.MC.POpen(opened_bin, parities, P);
    // and the openings, before the values are compared
    protocol.check();
    bproc.protocol.check();

    bool ok = true;
    typename T::open_type one = 1, minus_one = -1;
    for (int k = 0; k < L; k++)
    {
        if (opened_bin[k].is_zero())
            ok &= opened[k] == one;
        else if (opened_bin[k].is_one())
            ok &= opened[k] == minus_one;
        else
            ok = false;
    }
    if (getenv("DZK_VERBOSE"))
        fprintf(stderr, "DZK daBit check: %zu daBits, %d subsets, %s\n", N, L,
                ok ? "passed" : "FAILED");
    if (not ok)
        throw mac_fail("daBit check failed: the two halves of a daBit differ");

    for (size_t i = 0; i < N; i++)
        this->dabits.push_back({int_bits[i], bin[i]});
}

#endif /* PROTOCOLS_MALICIOUSATLASPREP_H_ */
