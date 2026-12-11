/*
 * MaliciousAtlasShare.h
 *
 * Shamir sharing with the ATLAS multiplication, checked against a malicious
 * minority (see MaliciousAtlas.h).
 */

#ifndef PROTOCOLS_MALICIOUSATLASSHARE_H_
#define PROTOCOLS_MALICIOUSATLASSHARE_H_

#include "ShamirShare.h"
#include "MaliciousShamirMC.h"
#include "CheckedShamirMC.h"

#include <cstdio>
#include <cstdlib>
#include <type_traits>

template<class T> class MaliciousAtlas;
template<class T> class AtlasPrep;
template<class T> class MaliciousAtlasPrep;
template<class T> class MaliciousShamirPO;
template<class T> class SpecificPrivateOutput;

namespace GC
{
template<class T> class MaliciousCcdSecret;
template<class T> class MaliciousAtlasBitSecret;
}

#ifdef DZK_TEST_INJECTION
/**
 * Test only: DZK_INJECT_OPEN=party:index makes that party send its share plus
 * one in opened value number index (counted from 0 over the whole run).
 * DZK_INJECT_OPEN_BIN does the same for the openings over GF(2^k) (the binary
 * circuit), which are counted separately.
 */
template<class T>
class InjectingShamirMC : public CheckedShamirMC<T>
{
    int me = -1;

public:
    InjectingShamirMC() {}
    InjectingShamirMC(const typename T::mac_key_type&, int = 0, int = 0) {}
    InjectingShamirMC(const typename T::mac_key_type&, Names&, int = 0, int = 0) {}

    void init_open(const Player& P, int n = 0)
    {
        me = P.my_num();
        CheckedShamirMC<T>::init_open(P, n);
    }

    void prepare_open(const T& secret, int n = -1)
    {
        static thread_local long count = 0;
        static int party = -1;
        static long index = -1;
        static bool loaded = false;
        if (not loaded)
        {
            const bool binary = not std::remove_cv_t<
                    decltype(T::open_type::prime_field)>::value;
            const char* spec = getenv(binary ? "DZK_INJECT_OPEN_BIN" : "DZK_INJECT_OPEN");
            if (spec)
                sscanf(spec, "%d:%ld", &party, &index);
            loaded = true;
        }
        T share = secret;
        if (me == party and count == index)
        {
            fprintf(stderr, "DZK test: party %d sends a wrong share in %sopening %ld\n",
                    party, std::remove_cv_t<decltype(T::open_type::prime_field)>::value ?
                            "" : "binary ", index);
            share += typename T::open_type(1);
        }
        count++;
        CheckedShamirMC<T>::prepare_open(share, n);
    }
};
#endif

template<class T>
class MaliciousAtlasShare : public ShamirShare<T>
{
    typedef MaliciousAtlasShare This;
    typedef ShamirShare<T> super;

public:
    typedef MaliciousAtlas<This> Protocol;
    typedef ShamirInput<This> Input;
#ifdef DZK_TEST_INJECTION
    typedef InjectingShamirMC<This> MAC_Check;
#else
    typedef CheckedShamirMC<This> MAC_Check;
#endif
    typedef MAC_Check Direct_MC;  // the check opens with MaliciousShamirMC itself
    typedef MaliciousShamirPO<This> PO;
    typedef SpecificPrivateOutput<This> PrivateOutput;
#ifdef MALICIOUS_ATLAS_BINCHK
    // daBits with a bitness and a cross-domain consistency check
    typedef MaliciousAtlasPrep<This> LivePrep;
#else
    typedef AtlasPrep<This> LivePrep;
#endif
    typedef LivePrep TriplePrep;
    typedef ShamirShare<T> Honest;

#ifndef NO_MIXED_CIRCUITS
    // Binary circuits run MP-SPDZ's malicious Shamir (Beaver multiplication with
    // sacrificed triples), with bits embedded in GF(2^40), or in GF(2^128) in
    // malicious-atlas-party-gf128.x. malicious-atlas-party-binchk.x runs them
    // with this protocol and its checks over GF(2^128) instead
    // (GC/MaliciousAtlasBitShare.h).
#if defined(MALICIOUS_ATLAS_BINCHK)
    typedef GC::MaliciousAtlasBitSecret<gf2n_long> bit_type;
#elif defined(MALICIOUS_ATLAS_GF2N_LONG)
    typedef GC::MaliciousCcdSecret<gf2n_long> bit_type;
#else
    typedef GC::MaliciousCcdSecret<gf2n_short> bit_type;
#endif
#endif

    static const bool malicious = true;

    // Random bits always come from squares of random elements, so the check
    // covers every multiplication that makes them.
    const static int bit_generation_threshold = 0;

    static string alt()
    {
        return "";
    }

    MaliciousAtlasShare()
    {
    }
    template<class U>
    MaliciousAtlasShare(const U& other) :
            super(other)
    {
    }
};

#endif /* PROTOCOLS_MALICIOUSATLASSHARE_H_ */
