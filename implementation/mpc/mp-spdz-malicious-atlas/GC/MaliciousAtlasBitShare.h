/*
 * MaliciousAtlasBitShare.h
 *
 * The binary circuit of malicious-atlas-party-binchk.x: bits embedded in
 * GF(2^128), Shamir-shared, ANDs by the semi-honest ATLAS multiplication, and
 * the same checks as the prime-field circuit (Protocols/MaliciousAtlas.h):
 * every AND is recorded and verified by the distributed zero-knowledge product
 * check, with challenges in GF(2^128) itself; openings go through the king and
 * are verified by the opening check (CheckedShamirMC). This replaces MP-SPDZ's
 * malicious binary Shamir (Beaver multiplication with triples checked by
 * sacrifice, every opening with full error detection), whose cost per AND
 * grows linearly with n.
 *
 * - The GC protocol forwards check() to the part protocol (MP-SPDZ's
 *   VectorProtocol does not), so ShareThread::check(), which every binary
 *   reveal runs first, verifies all ANDs and openings recorded since the last
 *   check.
 * - A binary reveal is checked again right after its opening, before any
 *   party uses the values, as SubProcessor::POpen does for the arithmetic
 *   circuit. (MP-SPDZ's GC reveal checks only before.)
 * - The program uses no random binary bits (only daBits), so the part prep
 *   refuses to make them: there is no square root in characteristic 2, and
 *   bits from the parties' inputs would need their own bitness claims.
 */

#ifndef GC_MALICIOUSATLASBITSHARE_H_
#define GC_MALICIOUSATLASBITSHARE_H_

#include "Protocols/MaliciousAtlasShare.h"
#include "Protocols/MaliciousAtlas.h"
#include "Protocols/ReplicatedPrep.h"
#include "GC/TinySecret.h"
#include "GC/VectorProtocol.h"
#include "GC/CcdPrep.h"
#include "GC/TinyMC.h"
#include "GC/VectorInput.h"
#include "GC/ShareSecret.h"
#include "GC/ShareThread.h"
#include "Math/Bit.h"

namespace GC
{

template<class T> class MaliciousAtlasBitSecret;

/** Preprocessing of the part share: the ATLAS multiplication needs none */
template<class T>
class MaliciousAtlasBitPrep : public ReplicatedPrep<T>
{
public:
    MaliciousAtlasBitPrep(SubProcessor<T>* proc, DataPositions& usage) :
            BufferPrep<T>(usage), BitPrep<T>(proc, usage),
            ReplicatedRingPrep<T>(proc, usage),
            RingPrep<T>(proc, usage),
            SemiHonestRingPrep<T>(proc, usage),
            ReplicatedPrep<T>(proc, usage)
    {
    }

    MaliciousAtlasBitPrep(DataPositions& usage, int = 0) :
            MaliciousAtlasBitPrep(0, usage)
    {
    }

    template<class U>
    MaliciousAtlasBitPrep(DataPositions& usage, GC::ShareThread<U>&, int = 0) :
            MaliciousAtlasBitPrep(0, usage)
    {
    }

    void buffer_triples()
    {
        throw runtime_error("malicious ATLAS binary circuit: no triples are used");
    }

    void buffer_bits()
    {
        throw runtime_error("malicious ATLAS binary circuit: random binary bits are "
                "not implemented (use daBits)");
    }

    void buffer_squares()
    {
        throw not_implemented();
    }

    void buffer_inverses()
    {
        throw not_implemented();
    }
};

/** One bit, Shamir-shared over T = GF(2^k) */
template<class T>
class MaliciousAtlasBitShare : public ShamirShare<T>,
        public ShareSecret<MaliciousAtlasBitSecret<T>>
{
    typedef MaliciousAtlasBitShare This;

public:
    typedef ShamirShare<T> super;

    typedef Bit clear;

    typedef MaliciousAtlas<This> Protocol;
#ifdef DZK_TEST_INJECTION
    typedef InjectingShamirMC<This> MAC_Check;
#else
    typedef CheckedShamirMC<This> MAC_Check;
#endif
    typedef MAC_Check Direct_MC;
    typedef ShamirInput<This> Input;
    typedef MaliciousShamirPO<This> PO;
    typedef SpecificPrivateOutput<This> PrivateOutput;
    typedef MaliciousAtlasBitPrep<This> LivePrep;
    typedef LivePrep TriplePrep;
    typedef ShamirShare<T> Honest;

    typedef This small_type;

    typedef NoShare bit_type;

    static const int default_length = 1;

    static const bool malicious = true;

    static string name()
    {
        return "Malicious ATLAS bits";
    }

    static MAC_Check* new_mc(typename super::mac_key_type)
    {
        return new MAC_Check;
    }

    /// a binary reveal: check before (ShareSecret) and after the opening
    template<class U>
    static void reveal_inst(U& processor, const ArgVector& args)
    {
        ShareSecret<MaliciousAtlasBitSecret<T>>::reveal_inst(processor, args);
        ShareThread<MaliciousAtlasBitSecret<T>>::s().check();
    }

    MaliciousAtlasBitShare()
    {
    }

    MaliciousAtlasBitShare(const MaliciousAtlasBitSecret<T>& other) :
            super(other.get_bit(0))
    {
    }

    template<class U>
    MaliciousAtlasBitShare(const U& other) :
            super(other)
    {
    }

    void XOR(const This& a, const This& b)
    {
        *this = a + b;
    }

    void public_input(bool input)
    {
        *this = input;
    }

    This& operator^=(const This& other)
    {
        *this += other;
        return *this;
    }

    This get_bit(int i)
    {
        assert(i == 0);
        return *this;
    }
};

template<class T>
const int MaliciousAtlasBitShare<T>::default_length;

/** The GC protocol: VectorProtocol with check() forwarded to the part protocol */
template<class T>
class CheckedVectorProtocol : public VectorProtocol<T>
{
public:
    CheckedVectorProtocol(Player& P) :
            VectorProtocol<T>(P)
    {
    }

    void check()
    {
        this->get_part().check();
    }
};

template<class T>
class MaliciousAtlasBitSecret : public VectorSecret<MaliciousAtlasBitShare<T>>
{
    typedef MaliciousAtlasBitSecret This;
    typedef VectorSecret<MaliciousAtlasBitShare<T>> super;

public:
    typedef TinyMC<This> MC;
    typedef MC MAC_Check;
    typedef CheckedVectorProtocol<This> Protocol;
    typedef CcdPrep<This> LivePrep;
    typedef VectorInput<This> Input;

    typedef typename This::part_type check_type;

    static string type_short()
    {
        return "MAB";
    }

    static MC* new_mc(typename super::mac_key_type mac_key)
    {
        return new MC(mac_key);
    }

    MaliciousAtlasBitSecret()
    {
    }

    MaliciousAtlasBitSecret(const typename This::part_type& other) :
            super(other)
    {
    }

    MaliciousAtlasBitSecret(const typename super::super& other) :
            super(other)
    {
    }

    MaliciousAtlasBitSecret(const typename This::part_type::super& other) :
            super(other)
    {
    }

    MaliciousAtlasBitSecret(const GC::Clear& other) :
            super(other)
    {
    }
};

} /* namespace GC */

#endif /* GC_MALICIOUSATLASBITSHARE_H_ */
