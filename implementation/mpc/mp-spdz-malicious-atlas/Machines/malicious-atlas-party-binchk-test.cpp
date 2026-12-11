/*
 * malicious-atlas-party-binchk-test.cpp
 *
 * Test build of malicious-atlas-party-binchk.x: DZK_INJECT(_BIN), DZK_INJECT_OPEN(_BIN)
 * and DZK_INJECT_DABIT let one party deviate. Otherwise the same as:
 *
 * malicious-atlas-party.x with binary circuits over GF(2^128) secured by the
 * overlay's own checks (GC/MaliciousAtlasBitShare.h) instead of MP-SPDZ's
 * Beaver multiplication with sacrifice, for the binary SHAKE256 of
 * docs/cryptography/binary-keccak.md.
 */

#define MALICIOUS_ATLAS_BINCHK
#define DZK_TEST_INJECTION

#include "Math/Bit.h"
#include "Math/gf2nlong.h"

// Math/Bit.cpp instantiates this for GF(2^8) and GF(2^40) only.
template<>
Bit::Bit(const gf2n_<int128>& other) :
        super(other.get_bit(0))
{
    assert(other.is_one() or other.is_zero());
}

#include "Protocols/MaliciousAtlasShare.h"
#include "GC/MaliciousAtlasBitShare.h"
#include "Protocols/MaliciousAtlas.hpp"
#include "Protocols/MaliciousAtlasPrep.h"
#include "Machines/MalRep.hpp"
#include "Machines/Atlas.hpp"

int main(int argc, const char** argv)
{
    ShamirMachineSpec<MaliciousAtlasShare>(argc, argv);
}
