/*
 * malicious-atlas-party-gf128.cpp
 *
 * malicious-atlas-party.x with binary circuits over GF(2^128) instead of
 * GF(2^40), for the binary SHAKE256 prototype (docs/cryptography/binary-keccak.md).
 */

#define MALICIOUS_ATLAS_GF2N_LONG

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
#include "Protocols/MaliciousAtlas.hpp"
#include "Machines/MalRep.hpp"
#include "Machines/Atlas.hpp"

int main(int argc, const char** argv)
{
    ShamirMachineSpec<MaliciousAtlasShare>(argc, argv);
}
