/*
 * malicious-atlas-party.cpp
 *
 * ATLAS with security with abort against a malicious minority, for small
 * prime fields (see Protocols/MaliciousAtlas.h).
 */

#include "Protocols/MaliciousAtlasShare.h"
#include "Protocols/MaliciousAtlas.hpp"
#include "Machines/MalRep.hpp"
#include "Machines/Atlas.hpp"

int main(int argc, const char** argv)
{
    ShamirMachineSpec<MaliciousAtlasShare>(argc, argv);
}
