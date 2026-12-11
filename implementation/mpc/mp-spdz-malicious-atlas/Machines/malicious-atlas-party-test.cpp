/*
 * malicious-atlas-party-test.cpp
 *
 * Test build of malicious-atlas-party: DZK_INJECT and DZK_INJECT_OPEN let one
 * party deviate (see Protocols/MaliciousAtlas.hpp, MaliciousAtlasShare.h).
 */

#define DZK_TEST_INJECTION

#include "Protocols/MaliciousAtlasShare.h"
#include "Protocols/MaliciousAtlas.hpp"
#include "Machines/MalRep.hpp"
#include "Machines/Atlas.hpp"

int main(int argc, const char** argv)
{
    ShamirMachineSpec<MaliciousAtlasShare>(argc, argv);
}
