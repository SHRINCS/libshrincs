/* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 * Copyright (c) 2026 remix7531 <remix7531@mailbox.org>
 */

/* The public header as a C++ caller sees it. */

#include "shrincs.h"

#include <cstdio>
#include <cstring>

int main()
{
    uint8_t sk_seed[SHRINCS_WOTS_SK_SEED_BYTES];
    uint8_t pk_seed[SHRINCS_WOTS_PK_SEED_BYTES];
    uint8_t digest[SHRINCS_WOTS_MSG_BYTES];
    uint8_t pk[SHRINCS_WOTS_PK_BYTES];
    uint8_t recovered[SHRINCS_WOTS_PK_BYTES];
    uint8_t signature[SHRINCS_WOTS_SIG_BYTES];
    const uint8_t node_height = 3;
    const uint64_t node_index = 5;
    const bool tree_balanced = true;
    const uint8_t tree_depth = 8;

    std::memset(sk_seed, 0x42, sizeof sk_seed);
    std::memset(pk_seed, 0xa5, sizeof pk_seed);
    std::memset(digest, 0x5a, sizeof digest);

    shrincs_wots_c_pubkey_gen(pk, sk_seed, pk_seed, node_height, node_index, tree_balanced, tree_depth);
    if (shrincs_wots_c_sign(signature, digest, sk_seed, pk_seed, node_height, node_index, tree_balanced, tree_depth) !=
        SHRINCS_OK) {
        (void)std::fprintf(stderr, "cxx-api: signing failed\n");
        return 1;
    }
    if (shrincs_wots_c_pubkey_from_sig(recovered, signature, digest, pk_seed, node_height, node_index) != SHRINCS_OK ||
        std::memcmp(recovered, pk, sizeof pk) != 0) {
        (void)std::fprintf(stderr, "cxx-api: the signature does not recover the public key\n");
        return 1;
    }
    digest[0] ^= 0x01;
    if (shrincs_wots_c_pubkey_from_sig(recovered, signature, digest, pk_seed, node_height, node_index) == SHRINCS_OK &&
        std::memcmp(recovered, pk, sizeof pk) == 0) {
        (void)std::fprintf(stderr, "cxx-api: a changed digest still recovers the public key\n");
        return 1;
    }
    (void)std::printf("cxx-api: ok\n");
    return 0;
}
