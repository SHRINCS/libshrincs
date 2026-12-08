/* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 * Copyright (c) 2026 remix7531 <remix7531@mailbox.org>
 */

/* _DEFAULT_SOURCE (for getentropy(3) and getline(3)) is set in test/dune so
   every test TU sees the same feature-test gates. */

#include "common.h"

#include <stdio.h>
#include <unistd.h>
#include <sys/random.h>

const char *status_str(enum test_status s)
{
    switch (s) {
        case T_OK:
            return "ok";
        case T_FAIL:
            return "FAIL";
        case T_SKIP:
            return "SKIP";
        case T_ERROR:
            return "ERROR";
    }
    return "?";
}

/* getentropy(3) gives at most 256 bytes per call. */
enum { ENTROPY_CHUNK = 256 };

int fill_random(uint8_t *buf, size_t n)
{
    while (n > 0) {
        size_t chunk = n < ENTROPY_CHUNK ? n : ENTROPY_CHUNK;
        if (getentropy(buf, chunk) != 0) {
            return -1;
        }
        buf += chunk;
        n -= chunk;
    }
    return 0;
}

int read_exact(FILE *f, void *buf, size_t n)
{
    return fread(buf, 1, n, f) == n ? 0 : -1;
}
