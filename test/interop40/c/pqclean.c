#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "api.h"

/* PREFIX and api.h are supplied by one upstream clean implementation. */
#define CAT_INNER(a, b) a##b
#define CAT(a, b) CAT_INNER(a, b)
#define KEM(suffix) CAT(PREFIX, suffix)

static void fail(const char *message) {
    fprintf(stderr, "%s\n", message);
    exit(EXIT_FAILURE);
}

static void load(const char *path, unsigned char *out, size_t n) {
    FILE *f = fopen(path, "rb");
    if (!f || fread(out, 1, n, f) != n || fgetc(f) != EOF || ferror(f)) {
        fail("invalid input size or unreadable input");
    }
    if (fclose(f) != 0) {
        fail("closing input failed");
    }
}

static void save(const char *path, const unsigned char *data, size_t n) {
    FILE *f = fopen(path, "wb");
    if (!f || fwrite(data, 1, n, f) != n || fclose(f) != 0) {
        fail("writing output failed");
    }
}

int main(int argc, char **argv) {
    unsigned char pk[KEM(_CRYPTO_PUBLICKEYBYTES)];
    unsigned char sk[KEM(_CRYPTO_SECRETKEYBYTES)];
    unsigned char ct[KEM(_CRYPTO_CIPHERTEXTBYTES)];
    unsigned char ss[KEM(_CRYPTO_BYTES)];

    if (argc == 4 && strcmp(argv[1], "generate") == 0) {
        if (KEM(_crypto_kem_keypair)(pk, sk) != 0) {
            fail("key generation failed");
        }
        save(argv[2], pk, sizeof pk);
        save(argv[3], sk, sizeof sk);
    } else if (argc == 5 && strcmp(argv[1], "encapsulate") == 0) {
        load(argv[2], pk, sizeof pk);
        if (KEM(_crypto_kem_enc)(ct, ss, pk) != 0) {
            fail("encapsulation failed");
        }
        save(argv[3], ct, sizeof ct);
        save(argv[4], ss, sizeof ss);
    } else if (argc == 5 && strcmp(argv[1], "decapsulate") == 0) {
        load(argv[2], sk, sizeof sk);
        load(argv[3], ct, sizeof ct);
        if (KEM(_crypto_kem_dec)(ss, ct, sk) != 0) {
            fail("decapsulation failed");
        }
        save(argv[4], ss, sizeof ss);
    } else {
        fail("invalid operation or number of arguments");
    }
    return EXIT_SUCCESS;
}
