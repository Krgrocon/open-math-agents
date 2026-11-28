/* Exact prime counts and their difference in the two nonzero classes mod 3.
   Build with: cc -O3 -std=c11 prime_race.c -o prime_race
   Run without arguments for the counterexample, or provide positive cutoffs. */
#include <stdint.h>
#include <stddef.h>
#ifdef LEAN_CLANG_NO_CRT_HEADERS
extern void *calloc(size_t, size_t);
extern void free(void *);
extern int printf(const char *, ...);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef struct {
    int64_t count;
    int64_t imbalance;
} Totals;

static Totals unsieved(uint64_t v) {
    /* Sum of the nonprincipal character on 1..v is 1 exactly when v = 1 mod 3.
       The sieve starts at 2, so remove the weight at 1. */
    return (Totals){(int64_t)v - 1, (int64_t)(v % 3 == 1) - 1};
}

static void strike(Totals *at, Totals multipliers, Totals below_prime, int chi) {
    at->count -= multipliers.count - below_prime.count;
    at->imbalance -= chi * (multipliers.imbalance - below_prime.imbalance);
}

static int census(uint64_t x, Totals *answer) {
    uint64_t r = 1;
    while ((r + 1) * (r + 1) <= x) ++r;
    Totals *small = calloc((size_t)r + 1, sizeof(*small));
    Totals *large = calloc((size_t)r + 1, sizeof(*large));
    if (!small || !large) {
        free(small);
        free(large);
        return 0;
    }
    for (uint64_t i = 1; i <= r; ++i) {
        small[i] = unsieved(i);
        large[i] = unsieved(x / i);
    }
    for (uint64_t p = 2; p <= r; ++p) {
        const Totals below_prime = small[p - 1];
        if (small[p].count == below_prime.count) continue;
        const int chi = p % 3 == 0 ? 0 : (p % 3 == 1 ? 1 : -1);
        const uint64_t square = p * p;
        const uint64_t last = x / square < r ? x / square : r;
        /* Descending represented argument preserves pre-strike multiplier sums. */
        for (uint64_t i = 1; i <= last; ++i) {
            const uint64_t ip = i * p;
            const Totals multipliers = ip <= r ? large[ip] : small[x / ip];
            strike(&large[i], multipliers, below_prime, chi);
        }
        for (uint64_t v = r; v >= square; --v)
            strike(&small[v], small[v / p], below_prime, chi);
    }
    *answer = large[1];
    free(small);
    free(large);
    return 1;
}

static int report(uint64_t x) {
    Totals a;
    if (!census(x, &a)) return 2;
    const int64_t split = a.count - (x >= 3);
    printf("%llu %lld %lld %lld %lld\n", (unsigned long long)x, (long long)a.count,
           (long long)((split + a.imbalance) / 2), (long long)((split - a.imbalance) / 2),
           (long long)a.imbalance);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 1) return report(608981813029ULL);
    for (int i = 1; i < argc; ++i) {
        uint64_t x = 0;
        for (const char *p = argv[i]; *p; ++p) {
            if (*p < '0' || *p > '9') return 1;
            x = 10 * x + (uint64_t)(*p - '0');
            if (x > 1000000000000ULL) return 1;
        }
        if (!x) return 1;
        if (report(x)) return 2;
    }
    return 0;
}
