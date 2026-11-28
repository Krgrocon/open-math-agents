/* Exact finite range checker for A373421. Build with a C11 compiler. */
#ifdef LEAN_CLANG_NO_CRT_HEADERS
typedef __UINT64_TYPE__ uint64_t;
typedef __UINT32_TYPE__ uint32_t;
typedef __SIZE_TYPE__ size_t;
typedef struct opaque_file FILE;
extern int printf(const char *, ...);
extern void *calloc(size_t, size_t);
extern void free(void *);
extern FILE *fopen(const char *, const char *);
extern int fclose(FILE *);
extern size_t fwrite(const void *, size_t, size_t, FILE *);
#else
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#endif

typedef unsigned long long printable;
enum { QUICK = 192 };
static uint64_t bound, practical_count, *bitmap;
static uint32_t *primes;
static size_t prime_count;

/* Ordered prime powers. sigma is computed from the multiplicative formula. */
static void generate(uint64_t value, uint64_t sigma, size_t next) {
    bitmap[value / 64] |= (uint64_t)1 << (value % 64);
    ++practical_count;
    uint64_t remaining = bound / value, upper = remaining;
    if (upper > sigma + 1) upper = sigma + 1;
    for (size_t j = next; j < prime_count && primes[j] <= upper; ++j) {
        uint64_t p = primes[j], power = p, term_sum = 1 + p;
        for (;;) {
            generate(value * power, sigma * term_sum, j + 1);
            if (power > remaining / p) break;
            power *= p;
            term_sum += power;
        }
    }
}

static int is_practical(uint64_t n) {
    return (int)((bitmap[n/64] >> (n%64)) & 1);
}

static uint64_t pentagonal(uint64_t k) {
    return k == 0 ? 0 : k * (3*k-1) / 2;
}

/* Bits at index n in this result equal practical[n-shift], with negative
   indices and practical[0] defined to be zero. */
static uint64_t shifted_word(size_t w, uint64_t shift) {
    size_t offset = (size_t)(shift/64);
    unsigned bits = (unsigned)(shift%64);
    if (w < offset) return 0;
    size_t pos = w-offset;
    uint64_t result = bitmap[pos] << bits;
    if (bits && pos) result |= bitmap[pos-1] >> (64-bits);
    return result;
}

static int write_bitmap(const char *path, size_t words) {
    FILE *f = fopen(path, "wb");
    if (!f) return 0;
    unsigned char buffer[8192];
    for (size_t i=0; i<words;) {
        size_t n = words-i < sizeof(buffer)/8 ? words-i : sizeof(buffer)/8;
        for (size_t j=0; j<n; ++j)
            for (unsigned b=0; b<8; ++b)
                buffer[8*j+b]=(unsigned char)(bitmap[i+j]>>(8*b));
        if (fwrite(buffer,8,n,f)!=n) { fclose(f); return 0; }
        i += n;
    }
    return fclose(f)==0;
}

int main(int argc, char **argv) {
    if (argc<2 || argc>3 || !*argv[1]) return 2;
    for (const char *a=argv[1]; *a; ++a) {
        if (*a<'0' || *a>'9' || bound>1000000000ULL) return 2;
        bound=10*bound+(unsigned)(*a-'0');
    }
    if (!bound || bound>10000000000ULL) return 2;
    size_t words = (size_t)(bound/64+1);
    bitmap=calloc(words,sizeof(*bitmap));
    if (!bitmap) return 3;
    /* sigma(v)/v <= sum_{i<=v} 1/i <= 1+ceil(log2(v)) <= 35 here.
       An admissible new p satisfies p<=sigma(v)+1<=36v and pv<=bound. */
    uint32_t limit=1;
    while ((uint64_t)limit*limit < 36*bound) ++limit;
    unsigned char *composite=calloc((size_t)limit+1,1);
    primes=calloc((size_t)limit+1,sizeof(*primes));
    if (!composite || !primes) return 3;
    for (uint32_t p=2;p<=limit;++p) {
        if (composite[p]) continue;
        primes[prime_count++]=p;
        if (p<=limit/p)
            for (uint32_t j=p*p;j<=limit;j+=p) composite[j]=1;
    }
    free(composite);
    generate(1,1,0);
    free(primes);
    if (argc==3 && !write_bitmap(argv[2],words)) return 4;

    uint64_t shift[QUICK], fallbacks=0, late_covered=0, highest_late_k=0;
    uint64_t exceptions=0;
    for (unsigned k=0;k<QUICK;++k) shift[k]=pentagonal(k);
    printf("{\"limit\":%llu,\"number_practical\":%llu,\"quick_indices\":%u,\"exceptions\":[",
           (printable)bound,(printable)practical_count,(unsigned)QUICK);
    for (size_t w=0;w<words;++w) {
        uint64_t missing=~(uint64_t)0;
        if (w==0) missing &= ~(uint64_t)1;
        if (w==words-1 && bound%64<63)
            missing &= ((uint64_t)1 << (bound%64+1))-1;
        for (unsigned k=0;k<QUICK && missing;++k)
            missing &= ~shifted_word(w,shift[k]);
        while (missing) {
            unsigned bit=0;
            uint64_t bits=missing;
            while (!(bits&1)) { ++bit; bits >>= 1; }
            missing &= missing-1;
            uint64_t n=(uint64_t)w*64+bit, k=QUICK;
            ++fallbacks;
            while (pentagonal(k)<n && !is_practical(n-pentagonal(k))) ++k;
            if (pentagonal(k)<n) {
                ++late_covered;
                if (highest_late_k<k) highest_late_k=k;
            } else {
                printf("%s%llu",exceptions?",":"",(printable)n);
                ++exceptions;
            }
        }
    }
    printf("],\"exception_count\":%llu,\"fallbacks\":%llu,\"late_covered\":%llu,"
           "\"largest_late_least_index\":%llu}\n",(printable)exceptions,(printable)fallbacks,
           (printable)late_covered,(printable)highest_late_k);
    free(bitmap);
    return 0;
}
