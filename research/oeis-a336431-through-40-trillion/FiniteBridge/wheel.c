/* Check every n missed by the ten prime tests on a closed finite interval. */
#ifdef LEAN_CLANG_NO_CRT_HEADERS
typedef unsigned long long uint64_t;
typedef long long int64_t;
typedef __SIZE_TYPE__ size_t;
extern int printf(const char *, ...);
extern void *calloc(size_t, size_t);
extern void *malloc(size_t);
extern void exit(int);
#define PRIu64 "llu"
#define UINT64_C(x) x##ULL
#else
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#endif

typedef uint64_t u64;
static unsigned primes[] = {3,7,11,13,17,19,23,29,31,37};
static unsigned char missed[38][38];
static unsigned char *good;
static u64 **values, *storage;
static size_t *lengths;
static u64 low, high, q, checked, sum, fallback, max_fallback_index;
static unsigned exponent;

static u64 polygonal(int64_t k) {
    return (u64)(k*(5*k-3)/2);
}

static void setup(void) {
    u64 largest = high/q;
    good = calloc((size_t)largest+1,1);
    lengths = calloc((size_t)q,sizeof(*lengths));
    values = calloc((size_t)q,sizeof(*values));
    if (!good || !lengths || !values) exit(3);
    /* Witness q*m by successively appending u and v, m=u*v. */
    for (u64 u=1; u <= largest/u && u<=2*q; ++u) {
        u64 last=largest/u;
        if (last>2*q*u) last=2*q*u;
        for (u64 v=u; v<=last; ++v) good[u*v]=1;
    }
    size_t count=0;
    for (int64_t j=0;;++j) {
        int64_t k=j%2?(j+1)/2:-(j/2);
        u64 g=polygonal(k);
        if (g>=high) break;
        ++lengths[g%q]; ++count;
    }
    storage=malloc(count*sizeof(*storage));
    if (!storage) exit(3);
    size_t offset=0;
    for (u64 r=0; r<q; ++r) {
        values[r]=storage+offset; offset+=lengths[r]; lengths[r]=0;
    }
    for (size_t j=0;j<count;++j) {
        int64_t k=j%2?(int64_t)((j+1)/2):-(int64_t)(j/2);
        u64 g=polygonal(k), r=g%q;
        values[r][lengths[r]++]=g;
    }
    for (unsigned i=0;i<10;++i) {
        unsigned p=primes[i];
        for (unsigned r=0;r<p;++r) {
            missed[p][r]=1;
            for (unsigned x=0;x<p;++x)
                if ((40*r+9)%p == x*x%p) missed[p][r]=0;
        }
    }
}

static int practical(u64 n) {
    if (!n || ((n&1) && n!=1)) return 0;
    u64 sigma=1;
    for (u64 p=2;p<=n/p;p=(p==2?3:p+2)) {
        if (n%p) continue;
        if (p>sigma+1) return 0;
        u64 s=1;
        do {n/=p; s=p*s+1;} while (n%p==0);
        sigma*=s;
    }
    return n<=sigma+1;
}

static void test(u64 n) {
    ++checked; sum+=n;
    u64 r=n%q;
    unsigned hits=0;
    for (size_t i=0;i<lengths[r];++i) {
        u64 g=values[r][i];
        if (g>=n) break;
        if (good[(n-g)>>exponent] && ++hits==2) return;
    }
    ++fallback;
    hits=0;
    for (int64_t j=0;;++j) {
        int64_t k=j%2?(j+1)/2:-(j/2);
        u64 g=polygonal(k);
        if (g>=n) break;
        if (practical(n-g) && ++hits==2) {
            if ((u64)j>max_fallback_index) max_fallback_index=(u64)j;
            return;
        }
    }
    printf("fewer than two representations at %" PRIu64 "\n",n);
    exit(2);
}

static void visit(unsigned index,u64 r,u64 modulus) {
    unsigned p=primes[index];
    if (index==9) {
        u64 first=r;
        if (first<low) first+=((low-first+modulus-1)/modulus)*modulus;
        for (u64 n=first;n<=high;n+=modulus)
            if (missed[p][n%p]) test(n);
        return;
    }
    for (unsigned i=0;i<p && r<=high;++i,r+=modulus)
        if (missed[p][r%p]) visit(index+1,r,modulus*p);
}

static u64 decimal(const char *s) {
    u64 v=0;
    if (!*s) exit(1);
    while (*s) {
        if (*s<'0' || *s>'9' || v>UINT64_C(100000000000000)) exit(1);
        v=10*v+(unsigned)(*s++-'0');
    }
    return v;
}

int main(int argc,char **argv) {
    if (argc!=5) return 1;
    low=decimal(argv[1]); high=decimal(argv[2]);
    exponent=(unsigned)decimal(argv[3]);
    if (!low || low>high || high>UINT64_C(100000000000000) || exponent<4 || exponent>25)
        return 1;
    if (decimal(argv[4])) {
        unsigned rev[]={7,13,3,17,11,23,19,31,29,37};
        for (unsigned i=0;i<10;++i) primes[i]=rev[i];
    }
    q=UINT64_C(1)<<exponent;
    setup();
    visit(0,0,1);
    printf("{\"lo\":%" PRIu64 ",\"hi\":%" PRIu64 ",\"base\":%" PRIu64
           ",\"checked\":%" PRIu64 ",\"sum_mod_2_64\":%" PRIu64
           ",\"fallback\":%" PRIu64 ",\"max_fallback_position\":%" PRIu64 "}\n",
           low,high,q,checked,sum,fallback,max_fallback_index);
    return 0;
}
