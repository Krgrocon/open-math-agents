/* Independent verifier of polygonal coverage on the complete practical bitmap.
   Input bytes are little-endian bits. The first-difference enumeration works
   for all the ordinary polygonal orders below and explicitly includes k=0. */
#ifdef LEAN_CLANG_NO_CRT_HEADERS
typedef __UINT64_TYPE__ uint64_t;
typedef __SIZE_TYPE__ size_t;
typedef struct opaque_file FILE;
extern int printf(const char *, ...);
extern void *calloc(size_t,size_t);
extern void free(void *);
extern FILE *fopen(const char *,const char *);
extern int fclose(FILE *);
extern size_t fread(void *,size_t,size_t,FILE *);
extern int fgetc(FILE *);
#else
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#endif

typedef unsigned long long printable;
enum { WINDOW = 320 };

static int load(FILE *f, uint64_t *table, size_t count) {
    unsigned char buf[8192];
    for (size_t i=0;i<count;) {
        size_t n=count-i<sizeof(buf)/8 ? count-i : sizeof(buf)/8;
        if (fread(buf,8,n,f)!=n) return 0;
        for (size_t j=0;j<n;++j) {
            uint64_t v=0;
            for (unsigned k=0;k<8;++k) v|=(uint64_t)buf[8*j+k]<<(8*k);
            table[i+j]=v;
        }
        i+=n;
    }
    return fgetc(f)<0;
}

static uint64_t pattern(const uint64_t *table,size_t words,uint64_t left,uint64_t polygon) {
    if (polygon>left) {
        uint64_t gap=polygon-left;
        return gap>=64 ? 0 : table[0]<<gap;
    }
    uint64_t source=left-polygon;
    size_t i=(size_t)(source/64);
    unsigned r=(unsigned)(source%64);
    uint64_t found=table[i]>>r;
    if (r && i+1<words) found|=table[i+1]<<(64-r);
    return found;
}

int main(int argc,char **argv) {
    if (argc!=4) return 2;
    uint64_t limit=0;
    unsigned order=0;
    for (const char *a=argv[1];*a;++a) {
        if (*a<'0'||*a>'9'||limit>1000000000ULL) return 2;
        limit=10*limit+(unsigned)(*a-'0');
    }
    for (const char *a=argv[2];*a;++a) {
        if (*a<'0'||*a>'9'||order>99) return 2;
        order=10*order+(unsigned)(*a-'0');
    }
    if (!(order==5||order==9||order==11||order==14||order==15)||!limit||limit>10000000000ULL) return 2;
    size_t words=(size_t)(limit/64+1);
    uint64_t *table=calloc(words,sizeof(*table));
    if (!table) return 3;
    FILE *f=fopen(argv[3],"rb");
    if (!f||!load(f,table,words)||fclose(f)) return 4;

    size_t count=0;
    uint64_t value=0,step=1;
    while (value<limit) {++count;value+=step;step+=order-2;}
    uint64_t *numbers=calloc(count,sizeof(*numbers));
    if (!numbers) return 3;
    value=0;step=1;
    for (size_t i=0;i<count;++i) {numbers[i]=value;value+=step;step+=order-2;}
    size_t quick=count<WINDOW?count:WINDOW;
    uint64_t total=0, fallback=0, largest_k=0;
    printf("{\"order\":%u,\"limit\":%llu,\"quick_indices\":%llu,\"exceptions\":[",order,
           (printable)limit,(printable)quick);
    for (size_t word=0;word<words;++word) {
        uint64_t left=(uint64_t)word*64;
        uint64_t uncovered=~(uint64_t)0;
        if (left==0) uncovered &= ~(uint64_t)1;
        if (limit-left<63) uncovered &= ((uint64_t)1<<(limit-left+1))-1;
        for (size_t k=0;k<quick && uncovered;++k)
            uncovered &= ~pattern(table,words,left,numbers[k]);
        while (uncovered) {
            uint64_t tail=uncovered;
            unsigned pos=0;
            while ((tail&1)==0) {++pos;tail>>=1;}
            uint64_t n=left+pos;
            uncovered &= uncovered-1;
            ++fallback;
            size_t k=quick;
            while (k<count && numbers[k]<n) {
                uint64_t a=n-numbers[k];
                if ((table[a/64]>>(a%64))&1) break;
                ++k;
            }
            if (k==count||numbers[k]>=n) {
                printf("%s%llu",total?",":"",(printable)n);
                ++total;
            } else if (k>largest_k) {
                largest_k=k;
            }
        }
    }
    printf("],\"exception_count\":%llu,\"fallbacks\":%llu,\"largest_late_least_index\":%llu}\n",
           (printable)total,(printable)fallback,(printable)largest_k);
    free(numbers);free(table);
    return 0;
}
