/* Two distinct generalized heptagonal witnesses for A336431 Conjecture 1. */
#define main ordinary_polygonal_main
#include "polygonal.c"
#undef main

/* Increasing values for indices 0,1,-1,2,-2,... . */
static uint64_t heptagonal(size_t i) {
    uint64_t j=(uint64_t)(i/2+i%2);
    return i%2 ? j*(5*j-3)/2 : j*(5*j+3)/2;
}

int main(int argc,char **argv) {
    if (argc!=3) return 2;
    uint64_t limit=0;
    for (const char *a=argv[1]; *a; ++a) {
        if (*a<'0'||*a>'9'||limit>1000000000ULL) return 2;
        limit=10*limit+(unsigned)(*a-'0');
    }
    if (!limit||limit>10000000000ULL) return 2;
    size_t words=(size_t)(limit/64+1);
    uint64_t *table=calloc(words,sizeof(*table));
    if (!table) return 3;
    FILE *f=fopen(argv[2],"rb");
    if (!f||!load(f,table,words)||fclose(f)) return 4;
    size_t count=0;
    while (heptagonal(count)<limit) ++count;
    uint64_t *numbers=calloc(count,sizeof(*numbers));
    if (!numbers) return 3;
    for (size_t i=0;i<count;++i) numbers[i]=heptagonal(i);
    size_t quick=count<WINDOW?count:WINDOW;
    uint64_t rare=0, fallback=0;
    printf("{\"limit\":%llu,\"quick_indices\":%llu,\"fewer_than_two\":[",
           (printable)limit,(printable)quick);
    for (size_t w=0;w<words;++w) {
        uint64_t left=(uint64_t)w*64, missing=~(uint64_t)0, seen=0;
        if (!w) missing&=~(uint64_t)1;
        if (limit-left<63) missing&=((uint64_t)1<<(limit-left+1))-1;
        for (size_t i=0;i<quick && missing;++i) {
            uint64_t hit=pattern(table,words,left,numbers[i]);
            missing&=~(seen&hit);
            seen|=hit;
        }
        while (missing) {
            unsigned bit=0;
            uint64_t t=missing;
            while (!(t&1)) {++bit;t>>=1;}
            missing&=missing-1;
            uint64_t n=left+bit;
            unsigned found=(unsigned)((seen>>bit)&1);
            ++fallback;
            for (size_t i=quick;i<count && numbers[i]<n && found<2;++i) {
                uint64_t d=n-numbers[i];
                found+=(unsigned)((table[d/64]>>(d%64))&1);
            }
            if (found<2) {
                printf("%s[%llu,%u]",rare?",":"",(printable)n,found);
                ++rare;
            }
        }
    }
    printf("],\"fallbacks\":%llu,\"rare_count\":%llu}\n",(printable)fallback,(printable)rare);
    free(numbers);free(table);
    return 0;
}
