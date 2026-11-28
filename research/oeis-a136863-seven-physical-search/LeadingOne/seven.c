/* Direct bounded physical-exponent check with the three forced column collisions. */
#ifdef LEAN_CLANG_NO_CRT_HEADERS
extern int printf(const char *, ...);
extern int atoi(const char *);
extern void *memcpy(void *,const void *,__SIZE_TYPE__);
extern void *memset(void *,int,__SIZE_TYPE__);
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif
enum { MAX=960, N=2*MAX+6, GAP=37 };
typedef unsigned long long Count;
static const char ok[]={1,1,0,0,1,0,0,1,0,0};
static unsigned char small[8][N], ysquare[MAX+1][N], fquare[N];
static int pos[7], digit[7], bound, first_a, last_a;
static unsigned stamp, ystamp[MAX+1], fstamp[MAX+1][MAX+1];
static int first_y_bad[MAX+1];
static Count prefix_count[8],trials,ylive,flive,solutions;

static void add(unsigned char *s,int e,int c) {
    while(c){c+=s[e];s[e++]=c%10;c/=10;}
}
static int first_bad(const unsigned char *s,int start,int end) {
    while(start<=end && ok[s[start]]) ++start;
    return start;
}
static void solution(void) {
    ++solutions;
    printf("solution");
    for(int i=0;i<7;i++)printf(" %d:%d",pos[i],digit[i]);
    printf("\n");
}
static void consider(int y,int f,int bad) {
    if(y<=pos[4]||y>bad||f-y<GAP||f>bound||f==2*y)return;
    if(fstamp[y][f]==stamp)return;
    fstamp[y][f]=stamp;++trials;
    /* Above the first gap of the high-7 perturbation, doubling can only
       produce allowed digits from isolated 7s. */
    int cut=2*y-f+3;
    for(int i=1;i<5;i++)if(pos[i]>=cut && digit[i]!=7)return;
    if(!ok[((y<=2*pos[4]+3?small[5][y]:0)+14)%10])return;
    if(ystamp[y]!=stamp) {
        ystamp[y]=stamp;++ylive;
        unsigned char *s=ysquare[y];
        int oldtop=2*pos[4]+3,top=2*y+3;
        if(oldtop>=y)memcpy(s+y,small[5]+y,oldtop-y+1);
        int zero=oldtop+1>y?oldtop+1:y;
        memset(s+zero,0,top-zero+1);
        for(int i=0;i<5;i++)add(s,y+pos[i],14*digit[i]);
        add(s,2*y,49);
        first_y_bad[y]=first_bad(s,y,top);
    }
    if(f>first_y_bad[y]||!ok[(ysquare[y][f]+2)%10])return;
    ++flive;
    /* f<=2y follows from the independently derived top-49 collision. */
    int oldtop=2*y+3,top=2*f+3;
    memcpy(fquare+f,ysquare[y]+f,oldtop-f+1);
    memset(fquare+oldtop+1,0,top-oldtop);
    for(int i=0;i<5;i++)add(fquare,f+pos[i],2*digit[i]);
    add(fquare,f+y,14);add(fquare,2*f,1);
    if(first_bad(fquare,f,top)>top) {
        pos[5]=y;digit[5]=7;pos[6]=f;digit[6]=1;solution();
    }
}
static void endpoints(int bad) {
    if(!++stamp){memset(ystamp,0,sizeof(ystamp));memset(fstamp,0,sizeof(fstamp));++stamp;}
    /* f=2y-pos[t]-gamma also equals u+v+beta where u,v are occupied
       nonzero physical exponents below f. The case u=v=y was excluded. */
    for(int t=0;t<5;t++)for(int g=0;g<=3;g++) {
        int w=pos[t]+g;
        for(int i=1;i<5;i++) {
            for(int b=0;b<=2;b++) {
                int y=pos[i]+b+w;
                consider(y,y+pos[i]+b,bad);
            }
            for(int j=i;j<5;j++)for(int b=0;b<=2;b++) {
                int f=pos[i]+pos[j]+b;
                if(!((f+w)&1))consider((f+w)/2,f,bad);
            }
        }
    }
}
static void prefix(int count,int bad,int hit) {
    ++prefix_count[count];
    if(count==5){if(hit)endpoints(bad);return;}
    int a=pos[1],last=pos[count-1],end=bad;
    if(end>bound-GAP-(5-count))end=bound-GAP-(5-count);
    if(!hit && end>2*a)end=2*a;
    int begin=last+1;
    if(!hit && count==4 && begin<2*a-1)begin=2*a-1;
    for(int e=begin;e<=end;e++)for(int d=1;d<=7;d+=3) {
        int occurrence=(e==2*a-1&&d==7)||(e==2*a&&(d==1||d==4));
        if(!hit&&!occurrence&&(e>=2*a||count==4))continue;
        int oldtop=2*last+3;
        if(!ok[((e<=oldtop?small[count][e]:0)+2*d)%10])continue;
        unsigned char *s=small[count+1];int top=2*e+3;
        /* Keep digits below e while forming this new five-term square:
           later y is greater than e, so only this suffix is needed. */
        if(e<=oldtop)memcpy(s+e,small[count]+e,oldtop-e+1);
        int zero=oldtop+1>e?oldtop+1:e;
        memset(s+zero,0,top-zero+1);
        for(int i=0;i<count;i++)add(s,e+pos[i],2*d*digit[i]);
        add(s,2*e,d*d);pos[count]=e;digit[count]=d;
        int b=first_bad(s,e,top);
        prefix(count+1,b>top?bound:b,hit||occurrence);
    }
}
int main(int argc,char** argv) {
    if(argc!=4)return 1;
    bound=atoi(argv[1]);first_a=atoi(argv[2]);last_a=atoi(argv[3]);
    if(bound<1||bound>MAX||first_a<2||last_a<first_a||last_a>MAX)return 2;
    pos[0]=0;digit[0]=1;digit[1]=7;
    for(int a=first_a;a<=last_a;a++) {
        if(2*a-1>bound-GAP-1)continue;
        pos[1]=a;memset(small[2],0,N);small[2][0]=1;
        add(small[2],a,14);add(small[2],2*a,49);
        prefix(2,first_bad(small[2],a,2*a+3),0);
    }
    printf("{\"bound\":%d,\"a\":[%d,%d],\"prefixes\":[%llu,%llu,%llu,%llu],\"endpoint_trials\":%llu,\"six_squares\":%llu,\"full_squares\":%llu,\"solutions\":%llu}\n",
           bound,first_a,last_a,prefix_count[2],prefix_count[3],prefix_count[4],prefix_count[5],trials,ylive,flive,solutions);
    return solutions?3:0;
}
