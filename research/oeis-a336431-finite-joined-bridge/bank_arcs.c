/* Derive the zero/one-depth arcs by a disjoint valuation class of each center. */
#ifdef LEAN_CLANG_NO_CRT_HEADERS
typedef __SIZE_TYPE__ size_t;
extern int scanf(const char *,...);extern int printf(const char *,...);extern int puts(const char *);
extern void *realloc(void *,size_t);extern void free(void *);extern void exit(int);
extern void qsort(void *,size_t,size_t,int (*)(const void *,const void *));
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef long long S;
typedef struct {int x,v;} Event;
typedef struct {int a,b;} Span;
static const int P=327680000;
static Event *events;static size_t ne,ce;
static void event(int x,int v){if(ne==ce){ce=ce?2*ce:1024;events=realloc(events,ce*sizeof(*events));if(!events)exit(2);}events[ne++]=(Event){x,v};}
static int cmp(const void *a,const void *b){int x=((const Event*)a)->x,y=((const Event*)b)->x;return (x>y)-(x<y);}
static void span(S a,S b){if(a<0)a=0;if(b>P)b=P;if(a<b){event((int)a,1);event((int)b,-1);}}
static S ceilroot(S x){S l=0,r=1000000;while(r-l>1){S m=(l+r)/2;if(5*m*m>=x)r=m;else l=m;}return r;}
int main(void){
    int lo,hi;
    while(scanf("%d %d",&lo,&hi)==2){
        if(lo<1000||hi>300000||lo>hi)return 3;
        ne=0;event(0,0);event(P,0);int out=lo-1;
        for(int e=5;e<=18;e++)for(int f=0,p5=1;f<=4;f++,p5*=5){
            S two=1LL<<e, q=two*p5,sigma=(2*two-1)*((5*p5-1)/4);
            S delta=5LL*hi*hi-2*q*(sigma+1), s=delta<=0?0:1+ceilroot(delta);
            if(s>out)continue;
            for(S j=-(out/(2*q));j<=(P+out)/(2*q);j++){
                /* Every center occurs under the largest bank modulus dividing it. */
                if((e<18 && j%2==0)||(f<4 && j%5==0))continue;
                S z=2*q*j;
                if(s){span(z-out,z-s);span(z+s,z+out);}else span(z-out,z+out);
            }
        }
        qsort(events,ne,sizeof(*events),cmp);
        for(int bound=0;bound<2;bound++){
            int prev=0,level=0,last_a=-1,last_b=-1;printf("layer %d\n",bound);
            for(size_t i=0;i<ne;){
                int x=events[i].x;
                if(x>prev&&level<=bound){
                    if(last_b==prev)last_b=x;
                    else{if(last_a>=0)printf("%d %d\n",last_a,last_b);last_a=prev;last_b=x;}
                }
                while(i<ne&&events[i].x==x)level+=events[i++].v;
                prev=x;
            }
            if(last_a>=0)printf("%d %d\n",last_a,last_b);
            if(level!=0)return 4;
        }
        puts("complete");
    }
    free(events);return 0;
}
