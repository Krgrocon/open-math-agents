/* Complete interval and CRT intersections for finitely many scaled heptagonal banks. */
#ifdef LEAN_CLANG_NO_CRT_HEADERS
typedef __SIZE_TYPE__ size_t;
extern void *malloc(size_t); extern void *realloc(void *,size_t); extern void free(void *);
extern int printf(const char *,...); extern int scanf(const char *,...); extern int puts(const char *);
extern void qsort(void *,size_t,size_t,int (*)(const void *,const void *)); extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef __uint128_t W;
typedef unsigned long long U;
typedef struct {W lo,hi;} Span;
typedef struct {W lo,hi,sum;} Line;
typedef struct {Span *z,*o;size_t nz,no;W period;} Bank;
typedef struct {Span local[4],*v;size_t n,cap;} Matches;
typedef struct {Line *v;size_t n,cap;} Lines;

static W maxw(W a,W b){return a>b?a:b;}
static W minw(W a,W b){return a<b?a:b;}
static void init(Matches *a){a->v=a->local;a->n=0;a->cap=4;}
static void clean(Matches *a){if(a->v!=a->local) free(a->v);}
static void append(Matches *a,W l,W r){
    if(l>r)return;
    if(a->n==a->cap){
        a->cap*=2;Span *p=malloc(a->cap*sizeof(*p));if(!p)exit(10);
        for(size_t i=0;i<a->n;i++)p[i]=a->v[i];
        clean(a);a->v=p;
    }
    a->v[a->n++]=(Span){l,r};
}
static void push(Lines *s,W l,W r,W sum,U odd){
    if(l>r)return;
    U residue=(U)(((sum%odd)*((odd+1)/2))%odd);
    if(l+(residue+odd-(U)(l%odd))%odd>r)return;
    if(s->n==s->cap){s->cap=s->cap?2*s->cap:128;if(s->cap>1048576)exit(12);
        s->v=realloc(s->v,s->cap*sizeof(*s->v));if(!s->v)exit(10);}
    s->v[s->n++]=(Line){l,r,sum};
}
static int cmp(const void *x,const void *y){
    const Span *a=x,*b=y;return a->lo<b->lo?-1:(a->lo>b->lo?1:(a->hi>b->hi)-(a->hi<b->hi));
}
static size_t first(const Span *v,size_t n,W floor){
    size_t a=0,b=n;while(a<b){size_t m=a+(b-a)/2;if(v[m].hi<floor)a=m+1;else b=m;}return a;
}
static Span *read_arcs(size_t n,W d){
    Span *list=malloc((n+1)*sizeof(*list));if(!list)exit(10);
    for(size_t i=0;i<n;i++){U a,b;if(scanf("%llu %llu",&a,&b)!=2)exit(3);list[i]=(Span){a*d,b*d};}
    return list;
}
static void slice(const Span *v,size_t n,W period,W l,W r,W offset,int reflected,Matches *out){
    for(W base=l/period*period;base<=r;base+=period){
        W a=l>base?l-base:0,b=minw(r-base,period-1);
        for(size_t k=first(v,n,a);k<n&&v[k].lo<=b;k++){
            W left=base+maxw(v[k].lo,a),right=base+minw(v[k].hi,b);
            if(reflected)append(out,offset-right,offset-left);else append(out,left-offset,right-offset);
        }
    }
}
static void intersections(const Matches *a,const Matches *b,Matches *o){
    for(size_t i=0;i<a->n;i++)for(size_t j=0;j<b->n;j++)
        append(o,maxw(a->v[i].lo,b->v[j].lo),minw(a->v[i].hi,b->v[j].hi));
}
static void refine(Line v,W p,U odd,const Bank *b,Lines *next){
    Matches x0[5],x1[5],y0[5],y1[5];
    for(unsigned i=0;i<5;i++){
        W off=i*p,axis=v.sum+off;
        init(&x0[i]);init(&x1[i]);init(&y0[i]);init(&y1[i]);
        slice(b->o,b->no,b->period,v.lo+off,v.hi+off,off,0,&x1[i]);
        if(x1[i].n)slice(b->z,b->nz,b->period,v.lo+off,v.hi+off,off,0,&x0[i]);
        slice(b->o,b->no,b->period,axis-v.hi,axis-v.lo,axis,1,&y1[i]);
        if(y1[i].n)slice(b->z,b->nz,b->period,axis-v.hi,axis-v.lo,axis,1,&y0[i]);
    }
    for(unsigned i=0;i<5;i++)if(x1[i].n)for(unsigned j=0;j<5;j++)if(y1[j].n){
        Matches o;init(&o);
        intersections(&x0[i],&y1[j],&o);intersections(&x1[i],&y0[j],&o);
        if(o.n){
            if(o.n>1)qsort(o.v,o.n,sizeof(*o.v),cmp);
            W l=o.v[0].lo,r=o.v[0].hi;
            for(size_t k=1;k<o.n;k++){
                if(o.v[k].lo<=r+1){r=maxw(r,o.v[k].hi);continue;}
                push(next,l+i*p,r+i*p,v.sum+(i+j)*p,odd);l=o.v[k].lo;r=o.v[k].hi;
            }
            push(next,l+i*p,r+i*p,v.sum+(i+j)*p,odd);
        }
        clean(&o);
    }
    for(unsigned i=0;i<5;i++){clean(&x0[i]);clean(&x1[i]);clean(&y0[i]);clean(&y1[i]);}
}
static void decimal(W x){char s[48];unsigned n=0;do{s[n++]=(char)('0'+x%10);x/=10;}while(x);
    for(unsigned i=0;i<n/2;i++){char c=s[i];s[i]=s[n-i-1];s[n-i-1]=c;}s[n]=0;printf("%s",s);}
int main(void){
    unsigned h,depth;if(scanf("%u %u",&h,&depth)!=2||h>24||depth>11)return 2;
    Lines current={0};W scale=(W)1<<h,T=((W)1<<19)*scale,P=625*T;U odd=625;
    for(unsigned b=0;b<=depth;b++){
        U d;size_t nz,no;if(scanf("%llu %zu %zu",&d,&nz,&no)!=3)return 3;
        Bank bank={0};bank.z=read_arcs(nz,d);bank.o=read_arcs(no,d);bank.nz=nz;bank.no=no;bank.period=(W)d*327680000;
        Lines next={0};
        if(b==0){
            if(d!=scale) return 4;
            W t=0;for(unsigned j=0;j<5;j++)if((3+j*T)%5==0){t=(3+j*T)/5;break;}
            for(size_t i=0;i<nz;i++){
                W l=bank.z[i].lo,r=minw(P-1,bank.z[i].hi);
                for(W c=l<=t?t:t+((l-t+T-1)/T)*T;c<r+P;c+=T){
                    W miny=c>r?c-r:0,maxy=c-l;
                    for(size_t j=first(bank.o,no,miny);j<no&&bank.o[j].lo<=maxy;j++){
                        W bot=maxw(l,c>minw(P-1,bank.o[j].hi)?c-minw(P-1,bank.o[j].hi):0);
                        push(&next,bot,minw(r,c-bank.o[j].lo),c,odd);
                    }
                }
            }
        }else{
            odd*=5;for(size_t i=0;i<current.n;i++)refine(current.v[i],P,odd,&bank,&next);P*=5;
        }
        free(current.v);current=next;free(bank.z);free(bank.o);
        printf("level %zu\n",current.n);
    }
    for(size_t i=0;i<current.n;i++){
        decimal(current.v[i].lo);printf(" ");decimal(current.v[i].hi);printf(" ");decimal(current.v[i].sum);printf("\n");
    }
    free(current.v);puts("complete");return 0;
}
