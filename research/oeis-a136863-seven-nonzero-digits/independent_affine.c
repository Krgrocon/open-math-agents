/* Exhaust bounded exponent configurations by repairing the first forbidden digit
   in each equal-slope polynomial. All arithmetic controlling a branch is integer. */
#ifdef LEAN_CLANG_NO_CRT_HEADERS
extern int printf(const char *, ...);
extern void exit(int);
extern void *memset(void *, int, __SIZE_TYPE__);
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif

enum { N=7, TERMS=28, LIMIT=960, MAXDIG=2*LIMIT+8, OPTIONS=TERMS*4 };
typedef long long Z;
typedef unsigned long long Count;
typedef struct { Z x[N], c; } Form;
typedef struct { int free; Z den; Form position[N]; } Plane;
typedef struct { Z low[N], high[N]; } Box;
typedef struct { Form slope; int count; Z offsets[TERMS]; int weights[TERMS]; } Group;
static int digits[N], length=N, gap=37, cap=LIMIT;
static int allowed[10];
static Count nodes, concrete, solutions, unexpected;

static Z safe(__int128 v) {
    if (v < -9000000000000000000LL || v > 9000000000000000000LL) exit(4);
    return (Z)v;
}
static Z absz(Z a) {return a<0 ? -a : a;}
static Z gcdz(Z a,Z b) {a=absz(a);b=absz(b);while(b){Z r=a%b;a=b;b=r;}return a;}
static int equal(const Form *a,const Form *b,int m) {
    for(int j=0;j<m;j++) if(a->x[j]!=b->x[j]) return 0;
    return 1;
}
static Form difference(const Form *a,const Form *b,int m) {
    Form out={0};out.c=safe((__int128)a->c-b->c);
    for(int j=0;j<m;j++)out.x[j]=safe((__int128)a->x[j]-b->x[j]);
    return out;
}
static Z extreme(const Form *a,const Box *b,int m,int maximum) {
    __int128 v=a->c;
    for(int j=0;j<m;j++)v+=(__int128)a->x[j]*((a->x[j]>=0)==maximum?b->high[j]:b->low[j]);
    return safe(v);
}
static int constraints(const Plane *p,Box *b) {
    Form row[N];
    for(int i=1;i<length;i++){
        row[i-1]=difference(&p->position[i],&p->position[i-1],p->free);
        row[i-1].c-=p->den*(i==length-1?gap:1);
    }
    Form top={0};top.c=cap*p->den;
    row[length-1]=difference(&top,&p->position[length-1],p->free);
    for(int it=0;it<12;it++){
        int changed=0;
        for(int i=0;i<length;i++){
            Z high=extreme(&row[i],b,p->free,1);
            if(high<0)return 0;
            for(int j=0;j<p->free;j++){
                Z a=row[i].x[j];
                if(a>0){Z lo=b->high[j]-high/a;if(lo>b->low[j]){b->low[j]=lo;changed=1;}}
                if(a<0){Z hi=b->low[j]+high/(-a);if(hi<b->high[j]){b->high[j]=hi;changed=1;}}
            }
        }
        if(!changed)break;
    }
    for(int i=0;i<length;i++){
        Z d=p->den;for(int j=0;j<p->free;j++)d=gcdz(d,p->position[i].x[j]);
        if(p->position[i].c%d)return 0;
    }
    return 1;
}

static void enumerate(const Plane *p,const Box *b,Z values[],int level) {
    if(level<p->free){
        for(Z v=b->low[level];v<=b->high[level];v++){values[level]=v;enumerate(p,b,values,level+1);}
        return;
    }
    int e[N]={0};
    for(int i=0;i<length;i++){
        __int128 n=p->position[i].c;for(int j=0;j<p->free;j++)n+=(__int128)values[j]*p->position[i].x[j];
        if(n%p->den || n<0 || n>(__int128)cap*p->den)return;
        e[i]=(int)(n/p->den);
        if(i && e[i]-e[i-1]<(i==length-1?gap:1))return;
    }
    if(e[0])exit(5);
    concrete++;
    int square[MAXDIG]={0};
    for(int i=0;i<length;i++)for(int j=0;j<length;j++)square[e[i]+e[j]]+=digits[i]*digits[j];
    for(int k=0;k<2*cap+5;k++){
        square[k+1]+=square[k]/10;square[k]%=10;
        if(!allowed[square[k]])return;
    }
    solutions++;
    if(length==3 && !(e[0]==0&&e[1]==1&&e[2]==3))unexpected++;
    printf("witness");for(int i=0;i<length;i++)printf(" %d",e[i]);printf("\n");
}

static int split(const Plane *p,const Form *eq,Plane *next,const Box *b,Box *box) {
    int k=-1,m=p->free;
    for(int i=m-1;i>=0;i--) if(eq->x[i] && (k<0||absz(eq->x[i])<absz(eq->x[k])))k=i;
    if(k<0)exit(6);
    Z a=eq->x[k],sgn=a<0?-1:1,common=safe((__int128)p->den*absz(a));
    next->den=common;next->free=m-1;
    for(int i=0;i<length;i++){
        const Form *old=&p->position[i];Form *f=&next->position[i];
        f->c=safe(((__int128)a*old->c-(__int128)old->x[k]*eq->c)*sgn);common=gcdz(common,f->c);
        for(int j=0,t=0;j<m;j++)if(j!=k){
            f->x[t]=safe(((__int128)a*old->x[j]-(__int128)old->x[k]*eq->x[j])*sgn);
            common=gcdz(common,f->x[t]);box->low[t]=b->low[j];box->high[t]=b->high[j];t++;
        }
    }
    next->den/=common;
    for(int i=0;i<length;i++){
        next->position[i].c/=common;for(int j=0;j<m-1;j++)next->position[i].x[j]/=common;
    }
    return 1;
}

static void search(const Plane *p,Box box) {
    nodes++;
    if(!constraints(p,&box))return;
    int small=1;
    for(int j=0;j<p->free && small<=64;j++)small*=(int)(box.high[j]-box.low[j]+1);
    if(small<=64){Z values[N]={0};enumerate(p,&box,values,0);return;}
    Group groups[TERMS];int count=0;
    for(int i=0;i<length;i++)for(int j=0;j<=i;j++){
        Form t={0};for(int k=0;k<p->free;k++)t.x[k]=safe((__int128)p->position[i].x[k]+p->position[j].x[k]);
        int h=0;while(h<count&&!equal(&t,&groups[h].slope,p->free))h++;
        if(h==count){groups[h].slope=t;groups[h].count=0;count++;}
        Group *g=&groups[h];int slot=g->count++;
        g->offsets[slot]=safe((__int128)p->position[i].c+p->position[j].c);
        g->weights[slot]=digits[i]*digits[j]*(i==j?1:2);
    }
    Form best[OPTIONS];int best_n=-1;
    for(int gidx=count-1;gidx>=0;gidx--){
        Group *g=&groups[gidx];Z base=g->offsets[0];int last=0;
        for(int i=1;i<g->count;i++)if(g->offsets[i]<base)base=g->offsets[i];
        int col[MAXDIG]={0};
        for(int i=0;i<g->count;i++){
            Z delta=safe((__int128)g->offsets[i]-base);
            if(delta%p->den||delta/p->den>2*cap)return;
            int j=(int)(delta/p->den);col[j]+=g->weights[i];if(j>last)last=j;
        }
        int bad=-1;
        for(int j=0;j<=last+4;j++){
            col[j+1]+=col[j]/10;col[j]%=10;
            if(!allowed[col[j]]){bad=j;break;}
        }
        if(bad<0)continue;
        Form candidates[OPTIONS];int n=0;
        for(int h=0;h<count;h++)if(h!=gidx){
            Form eq=difference(&groups[h].slope,&g->slope,p->free);
            Z divisor=0;
            for(int j=0;j<p->free;j++)divisor=gcdz(divisor,eq.x[j]);
            for(int j=p->free-1;j>=0;j--)if(eq.x[j]){if(eq.x[j]<0)divisor=-divisor;break;}
            Z low=extreme(&eq,&box,p->free,0),high=extreme(&eq,&box,p->free,1);
            for(int j=0;j<p->free;j++)eq.x[j]/=divisor;
            for(int u=0;u<groups[h].count;u++)for(int offset=bad-3;offset<=bad;offset++){
                Z rhs=safe((__int128)base+(__int128)offset*p->den-groups[h].offsets[u]);
                if(rhs<low||rhs>high||rhs%divisor)continue;
                eq.c=-rhs/divisor;
                int duplicate=0;for(int z=0;z<n;z++)if(candidates[z].c==eq.c&&equal(&eq,&candidates[z],p->free)){duplicate=1;break;}
                if(!duplicate){if(n>=OPTIONS)exit(7);candidates[n++]=eq;}
            }
        }
        if(!n)return;
        if(best_n<0||n<best_n){best_n=n;for(int j=0;j<n;j++)best[j]=candidates[j];}
    }
    if(best_n<0){Z v[N]={0};enumerate(p,&box,v,0);return;}
    for(int i=best_n-1;i>=0;i--){Plane next={0};Box b={0};split(p,&best[i],&next,&box,&b);search(&next,b);}
}

int main(int argc,char **argv) {
    if(argc!=2)return 1;
    if(argv[1][0]=='t'&&argv[1][1]=='e'&&argv[1][2]=='s'&&argv[1][3]=='t'&&!argv[1][4]){
        length=3;gap=1;cap=32;digits[0]=1;digits[1]=7;digits[2]=1;
    }else{
        if(!argv[1][0]||!argv[1][1]||!argv[1][2]||argv[1][3])return 1;
        digits[0]=1;digits[1]=7;digits[5]=7;digits[6]=1;
        for(int i=0;i<3;i++){int d=argv[1][i]-'0';if(d!=1&&d!=4&&d!=7)return 1;digits[i+2]=d;}
    }
    allowed[0]=allowed[1]=allowed[4]=allowed[7]=1;
    Plane p={0};p.den=1;p.free=length-1;Box b={0};
    for(int j=0;j<p.free;j++){p.position[j+1].x[j]=1;b.low[j]=1;b.high[j]=cap;}
    search(&p,b);
    printf("{\"pattern\":\"%s\",\"cap\":%d,\"nodes\":%llu,\"concrete\":%llu,\"solutions\":%llu}\n",argv[1],cap,nodes,concrete,solutions);
    if(length==3)return !solutions||unexpected;
    return solutions?2:0;
}
