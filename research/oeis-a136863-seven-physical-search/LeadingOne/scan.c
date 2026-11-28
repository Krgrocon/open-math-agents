/* Independent bottom-up verification, performing all upper choices by
   ordinary decimal schoolbook arithmetic. No top-49 or upper-pair equation. */
#ifdef LEAN_CLANG_NO_CRT_HEADERS
extern int printf(const char *, ...);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
enum {BMAX=960,SIZE=2*BMAX+9};
static int B, loose, e[7], d[7];
static unsigned char squares[8][SIZE];
static unsigned long long visits[8],found;
static const unsigned char allowed[10]={1,1,0,0,1,0,0,1,0,0};

static void plus(unsigned char *out,int index,int value){
    do{value+=out[index];out[index++]=value%10;value/=10;}while(value);
}
static void visit(int used,int low,int top,int hit){
    visits[used]++;
    int first=low;
    while(first<=top && allowed[squares[used][first]])first++;
    if(used==7){
        if(first>top){found++;printf("admissible");for(int i=0;i<used;i++)printf(" %d:%d",e[i],d[i]);printf("\n");}
        return;
    }
    if(first>top||first>B)first=B;
    int a=e[1],left=e[used-1]+1;
    int limit=used==6?B:B-37-(5-used);
    if(first>limit)first=limit;
    if(used==6)left=e[5]+37;
    if(!loose && !hit && used==4 && left<2*a-1)left=2*a-1;
    if(!hit && used==6 && left<2*a)left=2*a;
    if(!hit && first>2*a)first=2*a;
    int bottom=used==5?7:1,highest=used==6?1:7;
    for(int p=left;p<=first;p++)for(int u=bottom;u<=highest;u+=3){
        int nextHit=hit||(p==2*a-1&&u==7)||(p==2*a&&(u==1||u==4));
        if(!loose && used==4&&!nextHit)continue;
        if(used==6&&!nextHit)continue;
        if(used==5&&!nextHit && p+37>2*a)continue;
        if(!allowed[((p<=top?squares[used][p]:0)+2*u)%10])continue;
        unsigned char *out=squares[used+1];
        int newtop=2*p+3;
        for(int t=p;t<=newtop;t++)out[t]=t<=top?squares[used][t]:0;
        for(int i=0;i<used;i++)plus(out,p+e[i],2*u*d[i]);
        plus(out,2*p,u*u);e[used]=p;d[used]=u;
        visit(used+1,p,newtop,nextHit);
    }
}
int main(int argc,char **argv){
    if(argc!=4&&argc!=5)return 1;
    loose=argc==5;
    B=atoi(argv[1]);int amin=atoi(argv[2]),amax=atoi(argv[3]);
    if(B<1||B>BMAX||amin<2||amin>amax||amax>B)return 2;
    e[0]=0;d[0]=1;d[1]=7;
    for(int a=amin;a<=amax;a++){
        if(2*a-1>(loose?B:B-38))continue;
        e[1]=a;
        for(int t=0;t<SIZE;t++)squares[2][t]=0;
        squares[2][0]=1;plus(squares[2],a,14);plus(squares[2],2*a,49);
        visit(2,0,2*a+3,0);
    }
    printf("{\"bound\":%d,\"a\":[%d,%d],\"early_bottom_hit\":%d,\"prefixes\":[%llu,%llu,%llu,%llu,%llu,%llu],\"solutions\":%llu}\n",
        B,amin,amax,!loose,visits[2],visits[3],visits[4],visits[5],visits[6],visits[7],found);
    return found?3:0;
}
