// Degrees of real, full-width Ascon in the key, from sums over nested subspaces.
// usage: degrees MODE DIMENSION ROUNDS TRIALS. For each round it prints the largest dimension with a nonzero sum in each lane.
#include "ascon.h"
int main(int c,char**v){selftest();char*m=v[1];int D=atoi(v[2]),R=atoi(v[3]),T=atoi(v[4]),back=!strcmp(m,"back"),deg[12][5]={0};
  FOR(t,T){u64 h[5],d[40][5]={0};FOR(i,5)h[i]=rnd();
    FOR(i,D){u64 a=rnd();
      if(back)d[i][4]=a; else if(!strcmp(m,"k2"))d[i][2]=a; else if(!strcmp(m,"ring"))d[i][0]=d[i][4]=a; else d[i][1]=d[i][2]=a;}
    if(!strncmp(m,"diagonal",8)){h[4]=m[8]=='4'?h[0]:~h[0];h[2]=h[1]^RC(0)^(m[8]=='1'?0:~0ul);}      // k1 = k2 then reaches only lane 0, 1 or 4
    V s[5],sum[12][5]={0};FOR(i,5)FOR(l,8){s[i][l]=h[i];FOR(b,3)if(l>>b&1)s[i][l]^=d[b][i];}
    for(u64 n=1;;n++){V x[5];UFOR(i,5)x[i]=s[i];
      if(back)FOR(r,R){BACK(V,x,11-r)UFOR(i,5)sum[r][i]^=x[i];}
      else FOR(r,R){x[2]^=RC(r);SBOX(V,x)UFOR(i,5)sum[r][i]^=x[i];LAM(x,1)}
      int z=__builtin_ctzl(n);
      if(!(n&n-1))FOR(r,R)FOR(i,5){u64 a=0;FOR(l,8){a^=sum[r][i][l];int e=z+__builtin_ctz(l+1);if((l==7||n==1&&(l==1||l==3))&&a&&e>deg[r][i])deg[r][i]=e;}}
      if(z+3==D)break;UFOR(i,5)s[i]^=d[z+3][i];}}
  printf("%s, dimension %d, %d trials\n",m,D,T);
  FOR(r,R){printf("  round %ld: degrees",r+1);FOR(i,5)printf(" %d",deg[r][i]);puts("");}}
