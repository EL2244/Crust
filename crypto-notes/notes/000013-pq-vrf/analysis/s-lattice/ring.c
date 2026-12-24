/* Exact integer arithmetic in Z_q[X]/(X^256+1), for indep.py. */
#include <stdint.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static inline u64 mul(u64 a,u64 w,u64 ws,u64 q){u64 r=a*w-(u64)((u128)a*ws>>64)*q;return r>=q?r-q:r;}
void ntt(u64*a,long n,u64 q,const u64*w,const u64*ws){for(;n--;a+=256)for(int h=128,k=1;h;h/=2)for(int s=0;s<256;s+=2*h,k++)for(int i=s;i<s+h;i++){
 u64 t=mul(a[i+h],w[k],ws[k],q),x=a[i]+t,y=a[i]+q-t;a[i]=x>=q?x-q:x;a[i+h]=y>=q?y-q:y;}}
void intt(u64*a,long n,u64 q,const u64*w,const u64*ws){for(;n--;a+=256){for(int h=1;h<256;h*=2)for(int s=0,k=128/h;s<256;s+=2*h,k++)for(int i=s;i<s+h;i++){
 u64 x=a[i]+a[i+h],y=a[i]+q-a[i+h];a[i]=x>=q?x-q:x;a[i+h]=mul(y,w[k],ws[k],q);}for(int i=0;i<256;i++)a[i]=mul(a[i],w[0],ws[0],q);}}
void mat(u64*o,const u64*A,const u64*z,long n,long rows,long cols,u64 q){double iq=1./q;for(long r=0;r<rows;r++)for(long v=0;v<n;v++)for(int i=0;i<256;i++){
 u128 s=0;for(long c=0;c<cols;c++)s+=(u128)A[(r*256+i)*cols+c]*z[(v*256+i)*cols+c];
 int64_t t=(u64)s-(u64)((double)(int64_t)(s>>50)*0x1p50*iq)*q;t-=(int64_t)(t*iq)*(int64_t)q;t+=t<0?q:0;t+=t<0?q:0;o[(v*rows+r)*256+i]=t>=(int64_t)q?t-q:t;}}
