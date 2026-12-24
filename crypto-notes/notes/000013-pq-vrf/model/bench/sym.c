// Clock, AES, hashes, GGM trees, GF(2^128), memory. Outputs are checked against OpenSSL or bitwise code.
#define OPENSSL_SUPPRESS_DEPRECATED
#include "prims.h"
#include <openssl/evp.h>
#include <openssl/aes.h>
#include <openssl/sha.h>
static B128 rk[15],rk2[15],buf[1024] AL,tree[8192] AL,com[16384] AL;
NOINL void ctr128(void){aesctr(rk,10,buf,256,0);} NOINL void ctr256(void){aesctr(rk2,14,buf,256,0);}
NOINL void rekey1(const B128*k,B128*o,int n){for(int i=0;i<n;i+=4)aes_rekey4(k+i,o+i,1);}
NOINL void rekey2(const B128*k,B128*o,int n){for(int i=0;i<n;i+=4)aes_rekey4(k+i,o+2*i,2);}
// Trees are in heap order with 4096 leaves, grown from 8 nodes (a forest, as when several trees are built at once).
NOINL void ggm_rekey(void){for(int n=8;n<4096;n*=2)rekey2(tree+n,tree+2*n,n);}
NOINL void ggm_half(void){for(int i=8;i<4096;i+=8){B128 x[8],s[8];UFOR(j,8)x[j]=s[j]=_mm_shuffle_epi32(tree[i+j],78)^(tree[i+j]&_mm_set_epi64x(-1,0));
  aes8(rk,10,x);UFOR(j,8){B128 l=x[j]^s[j];tree[2*(i+j)]=l;tree[2*(i+j)+1]=l^tree[i+j];}}}
static u64x8 kt[1024][2],kc[512][4],kacc[25];
INL void shk(u64x8*o,const u64x8*seed,int i){u64x8 s[25];UFOR(j,25)s[j]=j<2?seed[j]:(u64x8){0};s[2]+=i;s[6]^=0x1f;s[20]^=1ul<<63;keccak8(s);UFOR(j,4)o[j]=s[j];}
NOINL void ggm_shake(void){for(int i=1;i<512;i++)shk(kt[2*i],kt[i],i);}
NOINL void com_shake(void){FOR(i,512)shk(kc[i],kt[512+i],i);}
NOINL void absorb8(const u64x8*p,int n){for(int i=0;i<n;i+=21){FOR(j,21)if(i+j<n)kacc[j]^=p[i+j];keccak8(kacc);}}
// Expand each leaf to nb blocks under its own AES key and fold the tapes into the 12 + 1 VOLE vectors (2 XORs a block).
static B128 vv[13][128] AL,stk[13][128] AL;
INL void tapes(int nb){for(int i=0;i<4096;i+=4){B128 k[4][11],t[128] AL;UFOR(j,4)k[j][0]=tree[4096+i+j];UFOR(r,10){UFOR(j,4)k[j][r+1]=kmix(k[j][r])^ksub(k[j][r],RCON[r]);}
  FOR(j,4){aesctr(k[j],10,t,nb,2);int l=0;for(;(i+j)>>l&1;l++)FOR(b,nb/2){((u64x4*)vv[l])[b]^=((u64x4*)t)[b];((u64x4*)t)[b]^=((u64x4*)stk[l])[b];}FOR(b,nb/2)((u64x4*)stk[l])[b]=((u64x4*)t)[b];}}}
NOINL void tapes16(void){tapes(16);} NOINL void tapes128(void){tapes(128);}
#define CL _mm_clmulepi64_si128
INL B128 red128(B128 lo,B128 mid,B128 hi){B128 p=_mm_set_epi64x(0,0x87);mid^=CL(hi,p,1)^_mm_slli_si128(hi,8);return lo^CL(mid,p,1)^_mm_slli_si128(mid,8);}
INL B128 gf128(B128 a,B128 b){return red128(CL(a,b,0),CL(a,b,1)^CL(a,b,16),CL(a,b,17));}
static void gfslow(u64*r,const void*a_,const void*b_,int w,u64 p){const u64*a=a_,*b=b_;FOR(j,w)r[j]=0;for(int i=64*w-1;i>=0;i--){u64 c=r[w-1]>>63;for(int j=w-1;j;j--)r[j]=r[j]<<1|r[j-1]>>63;r[0]=r[0]<<1^c*p;if(b[i/64]>>i%64&1)FOR(j,w)r[j]^=a[j];}}
static u32x16 mt[2048][8];
int main(void){
  fill(buf,sizeof buf);fill(tree,sizeof tree);fill(kt,sizeof kt);fill(mt,sizeof mt);KEEP(com);KEEP(kc);KEEP(kacc);KEEP(vv);KEEP(stk);KEEP(rk);KEEP(rk2);
  u64 c=3;BENCH("cycle_scalar",600,__asm__ volatile(".rept 200\nimul %0,%0\n.endr":"+r"(c)));
  BENCH("alu_add_throughput",400,__asm__ volatile(".rept 100\nadd %%r8,%%r8\nadd %%r9,%%r9\nadd %%r10,%%r10\nadd %%r11,%%r11\n.endr":::"r8","r9","r10","r11"));
  BENCH("aesenc_latency",100,__asm__ volatile("vpcmpeqd %%xmm1,%%xmm1,%%xmm1\n.rept 100\nvaesenc %%xmm1,%%xmm0,%%xmm0\n.endr":::"xmm0","xmm1"));
  BENCH("aesenc_throughput",100,__asm__ volatile(".rept 100\nvaesenc %%xmm1,%%xmm2,%%xmm0\n.endr":::"xmm0"));
  B128 key[2]={buf[0],buf[1]},x=buf[2],y,z;AES_KEY K;aes128_ks(rk,key[0]);aes256_ks(rk2,key[0],key[1]);
  AES_set_encrypt_key((u8*)key,256,&K);AES_encrypt((u8*)&x,(u8*)&y,&K);z=aes1(rk2,14,x);CHECK(!memcmp(&y,&z,16));
  AES_set_encrypt_key((u8*)key,128,&K);x=_mm_set_epi64x(0,1);AES_encrypt((u8*)&x,(u8*)&y,&K);rekey2(buf,com,4);CHECK(!memcmp(&y,com+1,16));ctr128();CHECK(!memcmp(&y,buf+1,16));
  BENCH("aes128_block",256,ctr128());BENCH("aes256_block",256,ctr256());
  BENCH("aes128_block_latency",64,B128 t=buf[0];FOR(i,64)t=aes1(rk,10,t);buf[0]=t);BENCH("aes256_block_latency",64,B128 t=buf[0];FOR(i,64)t=aes1(rk2,14,t);buf[0]=t);
  BENCH("aes128_keyschedule",1,aes128_ks(rk,rk[10]));BENCH("aes256_keyschedule",1,aes256_ks(rk2,rk2[13],rk2[14]));
  BENCH("aes128_rekey_1block",256,rekey1(buf,com,256));BENCH("aes128_rekey_2blocks",256,rekey2(buf,com,256));
  BENCH("aes256_rekey_4blocks",64,FOR(i,64){B128 k[15];aes256_ks(k,buf[2*i],buf[2*i+1]);UFOR(b,4)com[4*i+b]=aes1(k,14,_mm_set_epi64x(0,b));});
  BENCH("ggm_leaf_halftree",4088,ggm_half());BENCH("ggm_leaf_aes",4088,ggm_rekey());
  {u64 r[4];B128 p=gf128(buf[3],buf[4]);gfslow(r,buf+3,buf+4,2,0x87);CHECK(!memcmp(r,&p,16));
   BENCH("gf128_mul",256,FOR(i,256)com[i]=gf128(buf[i],buf[256+i]));BENCH("gf128_mul_latency",256,B128 t=buf[0];FOR(i,256)t=gf128(t,buf[i]);com[0]=t);
   BENCH("gf128_mac",256,B128 l={0},m={0},h={0};FOR(i,256){B128 a=buf[i],b=buf[256+i];l^=CL(a,b,0);m^=CL(a,b,1)^CL(a,b,16);h^=CL(a,b,17);}com[0]=red128(l,m,h));}
  u32 m1[16],cv1[8];u32x16 m[16],cv[8],o[8];u64 k1[25],h1[4];u64x8 k8[25],h8[4];u64x4 k4[25];u8 d[32];fill(m,sizeof m);fill(k8,sizeof k8);fill(k4,sizeof k4);
  FOR(i,16)m1[i]=m[i][5];FOR(i,8){cv1[i]=IV[i];cv[i]=(u32x16){0}+IV[i];}FOR(i,25)k1[i]=k8[i][3];KEEP(m1);KEEP(cv1);KEEP(cv);KEEP(k1);
  SHA256_CTX sc;SHA256_Init(&sc);u32 be[16];FOR(i,16)be[i]=__builtin_bswap32(m1[i]);SHA256_Transform(&sc,(u8*)be);sha16x(o,cv,m);FOR(i,8)CHECK(o[i][5]==sc.h[i]);
  EVP_MD_CTX*e=EVP_MD_CTX_new();EVP_MD*md[2]={EVP_MD_fetch(0,"SHAKE128",0),EVP_MD_fetch(0,"SHAKE256",0)};
  FOR(j,2){EVP_DigestInit_ex(e,md[j],0);EVP_DigestUpdate(e,k1,64);EVP_DigestFinalXOF(e,d,32);keccak1_hash64(h1,k1,21-4*j);keccak8_hash64(h8,k8,21-4*j);CHECK(!memcmp(d,h1,32));FOR(i,4)CHECK(h8[i][3]==h1[i]);}
  BENCH("sha256_x1",1,SHA256_Transform(&sc,(u8*)be));BENCH("sha256_long_byte",16384,SHA256_Update(&sc,buf,16384));BENCH("sha256_openssl_oneshot",1,SHA256(d,32,d));
  BENCH("shake128_x1",1,keccak1_hash64(k1,k1,21));BENCH("shake256_x1",1,keccak1_hash64(k1,k1,17));
  BENCH("shake256_openssl_evp",1,EVP_DigestInit_ex(e,md[1],0);EVP_DigestUpdate(e,k1,64);EVP_DigestFinalXOF(e,d,32));
  FOR(j,2){EVP_DigestInit_ex(e,md[j],0);BENCH(ID("shake%d_long_byte",128<<j),16384,EVP_DigestUpdate(e,buf,16384));}
  BENCH("shake_x4_avx512vl",4,keccak4_hash64(k4,k4,17));
  BENCH("sha256_x16",16,sha16x(m,cv,m));BENCH("shake128_x8",8,keccak8_hash64(k8,k8,21));BENCH("shake256_x8",8,keccak8_hash64(k8,k8,17));
  {Z ix=_mm512_mullo_epi32(_mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15),_mm512_set1_epi32(64));
   BENCH("lane_transpose",16,UFOR(i,16)m[i]=(u32x16)_mm512_i32gather_epi32(ix,(u32*)buf+i,1);UFOR(i,8)_mm512_i32scatter_epi32((u32*)com+i,_mm512_srli_epi32(ix,1),(Z)o[i],1);KEEP(o));}
  BENCH("ggm_leaf_shake_x8",4088,ggm_shake());
  BENCH("ggm_committed_leaf_aes",4096,ggm_rekey();rekey2(tree+4096,com,4096);absorb8((u64x8*)com,2048));
  BENCH("ggm_committed_leaf_shake_x8",4096,ggm_shake();com_shake();absorb8(kc[0],2048));
  BENCH("vole_leaf_2048bit",4096,ggm_rekey();rekey2(tree+4096,com,4096);absorb8((u64x8*)com,2048);tapes16());
  BENCH("vole_leaf_16384bit",4096,ggm_rekey();rekey2(tree+4096,com,4096);absorb8((u64x8*)com,2048);tapes128());
  BENCH("cycle_avx512",600,__asm__ volatile(".rept 200\nimul %0,%0\nvpmuludq %%zmm0,%%zmm0,%%zmm1\nvpmuludq %%zmm0,%%zmm0,%%zmm2\nvpmuludq %%zmm0,%%zmm0,%%zmm3\n.endr":"+r"(c)::"xmm1","xmm2","xmm3"));
  {size_t n=1<<28;u64*p=aligned_alloc(4096,n);int L=n/64;memset(p,1,n);FOR(i,L)p[8*i]=8*i;for(int i=L-1;i;i--){int j=rnd()%i;u64 t=p[8*i];p[8*i]=p[8*j];p[8*j]=t;}KEEP(p);
   BENCH("dram_read_byte",n,u64x8 s={0};FOR(i,L)s^=((u64x8*)p)[i];kacc[0]=s);u64 q=0;BENCH("dram_random_access",1000,FOR(i,1000)q=p[q];KEEP(q));}
}
