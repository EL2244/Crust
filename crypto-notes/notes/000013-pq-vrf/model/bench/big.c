// The classical yardsticks, in OpenSSL.
#include "bench.h"
#include <openssl/evp.h>
int main(void){
  {EVP_PKEY*sk=EVP_PKEY_Q_keygen(0,0,"ED25519"),*x=EVP_PKEY_Q_keygen(0,0,"X25519"),*y=EVP_PKEY_Q_keygen(0,0,"X25519");u8 m[32]={0},sg[64];size_t l=64;EVP_MD_CTX*c=EVP_MD_CTX_new(),*d=EVP_MD_CTX_new();
   EVP_DigestSignInit(c,0,0,0,sk);BENCH("ed25519_sign",1,CHECK(EVP_DigestSign(c,sg,&l,m,32)==1));EVP_DigestVerifyInit(d,0,0,0,sk);BENCH("ed25519_verify",1,CHECK(EVP_DigestVerify(d,sg,64,m,32)==1));
   EVP_PKEY_CTX*h=EVP_PKEY_CTX_new(x,0);EVP_PKEY_derive_init(h);EVP_PKEY_derive_set_peer(h,y);l=32;BENCH("x25519",1,CHECK(EVP_PKEY_derive(h,m,&l)==1));}
}
