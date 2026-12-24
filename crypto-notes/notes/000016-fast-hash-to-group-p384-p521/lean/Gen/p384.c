/* Written by flatten.py. */
FASTP_STATIC void fastp384_fe_mul_portable(uint64_t r[restrict 6], const uint64_t a[6], const uint64_t b[6]) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp384_fe_sqr_portable(uint64_t r[restrict 6], const uint64_t a[6]) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void p384_run_sqr(uint64_t r[restrict 6], const uint64_t a[6], uint64_t n) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp384_fe_add_portable(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp384_fe_sub_portable(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp384_fe_tighten_portable(uint64_t r[6], const uint64_t a[6]) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC uint64_t fastp384_fe_is_zero_portable(const uint64_t a[6]) { return (uint64_t)0; }
FASTP_STATIC uint64_t p384_is_square(const uint64_t x[6]) { return (uint64_t)0; }
FASTP_STATIC void p384_is_square2(uint64_t out[restrict 2], const uint64_t x[6], const uint64_t y[6]) { for (size_t i = 0; i < 2; i++) { out[i] = (uint64_t)0; } }
FASTP_STATIC uint64_t p384_invert_is_square(uint64_t inv[6], const uint64_t x[6]) { for (size_t i = 0; i < 6; i++) { inv[i] = (uint64_t)0; } return (uint64_t)0; }
FASTP_STATIC void fastp384_fe_from_words_portable(uint64_t r[6], const uint64_t w[6]) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp384_words_from_bytes_portable(uint64_t w[restrict 6], const uint8_t b[48]) { for (size_t i = 0; i < 6; i++) { w[i] = (uint64_t)0; } }
FASTP_STATIC void fastp384_words_to_bytes_portable(uint8_t b[restrict 48], const uint64_t w[6], uint64_t mask) { for (size_t i = 0; i < 48; i++) { b[i] = (uint8_t)0; } }
FASTP_STATIC void p384_pair_load(uint64_t r[restrict 12], const uint64_t a[6], const uint64_t b[6]) { for (size_t i = 0; i < 12; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void p384_pair_store(uint64_t a[restrict 6], uint64_t b[restrict 6], const uint64_t x[12]) { for (size_t i = 0; i < 6; i++) { a[i] = (uint64_t)0; } for (size_t i = 0; i < 6; i++) { b[i] = (uint64_t)0; } }
FASTP_STATIC void p384_pair_mul(uint64_t r[restrict 12], const uint64_t x[12], const uint64_t y[12]) { for (size_t i = 0; i < 12; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void p384_pair_run_sqr(uint64_t r[restrict 12], const uint64_t x[12], uint64_t n) { for (size_t i = 0; i < 12; i++) { r[i] = (uint64_t)0; } }
static const uint64_t ZERO[6] = {0x0,0x0,0x0,0x0,0x0,0x0,};
static const uint64_t ONE[6] = {0x1,0x0,0x0,0x0,0x0,0x0,};
static const uint64_t THREE[6] = {0x3,0x0,0x0,0x0,0x0,0x0,};
static const uint64_t B[6] = {0x2a85c8edd3ec2aef,0xc656398d8a2ed19d,0x314088f5013875a,0x181d9c6efe814112,0x988e056be3f82d19,0xb3312fa7e23ee7e4,};
static const uint64_t ETA[6] = {0x3a6e669528b03980,0xbc1a8af8d6e628f7,0xc8580f0bc2be6538,0xaef1f011e2738edc,0x7bf29387008baacd,0x845ccca4518b017c,};
static const uint64_t X0[6] = {0xf80bb12cd59df8b7,0x851dd749d9a45452,0x9d5dfcc1c6aa9110,0xb495d62e8e06d91a,0xe4db8f271b64125,0x976a3181c859f334,};
static const uint64_t X1[6] = {0x327a17c0fe4e3238,0x41386243b08a7d4a,0x65b60bcd8968f64a,0x6387c640707a67f7,0x8a404c797241ebf3,0x1bc6fe2619e4f4b0,};
static const uint64_t SSWU_C1[6] = {0xc,0x0,0x0,0x0,0x0,0x0,};
static const uint64_t SSWU_C2[6] = {0x14e2ec69f5a626b3,0x3c0de1f8a80f7e19,0x1f872fcb9ccb80c5,0x7f98e383d68b5387,0x71f0500e83da2fdd,0x2accb4a656b0249c,};
static const uint64_t FR_B[6] = {0x18e07b6a11a90393,0x50872f758b83e6cd,0x2aec560bf156f5f1,0xc20277b3ea8ac56c,0xcb68073a854ae6c,0xf9996ea352da9353,};
static const uint64_t FR_BINV[6] = {0x49bab302c076fdaf,0x6505c9e57c75c945,0xb907935559fb2ef4,0xc89429ca74e53f88,0xffd5078096ee9f79,0x6f7f55cc600614b0,};
static const uint64_t FR_K[6] = {0xe1846675c7224837,0x95e80435a5f744f6,0xdfe6fc52009540ab,0x80643c1406d0ca10,0xf48dcdee14151ddb,0x9d1e655f868f02ff,};
static const uint64_t SQRT2[6] = {0xa327717821c98efb,0x1354f9802677568a,0x10ecf78879b99d71,0x426da013408406c4,0x4da354c3d9a24626,0x83da5b0a808954ec,};
static const uint64_t FR_KP[6] = {0x7f4b2e64e0124a1f,0x8c78d6c0a682ead1,0x6020b66cae99971,0xac3cfc8313ed6702,0xa16e7f81b6e70119,0x95a69e1b1274addd,};
static const uint64_t FR_KM[6] = {0x429bae233259d084,0x27fdba14890eea97,0xd3fc56dea91fd3fb,0xadfbdb65694e4642,0x3414234a097e529,0x46d996887c1b21b9,};
static const uint64_t FA_H0[6] = {0x3db03a309604a27d,0xf737286a6f1f65c2,0x926ed9160babd036,0x43d5cd8c65cd5865,0x3213839c2b6efae,0x5b518a082af8607c,};
static const uint64_t FA_H1[6] = {0x65313679028c4da0,0x3faa658c645dd87f,0x88985ac6230e2fda,0xf76ac26252d2d9f7,0x9d39ed5f4046788,0xc67f486fdb665292,};
static const uint64_t FA_H2[6] = {0x9acec987fd73b25c,0xc0559a729ba22780,0x7767a539dcf1d024,0x8953d9dad2d2608,0xf62c612a0bfb9877,0x3980b7902499ad6d,};
static const uint64_t FA_ETA3[6] = {0x59b4c5120cab9896,0x77131fa38256e3cb,0x991c04d8de700741,0xb98d67a1e642f1ff,0x5750d7ebafe930fb,0x4fa446a49c64ae2a,};
static const uint64_t FA_X0[6] = {0x88ef9882a9d13b74,0x9571de2633e0b7d5,0x7d228c689efb4561,0x5831bf348f0f0cad,0xfcb975b8aea932d2,0x132ae7dab6dde479,};
static const uint64_t FA_X1[6] = {0x7e2e36d36638042b,0x61010c4d1377cae7,0x6628f928706369b3,0x96cb30b5652654a9,0x8c32eeb4da359576,0x4a2f7a64f59c373f,};
static const uint64_t FA_ETA[6] = {0xfc5c6da6cc700853,0xc202189a26ef95ce,0xcc51f250e0c6d366,0x2d96616aca4ca952,0x1865dd69b46b2aed,0x945ef4c9eb386e7f,};
static const uint64_t FA_W2[6] = {0x5b4a65ad1be0d24d,0xb8f69418cd407a8e,0x536c5d9b14a78395,0x3acbd4cdb4b4b31e,0xa87ba3d07470cc8c,0xb771efe72493eda6,};
static const uint64_t FA_W3[6] = {0x64bbc9a0c88a6faf,0x7a3d6a22d87fc1c2,0xdac87803c46a3d4f,0xecf0dac81d261750,0x42ea727d85ee64e9,0xe5c5aedc85c3f6a4,};
static const uint64_t FA_MP[6] = {0x6c59d210e7edc646,0x89fde7470922878e,0x81eac06723f96a6c,0x680f0751c080be55,0x77e75524a234fac8,0x74048b321d99f459,};
static const uint64_t FA_MM[6] = {0x11158c98d782ea3e,0x42672922775530f8,0x786f5e5ef183514b,0x9304246bcd25294,0xaa75fcd1505f6997,0xc3f00dfeba3d1047,};
static const uint64_t FA_IP[6] = {0x4324bdec9eb709da,0xa8820ae324ae92b5,0x51df0e97552736b2,0xf174b1d125d5f4cf,0xc2e260b2f977ade1,0xe75816f742c7dc19,};
static const uint64_t FA_IM[6] = {0xa12947b50abccae7,0x567c049b97f78102,0x32cf4973ad875da9,0x2b2137cf6d36bfb3,0xa829477b859011c,0x1df28d74f18b8f14,};
static const uint64_t TWO384[6] = {0xffffffff00000001,0xffffffff,0x1,0x0,0x0,0x0,};
FASTP_STATIC uint64_t p384_mask_not(uint64_t a) {
  return hide ( ~ a );
}
FASTP_STATIC uint64_t p384_mask_and(uint64_t a, uint64_t b) {
  return hide ( a & b );
}
FASTP_STATIC uint64_t p384_mask_or(uint64_t a, uint64_t b) {
  return hide ( a | b );
}
FASTP_STATIC uint64_t p384_mask_xor(uint64_t a, uint64_t b) {
  return hide ( a ^ b );
}
FASTP_STATIC uint64_t p384_mask_select(uint64_t u, uint64_t v, uint64_t c) {
  return hide ( choose ( c , v , u ) );
}
FASTP_STATIC void p384_fe_mul(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]) {
  fastp384_fe_mul_portable(r, a, b);
}
FASTP_STATIC void p384_fe_sqr(uint64_t r[6], const uint64_t a[6]) {
  fastp384_fe_sqr_portable(r, a);
}
FASTP_STATIC void p384_fe_sqrn(uint64_t r[6], const uint64_t a[6], uint64_t n) {
  p384_run_sqr(r, a, n);
}
FASTP_STATIC void p384_fe_chain_mul(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]) {
  p384_fe_mul(r, a, b);
}
FASTP_STATIC void p384_fe_add(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]) {
  fastp384_fe_add_portable(r, a, b);
}
FASTP_STATIC void p384_fe_sub(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]) {
  fastp384_fe_sub_portable(r, a, b);
}
FASTP_STATIC void p384_fe_neg(uint64_t r[6], const uint64_t a[6]) {
  fastp384_fe_sub_portable(r, ZERO, a);
}
FASTP_STATIC void p384_fe_cmov(uint64_t r[6], const uint64_t u[6], const uint64_t v[6], uint64_t c) {
  for ( size_t i = 0 ; i < 6 ; i ++ ) { r [ i ] = choose ( c , ld ( v , i ) , ld ( u , i ) ); }
}
FASTP_STATIC void p384_fe_cneg(uint64_t r[6], const uint64_t a[6], uint64_t c) {
  uint64_t n[6];
  p384_fe_neg(n, a);
  p384_fe_cmov(r, a, n, c);
}
FASTP_STATIC void p384_fe_carry(uint64_t r[6], const uint64_t a[6]) {
  for ( size_t i = 0 ; i < 6 ; i ++ ) { r [ i ] = ld ( a , i ); }
}
FASTP_STATIC void p384_fe_mul_small(uint64_t r[6], const uint64_t a[6], uint64_t k) {
  uint64_t fold [ 6 ] = { 0 };
  uint64_t top = 0;
  for ( size_t i = 0 ; i < 6 ; i ++ ) { u128 t = mulw ( ld ( a , i ) , k ) + top; r [ i ] = ( uint64_t ) t; top = ( uint64_t ) ( t >> 64 ); }
  u128 low = ( ( u128 ) top << 96 ) - ( ( u128 ) top << 32 ) + top;
  fold [ 0 ] = ( uint64_t ) low;
  fold [ 1 ] = ( uint64_t ) ( low >> 64 );
  fold [ 2 ] = top;
  fastp384_fe_tighten_portable(r, r);
  fastp384_fe_add_portable(r, r, fold);
}
FASTP_STATIC uint64_t p384_fe_is_zero(const uint64_t a[6]) {
  uint64_t m = fastp384_fe_is_zero_portable(a);
  return hide ( m );
}
FASTP_STATIC uint64_t p384_fe_equal(const uint64_t a[6], const uint64_t b[6]) {
  uint64_t d[6];
  p384_fe_sub(d, a, b);
  uint64_t m = p384_fe_is_zero(d);
  return m;
}
FASTP_STATIC uint64_t p384_fe_is_odd(const uint64_t a[6]) {
  uint64_t w [ 6 ];
  fastp384_fe_tighten_portable(w, a);
  return hide ( 0 - ( ld ( w , 0 ) & 1 ) );
}
FASTP_STATIC uint64_t p384_fe_is_square(const uint64_t a[6]) {
  uint64_t w [ 6 ];
  fastp384_fe_tighten_portable(w, a);
  uint64_t m = p384_is_square(w);
  return hide ( m );
}
FASTP_STATIC void p384_fe_is_square2(uint64_t m[2], const uint64_t a[6], const uint64_t b[6]) {
  uint64_t w [ 6 ];
  uint64_t x [ 6 ];
  fastp384_fe_tighten_portable(w, a);
  fastp384_fe_tighten_portable(x, b);
  p384_is_square2(m, w, x);
}
FASTP_STATIC void p384_fe_inv(uint64_t r[6], const uint64_t a[6]) {
  uint64_t w [ 6 ];
  uint64_t i [ 6 ];
  fastp384_fe_tighten_portable(w, a);
  p384_invert_is_square(i, w);
  fastp384_fe_from_words_portable(r, i);
}
FASTP_STATIC uint64_t p384_fe_inv_is_square(uint64_t r[6], const uint64_t a[6]) {
  uint64_t w [ 6 ];
  uint64_t i [ 6 ];
  fastp384_fe_tighten_portable(w, a);
  uint64_t m = p384_invert_is_square(i, w);
  fastp384_fe_from_words_portable(r, i);
  return hide ( m );
}
FASTP_STATIC void p384_fe_from_bytes(uint64_t r[6], const uint8_t in[48]) {
  uint64_t w [ 6 ];
  fastp384_words_from_bytes_portable(w, in);
  fastp384_fe_tighten_portable(r, w);
}
FASTP_STATIC void p384_fe_from_wide(uint64_t r[6], const uint8_t in[72]) {
  uint64_t lo[6];
  uint64_t hi[6];
  uint64_t w [ 6 ];
  fastp384_words_from_bytes_portable(w, in);
  p384_fe_from_bytes(lo, & in [ 24 ]);
  uint64_t t[6] = {0};
  for ( size_t i = 0 ; i < 3 ; i ++ ) { t [ i ] = ld ( w , i + 3 ); }
  p384_fe_mul(hi, t, TWO384);
  p384_fe_add(r, lo, hi);
  p384_fe_carry(r, r);
}
FASTP_STATIC uint64_t p384_top_bit(const uint8_t in[48]) {
  return hide ( 0 - ( ( uint64_t ) in [ 0 ] >> 7 ) );
}
FASTP_STATIC void p384_fe_to_bytes(uint8_t out[48], const uint64_t a[6]) {
  uint64_t w [ 6 ];
  fastp384_fe_tighten_portable(w, a);
  fastp384_words_to_bytes_portable(out, w, 0xffffffffffffffff);
}
FASTP_STATIC void p384_fe2_load(uint64_t r[12], const uint64_t a[6], const uint64_t b[6]) {
  p384_pair_load(r, a, b);
}
FASTP_STATIC void p384_fe2_store(uint64_t a[6], uint64_t b[6], const uint64_t x[12]) {
  p384_pair_store(a, b, x);
}
FASTP_STATIC void p384_fe2_mul(uint64_t r[12], const uint64_t x[12], const uint64_t y[12]) {
  p384_pair_mul(r, x, y);
}
FASTP_STATIC void p384_fe2_sqrn(uint64_t r[12], const uint64_t x[12], uint64_t n) {
  p384_pair_run_sqr(r, x, n);
}
FASTP_STATIC void p384_chain2_step(uint64_t r[12], const uint64_t a[12], uint64_t n, const uint64_t b[12]) {
  uint64_t t[12];
  p384_fe2_sqrn(t, a, n);
  p384_fe2_mul(r, t, b);
}
FASTP_STATIC void p384_chain2_top(uint64_t r[12], uint64_t x30[12], const uint64_t a[12]) {
  uint64_t x2[12]; uint64_t x3[12]; uint64_t x6[12]; uint64_t x12[12]; uint64_t x15[12]; uint64_t x60[12]; uint64_t x120[12]; uint64_t x240[12]; uint64_t x255[12]; uint64_t t[12];
  p384_chain2_step(x2, a, 1, a);
  p384_chain2_step(x3, x2, 1, a);
  p384_chain2_step(x6, x3, 3, x3);
  p384_chain2_step(x12, x6, 6, x6);
  p384_chain2_step(x15, x12, 3, x3);
  p384_chain2_step(x30, x15, 15, x15);
  p384_chain2_step(x60, x30, 30, x30);
  p384_chain2_step(x120, x60, 60, x60);
  p384_chain2_step(x240, x120, 120, x120);
  p384_chain2_step(x255, x240, 15, x15);
  p384_chain2_step(t, x255, 31, x30);
  p384_chain2_step(r, t, 2, x2);
}
FASTP_STATIC void p384_chain2_p1d4(uint64_t r[12], const uint64_t a[12]) {
  uint64_t t[12]; uint64_t u[12]; uint64_t x30[12];
  p384_chain2_top(t, x30, a);
  p384_chain2_step(u, t, 64, a);
  p384_fe2_sqrn(r, u, 30);
}
FASTP_STATIC void p384_chain2_p1d8(uint64_t r[12], const uint64_t a[12]) {
  uint64_t t[12]; uint64_t u[12]; uint64_t x30[12];
  p384_chain2_top(t, x30, a);
  p384_chain2_step(u, t, 64, a);
  p384_fe2_sqrn(r, u, 29);
}
FASTP_STATIC void p384_chain2_m3d4(uint64_t r[12], const uint64_t a[12]) {
  uint64_t t[12]; uint64_t x30[12];
  p384_chain2_top(t, x30, a);
  p384_chain2_step(r, t, 94, x30);
}
FASTP_STATIC void p384_chain2_m7d8(uint64_t r[12], const uint64_t a[12]) {
  uint64_t x2[12]; uint64_t x4[12]; uint64_t x8[12]; uint64_t x16[12]; uint64_t x24[12]; uint64_t x28[12]; uint64_t x29[12]; uint64_t x57[12]; uint64_t x85[12]; uint64_t x170[12]; uint64_t x255[12]; uint64_t t[12]; uint64_t u[12];
  p384_chain2_step(x2, a, 1, a);
  p384_chain2_step(x4, x2, 2, x2);
  p384_chain2_step(x8, x4, 4, x4);
  p384_chain2_step(x16, x8, 8, x8);
  p384_chain2_step(x24, x16, 8, x8);
  p384_chain2_step(x28, x24, 4, x4);
  p384_chain2_step(x29, x28, 1, a);
  p384_chain2_step(x57, x29, 28, x28);
  p384_chain2_step(x85, x57, 28, x28);
  p384_chain2_step(x170, x85, 85, x85);
  p384_chain2_step(x255, x170, 85, x85);
  p384_chain2_step(t, x255, 29, x28);
  p384_chain2_step(u, t, 4, x4);
  p384_chain2_step(r, u, 93, x29);
}
FASTP_STATIC void p384_chain2_top12(uint64_t r[12], uint64_t y15[12], const uint64_t a[12]) {
  uint64_t y2[12]; uint64_t y3[12]; uint64_t y6[12]; uint64_t y12[12]; uint64_t y16[12]; uint64_t y32[12]; uint64_t y48[12]; uint64_t y96[12]; uint64_t y112[12]; uint64_t y127[12]; uint64_t t[12];
  p384_chain2_step(y2, a, 2, a);
  p384_chain2_step(y3, y2, 2, a);
  p384_chain2_step(y6, y3, 6, y3);
  p384_chain2_step(y12, y6, 12, y6);
  p384_chain2_step(y15, y12, 6, y3);
  p384_chain2_step(y16, y15, 2, a);
  p384_chain2_step(y32, y16, 32, y16);
  p384_chain2_step(y48, y32, 32, y16);
  p384_chain2_step(y96, y48, 96, y48);
  p384_chain2_step(y112, y96, 32, y16);
  p384_chain2_step(y127, y112, 30, y15);
  p384_chain2_step(t, y127, 34, y16);
  p384_chain2_step(r, t, 63, y48);
}
FASTP_STATIC void p384_chain2_p1d12(uint64_t r[12], const uint64_t a[12]) {
  uint64_t t[12]; uint64_t u[12]; uint64_t y15[12];
  p384_chain2_top12(t, y15, a);
  p384_chain2_step(u, t, 1, a);
  p384_fe2_sqrn(r, u, 30);
}
FASTP_STATIC void p384_chain2_m11d12(uint64_t r[12], const uint64_t a[12]) {
  uint64_t t[12]; uint64_t u[12]; uint64_t y15[12];
  p384_chain2_top12(t, y15, a);
  p384_chain2_step(u, t, 30, y15);
  p384_chain2_step(r, u, 1, y15);
}
FASTP_STATIC void p384_chain_step(uint64_t r[6], const uint64_t a[6], uint64_t n, const uint64_t b[6]) {
  uint64_t t[6];
  p384_fe_sqrn(t, a, n);
  p384_fe_chain_mul(r, t, b);
}
FASTP_STATIC void p384_chain_top(uint64_t r[6], uint64_t x30[6], const uint64_t a[6]) {
  uint64_t x2[6]; uint64_t x3[6]; uint64_t x6[6]; uint64_t x12[6]; uint64_t x15[6]; uint64_t x60[6]; uint64_t x120[6]; uint64_t x240[6]; uint64_t x255[6]; uint64_t t[6];
  p384_chain_step(x2, a, 1, a);
  p384_chain_step(x3, x2, 1, a);
  p384_chain_step(x6, x3, 3, x3);
  p384_chain_step(x12, x6, 6, x6);
  p384_chain_step(x15, x12, 3, x3);
  p384_chain_step(x30, x15, 15, x15);
  p384_chain_step(x60, x30, 30, x30);
  p384_chain_step(x120, x60, 60, x60);
  p384_chain_step(x240, x120, 120, x120);
  p384_chain_step(x255, x240, 15, x15);
  p384_chain_step(t, x255, 31, x30);
  p384_chain_step(r, t, 2, x2);
}
FASTP_STATIC void p384_chain_p1d4(uint64_t r[6], const uint64_t a[6]) {
  uint64_t t[6]; uint64_t u[6]; uint64_t x30[6];
  p384_chain_top(t, x30, a);
  p384_chain_step(u, t, 64, a);
  p384_fe_sqrn(r, u, 30);
}
FASTP_STATIC void p384_chain_p1d8(uint64_t r[6], const uint64_t a[6]) {
  uint64_t t[6]; uint64_t u[6]; uint64_t x30[6];
  p384_chain_top(t, x30, a);
  p384_chain_step(u, t, 64, a);
  p384_fe_sqrn(r, u, 29);
}
FASTP_STATIC void p384_chain_m3d4(uint64_t r[6], const uint64_t a[6]) {
  uint64_t t[6]; uint64_t x30[6];
  p384_chain_top(t, x30, a);
  p384_chain_step(r, t, 94, x30);
}
FASTP_STATIC void p384_chain_m7d8(uint64_t r[6], const uint64_t a[6]) {
  uint64_t x2[6]; uint64_t x4[6]; uint64_t x8[6]; uint64_t x16[6]; uint64_t x24[6]; uint64_t x28[6]; uint64_t x29[6]; uint64_t x57[6]; uint64_t x85[6]; uint64_t x170[6]; uint64_t x255[6]; uint64_t t[6]; uint64_t u[6];
  p384_chain_step(x2, a, 1, a);
  p384_chain_step(x4, x2, 2, x2);
  p384_chain_step(x8, x4, 4, x4);
  p384_chain_step(x16, x8, 8, x8);
  p384_chain_step(x24, x16, 8, x8);
  p384_chain_step(x28, x24, 4, x4);
  p384_chain_step(x29, x28, 1, a);
  p384_chain_step(x57, x29, 28, x28);
  p384_chain_step(x85, x57, 28, x28);
  p384_chain_step(x170, x85, 85, x85);
  p384_chain_step(x255, x170, 85, x85);
  p384_chain_step(t, x255, 29, x28);
  p384_chain_step(u, t, 4, x4);
  p384_chain_step(r, u, 93, x29);
}
FASTP_STATIC void p384_chain_top12(uint64_t r[6], uint64_t y15[6], const uint64_t a[6]) {
  uint64_t y2[6]; uint64_t y3[6]; uint64_t y6[6]; uint64_t y12[6]; uint64_t y16[6]; uint64_t y32[6]; uint64_t y48[6]; uint64_t y96[6]; uint64_t y112[6]; uint64_t y127[6]; uint64_t t[6];
  p384_chain_step(y2, a, 2, a);
  p384_chain_step(y3, y2, 2, a);
  p384_chain_step(y6, y3, 6, y3);
  p384_chain_step(y12, y6, 12, y6);
  p384_chain_step(y15, y12, 6, y3);
  p384_chain_step(y16, y15, 2, a);
  p384_chain_step(y32, y16, 32, y16);
  p384_chain_step(y48, y32, 32, y16);
  p384_chain_step(y96, y48, 96, y48);
  p384_chain_step(y112, y96, 32, y16);
  p384_chain_step(y127, y112, 30, y15);
  p384_chain_step(t, y127, 34, y16);
  p384_chain_step(r, t, 63, y48);
}
FASTP_STATIC void p384_chain_p1d12(uint64_t r[6], const uint64_t a[6]) {
  uint64_t t[6]; uint64_t u[6]; uint64_t y15[6];
  p384_chain_top12(t, y15, a);
  p384_chain_step(u, t, 1, a);
  p384_fe_sqrn(r, u, 30);
}
FASTP_STATIC void p384_chain_m11d12(uint64_t r[6], const uint64_t a[6]) {
  uint64_t t[6]; uint64_t u[6]; uint64_t y15[6];
  p384_chain_top12(t, y15, a);
  p384_chain_step(u, t, 30, y15);
  p384_chain_step(r, u, 1, y15);
}
FASTP_STATIC void p384_pow2_p1d4(uint64_t r[6], uint64_t s[6], const uint64_t a[6], const uint64_t b[6]) {
  uint64_t x[12]; uint64_t y[12];
  p384_fe2_load(x, a, b);
  p384_chain2_p1d4(y, x);
  p384_fe2_store(r, s, y);
  p384_fe_carry(r, r);
  p384_fe_carry(s, s);
}
FASTP_STATIC void p384_pow_p1d4(uint64_t r[6], const uint64_t a[6]) {
  uint64_t x[6];
  p384_fe_carry(x, a);
  p384_chain_p1d4(r, x);
  p384_fe_carry(r, r);
}
FASTP_STATIC void p384_pow2_m3d4(uint64_t r[6], uint64_t s[6], const uint64_t a[6], const uint64_t b[6]) {
  uint64_t x[12]; uint64_t y[12];
  p384_fe2_load(x, a, b);
  p384_chain2_m3d4(y, x);
  p384_fe2_store(r, s, y);
  p384_fe_carry(r, r);
  p384_fe_carry(s, s);
}
FASTP_STATIC void p384_pow_m3d4(uint64_t r[6], const uint64_t a[6]) {
  uint64_t x[6];
  p384_fe_carry(x, a);
  p384_chain_m3d4(r, x);
  p384_fe_carry(r, r);
}
FASTP_STATIC void p384_pow2_p1d8(uint64_t r[6], uint64_t s[6], const uint64_t a[6], const uint64_t b[6]) {
  uint64_t x[12]; uint64_t y[12];
  p384_fe2_load(x, a, b);
  p384_chain2_p1d8(y, x);
  p384_fe2_store(r, s, y);
  p384_fe_carry(r, r);
  p384_fe_carry(s, s);
}
FASTP_STATIC void p384_pow_p1d8(uint64_t r[6], const uint64_t a[6]) {
  uint64_t x[6];
  p384_fe_carry(x, a);
  p384_chain_p1d8(r, x);
  p384_fe_carry(r, r);
}
FASTP_STATIC void p384_pow2_m7d8(uint64_t r[6], uint64_t s[6], const uint64_t a[6], const uint64_t b[6]) {
  uint64_t x[12]; uint64_t y[12];
  p384_fe2_load(x, a, b);
  p384_chain2_m7d8(y, x);
  p384_fe2_store(r, s, y);
  p384_fe_carry(r, r);
  p384_fe_carry(s, s);
}
FASTP_STATIC void p384_pow_m7d8(uint64_t r[6], const uint64_t a[6]) {
  uint64_t x[6];
  p384_fe_carry(x, a);
  p384_chain_m7d8(r, x);
  p384_fe_carry(r, r);
}
FASTP_STATIC void p384_pow2_p1d12(uint64_t r[6], uint64_t s[6], const uint64_t a[6], const uint64_t b[6]) {
  uint64_t x[12]; uint64_t y[12];
  p384_fe2_load(x, a, b);
  p384_chain2_p1d12(y, x);
  p384_fe2_store(r, s, y);
  p384_fe_carry(r, r);
  p384_fe_carry(s, s);
}
FASTP_STATIC void p384_pow_p1d12(uint64_t r[6], const uint64_t a[6]) {
  uint64_t x[6];
  p384_fe_carry(x, a);
  p384_chain_p1d12(r, x);
  p384_fe_carry(r, r);
}
FASTP_STATIC void p384_pow2_m11d12(uint64_t r[6], uint64_t s[6], const uint64_t a[6], const uint64_t b[6]) {
  uint64_t x[12]; uint64_t y[12];
  p384_fe2_load(x, a, b);
  p384_chain2_m11d12(y, x);
  p384_fe2_store(r, s, y);
  p384_fe_carry(r, r);
  p384_fe_carry(s, s);
}
FASTP_STATIC void p384_pow_m11d12(uint64_t r[6], const uint64_t a[6]) {
  uint64_t x[6];
  p384_fe_carry(x, a);
  p384_chain_m11d12(r, x);
  p384_fe_carry(r, r);
}
FASTP_STATIC void p384_curve_rhs(uint64_t r[6], const uint64_t x[6]) {
  uint64_t xx[6]; uint64_t t[6];
  p384_fe_sqr(xx, x);
  p384_fe_sub(xx, xx, THREE);
  p384_fe_mul(t, xx, x);
  p384_fe_add(r, t, B);
}
FASTP_STATIC void p384_abscissa(uint64_t x[6], uint64_t gx[6], const uint64_t w[6]) {
  p384_fe_mul(x, ETA, w);
  p384_fe_add(x, x, X0);
  p384_curve_rhs(gx, x);
}
FASTP_STATIC void p384_other_numerator(uint64_t n[6], const uint64_t w[6]) {
  p384_fe_mul(n, X1, w);
  p384_fe_sub(n, n, ETA);
}
FASTP_STATIC uint64_t p384_is_root(const uint64_t y[6], const uint64_t a[6]) {
  uint64_t yy[6];
  p384_fe_sqr(yy, y);
  uint64_t sq = p384_fe_equal(a, yy);
  return sq;
}
FASTP_STATIC void p384_triple(uint64_t r[6], const uint64_t a[6]) {
  uint64_t t[6];
  p384_fe_add(t, a, a);
  p384_fe_add(t, t, a);
  p384_fe_carry(r, t);
}
FASTP_STATIC void p384_nonzero(uint64_t r[6], const uint64_t a[6]) {
  uint64_t z = p384_fe_is_zero(a);
  p384_fe_cmov(r, a, ONE, z);
}
FASTP_STATIC void p384_cross(uint64_t r[6], const uint64_t a1[6], const uint64_t b1[6], const uint64_t a2[6], const uint64_t b2[6], const uint64_t aa[6], const uint64_t bb[6]) {
  uint64_t s[6]; uint64_t t[6];
  p384_fe_add(s, a1, b1);
  p384_fe_add(t, a2, b2);
  p384_fe_mul(r, s, t);
  p384_fe_sub(r, r, aa);
  p384_fe_sub(r, r, bb);
}
FASTP_STATIC void p384_point_add(uint64_t r[18], const uint64_t p[18], const uint64_t q[18]) {
  uint64_t xx[6]; uint64_t yy[6]; uint64_t zz[6]; uint64_t xy[6]; uint64_t xz[6]; uint64_t yz[6]; uint64_t t[6]; uint64_t plus[6]; uint64_t minus[6]; uint64_t zz3[6]; uint64_t w[6]; uint64_t m[6]; uint64_t u[6]; uint64_t v[6];
  p384_fe_mul(xx, & p [ 0 ], & q [ 0 ]);
  p384_fe_mul(yy, & p [ 6 ], & q [ 6 ]);
  p384_fe_mul(zz, & p [ 12 ], & q [ 12 ]);
  p384_cross(xy, & p [ 0 ], & p [ 6 ], & q [ 0 ], & q [ 6 ], xx, yy);
  p384_cross(xz, & p [ 0 ], & p [ 12 ], & q [ 0 ], & q [ 12 ], xx, zz);
  p384_cross(yz, & p [ 6 ], & p [ 12 ], & q [ 6 ], & q [ 12 ], yy, zz);
  p384_fe_mul(u, B, zz);
  p384_fe_sub(u, xz, u);
  p384_triple(t, u);
  p384_fe_add(plus, yy, t);
  p384_fe_sub(minus, yy, t);
  p384_triple(zz3, zz);
  p384_fe_mul(u, B, xz);
  p384_fe_sub(u, u, zz3);
  p384_fe_sub(u, u, xx);
  p384_triple(w, u);
  p384_triple(m, xx);
  p384_fe_sub(m, m, zz3);
  p384_fe_mul(u, xy, plus);
  p384_fe_mul(v, yz, w);
  p384_fe_sub(& r [ 0 ], u, v);
  p384_fe_mul(u, minus, plus);
  p384_fe_mul(v, m, w);
  p384_fe_add(& r [ 6 ], u, v);
  p384_fe_mul(u, yz, minus);
  p384_fe_mul(v, xy, m);
  p384_fe_add(& r [ 12 ], u, v);
}
FASTP_STATIC void p384_scale(uint64_t x[6], uint64_t y[6], const uint64_t p[18], const uint64_t i[6]) {
  uint64_t j[6];
  uint64_t z = p384_fe_is_zero(& p [ 12 ]);
  p384_fe_cmov(j, i, ZERO, z);
  p384_fe_mul(x, & p [ 0 ], j);
  p384_fe_mul(y, & p [ 6 ], j);
}
FASTP_STATIC void p384_point_to_affine(uint64_t x[6], uint64_t y[6], const uint64_t p[18]) {
  uint64_t z[6]; uint64_t i[6];
  p384_nonzero(z, & p [ 12 ]);
  p384_fe_inv(i, z);
  p384_scale(x, y, p, i);
}
FASTP_STATIC void p384_point_to_affine2(uint64_t x1[6], uint64_t y1[6], uint64_t x2[6], uint64_t y2[6], const uint64_t p[18], const uint64_t q[18]) {
  uint64_t z1[6]; uint64_t z2[6]; uint64_t zz[6]; uint64_t i[6]; uint64_t i1[6]; uint64_t i2[6];
  p384_nonzero(z1, & p [ 12 ]);
  p384_nonzero(z2, & q [ 12 ]);
  p384_fe_mul(zz, z1, z2);
  p384_fe_inv(i, zz);
  p384_fe_mul(i1, i, z2);
  p384_fe_mul(i2, i, z1);
  p384_scale(x1, y1, p, i1);
  p384_scale(x2, y2, q, i2);
}
FASTP_STATIC void p384_mix(uint64_t s[6], uint64_t t[6], const uint8_t in[96]) {
  uint64_t h0[6]; uint64_t h1[6];
  p384_fe_from_bytes(h0, in);
  p384_fe_from_bytes(h1, & in [ 48 ]);
  p384_fe_add(s, h0, h1);
  p384_fe_add(t, s, h1);
}
FASTP_STATIC void p384_first_try(uint64_t w[6], uint64_t x[6], uint64_t gx[6], const uint64_t s[6]) {
  uint64_t ss[6];
  p384_fe_sqr(ss, s);
  p384_fe_neg(w, ss);
  p384_abscissa(x, gx, w);
}
FASTP_STATIC void p384_choose_element(uint64_t r[6], uint64_t w[6], uint64_t x[6], uint64_t gx[6], const uint64_t s[6], const uint64_t t[6], const uint64_t ws[6], uint64_t good) {
  uint64_t wt[6];
  p384_fe_sqr(wt, t);
  p384_fe_cmov(r, t, s, good);
  p384_fe_cmov(w, wt, ws, good);
  p384_abscissa(x, gx, w);
}
FASTP_STATIC uint64_t p384_signs(uint64_t y[6], const uint64_t s[6], const uint64_t t[6], uint64_t good, uint64_t sq) {
  uint64_t odd_t = p384_fe_is_odd(t);
  uint64_t odd_s = p384_fe_is_odd(s);
  uint64_t flip = p384_mask_and(sq, odd_t);
  p384_fe_cneg(y, y, flip);
  uint64_t not_sq = p384_mask_not(sq);
  uint64_t second = p384_mask_and(good, odd_s);
  uint64_t other = p384_mask_or(not_sq, second);
  return other;
}
FASTP_STATIC void p384_assemble(uint64_t p[18], const uint64_t r[6], const uint64_t w[6], const uint64_t x[6], const uint64_t y[6], uint64_t other) {
  uint64_t n[6]; uint64_t nr[6]; uint64_t wr[6];
  p384_other_numerator(n, w);
  p384_fe_mul(nr, n, r);
  p384_fe_mul(wr, w, r);
  p384_fe_cmov(& p [ 0 ], x, nr, other);
  p384_fe_carry(& p [ 6 ], y);
  p384_fe_cmov(& p [ 12 ], ONE, wr, other);
}
FASTP_STATIC void p384_select_root(uint64_t p[18], const uint64_t s[6], const uint64_t t[6], const uint64_t ws[6], const uint64_t wt[6], const uint64_t xs[6], const uint64_t xt[6], const uint64_t gs[6], const uint64_t gt[6], const uint64_t ys[6], const uint64_t yt[6]) {
  uint64_t r[6]; uint64_t w[6]; uint64_t x[6]; uint64_t y[6];
  uint64_t good = p384_is_root(ys, gs);
  uint64_t sq_t = p384_is_root(yt, gt);
  uint64_t sq = p384_mask_or(good, sq_t);
  p384_fe_cmov(r, t, s, good);
  p384_fe_cmov(w, wt, ws, good);
  p384_fe_cmov(x, xt, xs, good);
  p384_fe_cmov(y, yt, ys, good);
  uint64_t other = p384_signs(y, s, t, good, sq);
  p384_assemble(p, r, w, x, y, other);
}
FASTP_STATIC void p384_derive_a(uint64_t p[18], const uint8_t in[96]) {
  uint64_t s[6]; uint64_t t[6]; uint64_t ws[6]; uint64_t wt[6]; uint64_t xs[6]; uint64_t xt[6]; uint64_t gs[6]; uint64_t gt[6]; uint64_t ys[6]; uint64_t yt[6];
  p384_mix(s, t, in);
  p384_first_try(ws, xs, gs, s);
  p384_fe_sqr(wt, t);
  p384_abscissa(xt, gt, wt);
  p384_pow2_p1d4(ys, yt, gs, gt);
  p384_select_root(p, s, t, ws, wt, xs, xt, gs, gt, ys, yt);
}
FASTP_STATIC void p384_derive_a_serial(uint64_t p[18], const uint8_t in[96]) {
  uint64_t s[6]; uint64_t t[6]; uint64_t ws[6]; uint64_t wt[6]; uint64_t xs[6]; uint64_t xt[6]; uint64_t gs[6]; uint64_t gt[6]; uint64_t ys[6]; uint64_t yt[6];
  p384_mix(s, t, in);
  p384_first_try(ws, xs, gs, s);
  p384_fe_sqr(wt, t);
  p384_abscissa(xt, gt, wt);
  p384_pow_p1d4(ys, gs);
  p384_pow_p1d4(yt, gt);
  p384_select_root(p, s, t, ws, wt, xs, xt, gs, gt, ys, yt);
}
FASTP_STATIC void p384_derive_b(uint64_t p[18], const uint8_t in[96]) {
  uint64_t s[6]; uint64_t t[6]; uint64_t ws[6]; uint64_t r[6]; uint64_t w[6]; uint64_t x[6]; uint64_t gx[6]; uint64_t y[6];
  p384_mix(s, t, in);
  p384_first_try(ws, x, gx, s);
  uint64_t good = p384_fe_is_square(gx);
  p384_choose_element(r, w, x, gx, s, t, ws, good);
  p384_pow_p1d4(y, gx);
  uint64_t sq = p384_is_root(y, gx);
  uint64_t other = p384_signs(y, s, t, good, sq);
  p384_assemble(p, r, w, x, y, other);
}
FASTP_STATIC void p384_derive_b_x2(uint64_t p[18], uint64_t q[18], const uint8_t in[192]) {
  uint64_t s1[6]; uint64_t t1[6]; uint64_t ws1[6]; uint64_t r1[6]; uint64_t w1[6]; uint64_t x1[6]; uint64_t g1[6]; uint64_t y1[6]; uint64_t s2[6]; uint64_t t2[6]; uint64_t ws2[6]; uint64_t r2[6]; uint64_t w2[6]; uint64_t x2[6]; uint64_t g2[6]; uint64_t y2[6];
  uint64_t good [ 2 ];
  p384_mix(s1, t1, in);
  p384_mix(s2, t2, & in [ 96 ]);
  p384_first_try(ws1, x1, g1, s1);
  p384_first_try(ws2, x2, g2, s2);
  p384_fe_is_square2(good, g1, g2);
  p384_choose_element(r1, w1, x1, g1, s1, t1, ws1, good [ 0 ]);
  p384_choose_element(r2, w2, x2, g2, s2, t2, ws2, good [ 1 ]);
  p384_pow2_p1d4(y1, y2, g1, g2);
  uint64_t sq1 = p384_is_root(y1, g1);
  uint64_t sq2 = p384_is_root(y2, g2);
  uint64_t other1 = p384_signs(y1, s1, t1, good [ 0 ], sq1);
  uint64_t other2 = p384_signs(y2, s2, t2, good [ 1 ], sq2);
  p384_assemble(p, r1, w1, x1, y1, other1);
  p384_assemble(q, r2, w2, x2, y2, other2);
}
FASTP_STATIC void p384_assemble_affine(uint64_t px[6], uint64_t py[6], const uint64_t x[6], const uint64_t y[6], const uint64_t j[6], const uint64_t k[6], uint64_t other) {
  uint64_t u[6]; uint64_t v[6];
  p384_fe_mul(u, ETA, j);
  p384_fe_sub(u, X1, u);
  p384_fe_mul(v, y, k);
  p384_fe_cmov(px, x, u, other);
  p384_fe_cmov(py, y, v, other);
}
FASTP_STATIC void p384_scaled_radicand(uint64_t d[6], uint64_t ad[6], uint64_t c[6], const uint64_t gx[6]) {
  p384_nonzero(d, d);
  p384_fe_mul(ad, gx, d);
  p384_fe_mul(c, ad, d);
}
FASTP_STATIC uint64_t p384_root_and_inverse(uint64_t y[6], uint64_t i[6], const uint64_t d[6], const uint64_t ad[6], const uint64_t power[6]) {
  uint64_t id[6];
  p384_fe_mul(y, ad, power);
  p384_fe_mul(i, y, power);
  p384_fe_mul(id, i, d);
  uint64_t sq = p384_fe_equal(id, ONE);
  uint64_t not_sq = p384_mask_not(sq);
  p384_fe_cneg(i, i, not_sq);
  return sq;
}
FASTP_STATIC void p384_finish_affine(uint64_t px[6], uint64_t py[6], const uint64_t s[6], const uint64_t t[6], const uint64_t r[6], const uint64_t x[6], uint64_t y[6], const uint64_t i[6], uint64_t good, uint64_t sq) {
  uint64_t j[6]; uint64_t ir[6]; uint64_t k[6];
  p384_fe_carry(j, i);
  p384_fe_cneg(j, j, good);
  uint64_t other = p384_signs(y, s, t, good, sq);
  p384_fe_mul(ir, i, r);
  p384_fe_mul(k, j, ir);
  p384_assemble_affine(px, py, x, y, j, k, other);
}
FASTP_STATIC void p384_derive_c(uint64_t px[6], uint64_t py[6], const uint8_t in[96]) {
  uint64_t s[6]; uint64_t t[6]; uint64_t ws[6]; uint64_t r[6]; uint64_t w[6]; uint64_t x[6]; uint64_t gx[6]; uint64_t d[6]; uint64_t ad[6]; uint64_t c[6]; uint64_t power[6]; uint64_t y[6]; uint64_t i[6];
  p384_mix(s, t, in);
  p384_first_try(ws, x, gx, s);
  uint64_t good = p384_fe_is_square(gx);
  p384_choose_element(r, w, x, gx, s, t, ws, good);
  p384_fe_carry(d, w);
  p384_fe_cneg(d, d, good);
  p384_scaled_radicand(d, ad, c, gx);
  p384_pow_m3d4(power, c);
  uint64_t sq = p384_root_and_inverse(y, i, d, ad, power);
  p384_finish_affine(px, py, s, t, r, x, y, i, good, sq);
}
FASTP_STATIC void p384_derive_ac(uint64_t px[6], uint64_t py[6], const uint8_t in[96]) {
  uint64_t s[6]; uint64_t t[6]; uint64_t ws[6]; uint64_t ds[6]; uint64_t dt[6]; uint64_t xs[6]; uint64_t xt[6]; uint64_t gs[6]; uint64_t gt[6]; uint64_t as[6]; uint64_t at[6]; uint64_t cs[6]; uint64_t ct[6]; uint64_t ps[6]; uint64_t pt[6]; uint64_t ys[6]; uint64_t yt[6]; uint64_t is[6]; uint64_t it[6]; uint64_t r[6]; uint64_t x[6]; uint64_t y[6]; uint64_t i[6];
  p384_mix(s, t, in);
  p384_fe_sqr(ds, s);
  p384_fe_neg(ws, ds);
  p384_abscissa(xs, gs, ws);
  p384_fe_sqr(dt, t);
  p384_abscissa(xt, gt, dt);
  p384_scaled_radicand(ds, as, cs, gs);
  p384_scaled_radicand(dt, at, ct, gt);
  p384_pow2_m3d4(ps, pt, cs, ct);
  uint64_t good = p384_root_and_inverse(ys, is, ds, as, ps);
  uint64_t sq_t = p384_root_and_inverse(yt, it, dt, at, pt);
  uint64_t sq = p384_mask_or(good, sq_t);
  p384_fe_cmov(r, t, s, good);
  p384_fe_cmov(x, xt, xs, good);
  p384_fe_cmov(y, yt, ys, good);
  p384_fe_cmov(i, it, is, good);
  p384_finish_affine(px, py, s, t, r, x, y, i, good, sq);
}
FASTP_STATIC void p384_derive_c_gcd(uint64_t px[6], uint64_t py[6], const uint8_t in[96]) {
  uint64_t s[6]; uint64_t t[6]; uint64_t s1[6]; uint64_t t1[6]; uint64_t st[6]; uint64_t ws[6]; uint64_t r[6]; uint64_t w[6]; uint64_t x[6]; uint64_t gx[6]; uint64_t e[6]; uint64_t d[6]; uint64_t inverse[6]; uint64_t u[6]; uint64_t v[6]; uint64_t i[6]; uint64_t y[6]; uint64_t j[6]; uint64_t k[6];
  p384_mix(s, t, in);
  p384_nonzero(s1, s);
  p384_nonzero(t1, t);
  p384_first_try(ws, x, gx, s);
  p384_fe_mul(st, s1, t1);
  p384_fe_mul(e, gx, st);
  p384_fe_mul(d, e, st);
  uint64_t good = p384_fe_inv_is_square(inverse, d);
  p384_fe_cmov(u, s1, t1, good);
  p384_fe_mul(v, e, inverse);
  p384_fe_mul(i, v, u);
  p384_choose_element(r, w, x, gx, s, t, ws, good);
  p384_pow_p1d4(y, gx);
  uint64_t sq = p384_is_root(y, gx);
  uint64_t other = p384_signs(y, s, t, good, sq);
  p384_fe_sqr(j, i);
  p384_fe_cneg(j, j, good);
  p384_fe_mul(k, j, i);
  p384_assemble_affine(px, py, x, y, j, k, other);
}
FASTP_STATIC void p384_derive_d(uint64_t px[6], uint64_t pz[6], const uint8_t in[96]) {
  uint64_t s[6]; uint64_t t[6]; uint64_t ws[6]; uint64_t wt[6]; uint64_t xs[6]; uint64_t xt[6]; uint64_t gs[6]; uint64_t gt[6]; uint64_t w[6]; uint64_t x[6]; uint64_t n[6];
  uint64_t m [ 2 ];
  p384_mix(s, t, in);
  p384_first_try(ws, xs, gs, s);
  p384_fe_sqr(wt, t);
  p384_abscissa(xt, gt, wt);
  p384_fe_is_square2(m, gs, gt);
  uint64_t odd_s = p384_fe_is_odd(s);
  uint64_t not_sq = p384_mask_not(m [ 1 ]);
  uint64_t other = p384_mask_select(not_sq, odd_s, m [ 0 ]);
  p384_fe_cmov(w, wt, ws, m [ 0 ]);
  p384_fe_cmov(x, xt, xs, m [ 0 ]);
  p384_other_numerator(n, w);
  p384_fe_cmov(px, x, n, other);
  p384_fe_cmov(pz, ONE, w, other);
}
FASTP_STATIC void p384_radicand(uint64_t u[6], uint64_t v[6], uint64_t uu[6], uint64_t x[6], uint64_t s[6], const uint8_t in[96]) {
  uint64_t gx[6]; uint64_t vv[6];
  p384_fe_from_bytes(u, in);
  p384_fe_from_bytes(v, & in [ 48 ]);
  p384_nonzero(v, v);
  p384_fe_sqr(uu, u);
  p384_abscissa(x, gx, uu);
  p384_fe_sqr(vv, v);
  p384_fe_mul(s, gx, vv);
}
FASTP_STATIC void p384_fourth_root_written(uint64_t p[18], const uint8_t in[96]) {
  uint64_t u[6]; uint64_t v[6]; uint64_t uu[6]; uint64_t x[6]; uint64_t s[6]; uint64_t l[6]; uint64_t ll[6]; uint64_t n[6]; uint64_t k[6]; uint64_t q[6]; uint64_t sq_[6]; uint64_t c[6]; uint64_t rho[6]; uint64_t r[6]; uint64_t rr[6]; uint64_t z[6]; uint64_t j[6]; uint64_t jj[6]; uint64_t f[6]; uint64_t m[6]; uint64_t mm[6]; uint64_t e[6]; uint64_t ee[6]; uint64_t t[6]; uint64_t a[6]; uint64_t b[6];
  uint64_t p1[18]; uint64_t p2[18];
  p384_radicand(u, v, uu, x, s, in);
  p384_fe_sub(l, ONE, s);
  p384_fe_sqr(ll, l);
  p384_fe_mul_small(t, s, 16);
  p384_fe_add(n, ll, t);
  p384_fe_mul(t, s, l);
  p384_fe_mul(k, FR_K, t);
  p384_fe_sqr(t, n);
  p384_fe_mul(a, t, n);
  p384_fe_mul(t, ll, l);
  p384_fe_mul(b, k, t);
  p384_fe_add(a, a, b);
  p384_fe_mul(q, FR_B, a);
  p384_fe_mul(sq_, s, q);
  p384_fe_mul(c, sq_, q);
  p384_pow_m7d8(rho, c);
  p384_fe_mul(r, rho, sq_);
  p384_fe_sqr(rr, r);
  p384_fe_mul(z, rr, q);
  uint64_t sq = p384_is_root(z, s);
  uint64_t odd = p384_fe_is_odd(u);
  p384_fe_cneg(r, r, odd);
  p384_other_numerator(t, uu);
  p384_fe_cmov(x, t, x, sq);
  p384_fe_cmov(j, u, ONE, sq);
  p384_fe_mul(f, j, v);
  p384_fe_mul(& p1 [ 0 ], x, f);
  p384_fe_carry(& p1 [ 6 ], z);
  p384_fe_sqr(jj, j);
  p384_fe_mul(& p1 [ 12 ], jj, f);
  p384_fe_mul_small(t, z, 4);
  p384_fe_add(m, l, t);
  p384_fe_cmov(m, m, ONE, sq);
  p384_fe_cmov(k, k, ZERO, sq);
  p384_fe_sub(t, ONE, z);
  p384_fe_mul(a, SQRT2, t);
  p384_fe_add(b, ONE, z);
  p384_fe_cmov(t, a, b, sq);
  p384_fe_mul(e, t, m);
  p384_fe_mul(f, r, e);
  p384_fe_sqr(mm, m);
  p384_fe_mul(a, n, mm);
  p384_fe_mul(b, k, l);
  p384_fe_add(a, a, b);
  p384_fe_mul(& p2 [ 0 ], a, f);
  p384_fe_mul(a, mm, m);
  p384_fe_sub(& p2 [ 6 ], a, k);
  p384_fe_sqr(ee, e);
  p384_fe_mul(a, z, ee);
  p384_fe_mul(b, FR_BINV, a);
  p384_fe_mul(& p2 [ 12 ], b, f);
  p384_point_add(p, p1, p2);
}
FASTP_STATIC void p384_second_radicand(uint64_t l[6], uint64_t n[6], uint64_t k[6], uint64_t kl[6], uint64_t q[6], const uint64_t s[6]) {
  uint64_t ll[6]; uint64_t t[6]; uint64_t a[6]; uint64_t b[6];
  p384_fe_sub(l, ONE, s);
  p384_fe_sqr(ll, l);
  p384_fe_mul_small(t, s, 16);
  p384_fe_add(n, ll, t);
  p384_fe_sub(t, l, ll);
  p384_fe_mul(k, t, FR_K);
  p384_fe_mul(kl, k, l);
  p384_fe_sqr(t, n);
  p384_fe_mul(a, t, n);
  p384_fe_mul(b, kl, ll);
  p384_fe_add(q, a, b);
}
FASTP_STATIC void p384_first_point(uint64_t p[18], const uint64_t u[6], const uint64_t uu[6], const uint64_t x[6], const uint64_t y[6], const uint64_t scale[6], uint64_t sq) {
  uint64_t t[6]; uint64_t j[6]; uint64_t f[6];
  p384_fe_cmov(j, u, ONE, sq);
  p384_fe_mul(f, j, scale);
  p384_other_numerator(t, uu);
  p384_fe_cmov(t, t, x, sq);
  p384_fe_mul(& p [ 0 ], t, f);
  p384_fe_carry(& p [ 6 ], y);
  p384_fe_cmov(t, uu, ONE, sq);
  p384_fe_mul(& p [ 12 ], t, f);
}
FASTP_STATIC void p384_fourth_root_shared(uint64_t p[18], const uint8_t in[96]) {
  uint64_t u[6]; uint64_t v[6]; uint64_t uu[6]; uint64_t x[6]; uint64_t s[6]; uint64_t l[6]; uint64_t n[6]; uint64_t k[6]; uint64_t kl[6]; uint64_t q[6]; uint64_t sq_[6]; uint64_t c[6]; uint64_t rho[6]; uint64_t r[6]; uint64_t rr[6]; uint64_t z[6]; uint64_t m[6]; uint64_t mm[6]; uint64_t e[6]; uint64_t f[6]; uint64_t ff[6]; uint64_t t[6]; uint64_t a[6]; uint64_t b[6];
  uint64_t p1[18]; uint64_t p2[18];
  p384_radicand(u, v, uu, x, s, in);
  p384_second_radicand(l, n, k, kl, q, s);
  p384_fe_mul(sq_, s, q);
  p384_fe_mul(c, sq_, q);
  p384_pow_m7d8(rho, c);
  p384_fe_mul(r, rho, sq_);
  p384_fe_sqr(rr, r);
  p384_fe_mul(z, rr, q);
  uint64_t sq = p384_is_root(z, s);
  uint64_t odd = p384_fe_is_odd(u);
  p384_fe_cneg(r, r, odd);
  p384_fe_cneg(z, z, 0x0);
  p384_fe_carry(z, z);
  p384_first_point(p1, u, uu, x, z, v, sq);
  p384_fe_mul_small(t, z, 4);
  p384_fe_add(m, l, t);
  p384_fe_cmov(m, m, ONE, sq);
  p384_fe_sqr(mm, m);
  p384_fe_sub(a, ONE, z);
  p384_fe_add(b, ONE, z);
  p384_fe_cmov(t, a, b, sq);
  p384_fe_mul(e, t, m);
  p384_fe_mul(a, r, e);
  p384_fe_cmov(t, FR_KM, FR_KP, sq);
  p384_fe_mul(f, a, t);
  p384_fe_mul(a, n, mm);
  p384_fe_cmov(t, kl, ZERO, sq);
  p384_fe_add(a, a, t);
  p384_fe_mul(& p2 [ 0 ], a, f);
  p384_fe_mul(a, mm, m);
  p384_fe_cmov(t, k, ZERO, sq);
  p384_fe_sub(& p2 [ 6 ], a, t);
  p384_fe_sqr(ff, f);
  p384_fe_mul(a, ff, f);
  p384_fe_mul(& p2 [ 12 ], a, q);
  p384_point_add(p, p1, p2);
}
FASTP_STATIC void p384_forward_begin(uint64_t f[72], const uint8_t in[96]) {
  uint64_t kl[6];
  p384_radicand(& f [ 0 ], & f [ 6 ], & f [ 12 ], & f [ 18 ], & f [ 24 ], in);
  p384_second_radicand(& f [ 30 ], & f [ 36 ], & f [ 42 ], kl, & f [ 48 ], & f [ 24 ]);
  p384_fe_mul(& f [ 54 ], & f [ 24 ], & f [ 48 ]);
  p384_fe_sqr(& f [ 60 ], & f [ 48 ]);
  p384_fe_mul(& f [ 66 ], & f [ 24 ], & f [ 60 ]);
}
FASTP_STATIC void p384_forward_end(uint64_t p[18], const uint64_t f[72], const uint64_t root[6]) {
  uint64_t r[6]; uint64_t z[6]; uint64_t vq[6]; uint64_t m[6]; uint64_t mm[6]; uint64_t kq[6]; uint64_t e[6]; uint64_t g[6]; uint64_t gg[6]; uint64_t t[6]; uint64_t a[6]; uint64_t b[6];
  uint64_t p1[18]; uint64_t p2[18];
  p384_fe_sqr(z, root);
  uint64_t sq = p384_is_root(z, & f [ 66 ]);
  uint64_t odd = p384_fe_is_odd(& f [ 0 ]);
  p384_fe_cneg(r, root, odd);
  p384_fe_cneg(z, z, 0x0);
  p384_fe_mul(vq, & f [ 6 ], & f [ 48 ]);
  p384_first_point(p1, & f [ 0 ], & f [ 12 ], & f [ 18 ], z, vq, sq);
  p384_fe_mul_small(t, z, 4);
  p384_fe_sub(m, & f [ 48 ], & f [ 54 ]);
  p384_fe_add(m, m, t);
  p384_fe_cmov(m, m, & f [ 48 ], sq);
  p384_fe_sqr(mm, m);
  p384_fe_cmov(t, & f [ 42 ], ZERO, sq);
  p384_fe_mul(kq, t, & f [ 60 ]);
  p384_fe_add(t, & f [ 54 ], z);
  p384_triple(a, t);
  p384_fe_mul(b, & f [ 24 ], z);
  p384_fe_add(a, a, b);
  p384_fe_cmov(a, a, z, sq);
  p384_fe_add(e, & f [ 48 ], a);
  p384_fe_mul(a, r, e);
  p384_fe_cmov(t, FR_KM, FR_KP, sq);
  p384_fe_mul(g, a, t);
  p384_fe_mul(a, & f [ 36 ], mm);
  p384_fe_mul(b, kq, & f [ 30 ]);
  p384_fe_add(a, a, b);
  p384_fe_mul(t, a, & f [ 48 ]);
  p384_fe_mul(& p2 [ 0 ], t, g);
  p384_fe_mul(a, mm, m);
  p384_fe_mul(b, kq, & f [ 48 ]);
  p384_fe_sub(a, a, b);
  p384_fe_mul(& p2 [ 6 ], a, & f [ 60 ]);
  p384_fe_sqr(gg, g);
  p384_fe_mul(& p2 [ 12 ], gg, g);
  p384_point_add(p, p1, p2);
}
FASTP_STATIC void p384_fourth_root_forward(uint64_t p[18], const uint8_t in[96]) {
  uint64_t f[72];
  uint64_t r[6];
  p384_forward_begin(f, in);
  p384_pow_p1d8(r, & f [ 66 ]);
  p384_forward_end(p, f, r);
}
FASTP_STATIC void p384_fourth_root_forward_x2(uint64_t p[18], uint64_t q[18], const uint8_t in[192]) {
  uint64_t f[72]; uint64_t g[72];
  uint64_t r[6]; uint64_t s[6];
  p384_forward_begin(f, in);
  p384_forward_begin(g, & in [ 96 ]);
  p384_pow2_p1d8(r, s, & f [ 66 ], & g [ 66 ]);
  p384_forward_end(p, f, r);
  p384_forward_end(q, g, s);
}
FASTP_STATIC void p384_fourth_root_inverse_in_power(uint64_t px[6], uint64_t py[6], const uint8_t in[96]) {
  uint64_t u[6]; uint64_t v[6]; uint64_t uu[6]; uint64_t hv[6]; uint64_t s[6]; uint64_t ss[6]; uint64_t sss[6]; uint64_t e[6]; uint64_t ee[6]; uint64_t se[6]; uint64_t see[6]; uint64_t n[6]; uint64_t ksee[6]; uint64_t q[6]; uint64_t x[6]; uint64_t num[6]; uint64_t xs[6]; uint64_t h0p[6]; uint64_t h1p[6]; uint64_t h0m[6]; uint64_t h1m[6]; uint64_t fu[6]; uint64_t dp[6]; uint64_t dm[6]; uint64_t d1[6]; uint64_t d[6]; uint64_t qd[6]; uint64_t y[6]; uint64_t c[6];
  uint64_t rho[6]; uint64_t w[6]; uint64_t r[6]; uint64_t z[6]; uint64_t sz[6]; uint64_t i[6]; uint64_t z2[6]; uint64_t a0[6]; uint64_t a1[6]; uint64_t b0[6]; uint64_t b1[6]; uint64_t zp[6]; uint64_t h[6]; uint64_t y2[6]; uint64_t u3[6]; uint64_t big[6]; uint64_t slope[6]; uint64_t j[6]; uint64_t tj[6]; uint64_t x1[6]; uint64_t t[6]; uint64_t a[6]; uint64_t b[6];
  p384_fe_from_bytes(u, in);
  p384_fe_from_bytes(v, & in [ 48 ]);
  p384_nonzero(v, v);
  p384_fe_sqr(uu, u);
  p384_fe_sqr(a, uu);
  p384_fe_add(a, a, FA_H1);
  p384_fe_add(b, uu, FA_H2);
  p384_fe_mul(t, a, b);
  p384_fe_add(t, t, FA_H0);
  p384_fe_mul(hv, t, v);
  p384_fe_mul(t, hv, v);
  p384_fe_mul(s, t, FA_ETA3);
  p384_fe_sqr(ss, s);
  p384_fe_sub(se, s, ss);
  p384_fe_carry(se, se);
  p384_fe_sub(e, ONE, s);
  p384_fe_sub(ee, e, se);
  p384_fe_carry(ee, ee);
  p384_fe_mul(see, s, ee);
  p384_fe_add(sss, see, s);
  p384_fe_sub(sss, sss, se);
  p384_fe_sub(sss, sss, se);
  p384_fe_mul_small(t, s, 16);
  p384_fe_add(n, ee, t);
  p384_fe_mul(ksee, see, FR_K);
  p384_fe_sqr(a, ee);
  p384_fe_add(a, a, ksee);
  p384_fe_mul_small(t, ss, 256);
  p384_fe_sub(big, a, t);
  p384_triple(b, t);
  p384_fe_add(a, a, b);
  p384_fe_mul_small(t, see, 48);
  p384_fe_add(a, a, t);
  p384_fe_mul(q, ee, a);
  p384_fe_mul_small(t, sss, 4096);
  p384_fe_add(q, q, t);
  p384_fe_add(x, uu, FA_X0);
  p384_fe_mul(xs, x, s);
  p384_fe_mul(a, n, FA_W2);
  p384_fe_mul_small(t, xs, 8);
  p384_fe_sub(h0p, a, t);
  p384_fe_add(t, x, xs);
  p384_fe_mul_small(t, t, 4);
  p384_fe_neg(h1p, t);
  p384_fe_sqr(a, h0p);
  p384_fe_sqr(t, h1p);
  p384_fe_mul(b, s, t);
  p384_fe_sub(a, a, b);
  p384_fe_mul(dp, e, a);
  p384_fe_mul(num, uu, FA_X1);
  p384_fe_sub(num, num, FA_ETA);
  p384_fe_cneg(fu, uu, 0x0);
  p384_fe_add(t, sss, s);
  p384_fe_mul_small(a, t, 48);
  p384_fe_mul_small(t, ss, 160);
  p384_fe_add(t, a, t);
  p384_fe_mul(a, num, t);
  p384_fe_mul(b, fu, big);
  p384_fe_add(h0m, a, b);
  p384_fe_mul(a, fu, n);
  p384_fe_mul(b, num, ee);
  p384_fe_sub(a, a, b);
  p384_fe_mul_small(h1m, a, 8);
  p384_fe_sqr(a, h0m);
  p384_fe_sqr(t, h1m);
  p384_fe_mul(b, see, t);
  p384_fe_add(a, a, b);
  p384_fe_add(t, ss, s);
  p384_fe_mul_small(t, t, 15);
  p384_fe_add(t, t, sss);
  p384_fe_add(t, t, ONE);
  p384_fe_mul(b, u, t);
  p384_fe_mul(dm, a, b);
  p384_fe_mul(d1, dp, dm);
  p384_fe_sqr(d, d1);
  p384_fe_mul(qd, q, d);
  p384_fe_sqr(t, d);
  p384_fe_mul(a, t, s);
  p384_fe_mul(y, a, qd);
  p384_fe_mul(c, y, qd);
  p384_pow_m7d8(rho, c);
  p384_fe_mul(w, rho, y);
  p384_fe_mul(r, w, q);
  p384_fe_mul(z, r, w);
  uint64_t sq = p384_is_root(z, s);
  p384_fe_cneg(z, z, 0x0);
  p384_fe_carry(z, z);
  p384_fe_sqr(t, qd);
  p384_fe_mul(a, rho, t);
  p384_fe_mul(b, a, w);
  p384_fe_mul(i, b, d1);
  uint64_t odd = p384_fe_is_odd(u);
  p384_fe_cneg(r, r, odd);
  p384_fe_mul(sz, s, z);
  p384_fe_sub(t, sz, s);
  p384_triple(t, t);
  p384_fe_sub(t, t, ss);
  p384_fe_cmov(t, t, s, sq);
  p384_fe_add(z2, z, t);
  p384_triple(t, s);
  p384_fe_cmov(t, t, ZERO, sq);
  p384_fe_add(a0, ONE, t);
  p384_triple(t, z);
  p384_fe_add(t, t, sz);
  p384_fe_carry(t, t);
  p384_fe_cmov(a1, t, z, sq);
  p384_fe_cmov(b0, h0m, h0p, sq);
  p384_fe_sub(t, z, sz);
  p384_fe_cmov(t, t, z, sq);
  p384_fe_cmov(a, h1m, h1p, sq);
  p384_fe_mul(b1, t, a);
  p384_fe_add(h, b0, b1);
  p384_fe_add(zp, a0, a1);
  p384_fe_add(zp, zp, zp);
  p384_fe_cmov(t, dp, dm, sq);
  p384_fe_mul(a, i, t);
  p384_fe_cmov(t, FA_IM, FA_IP, sq);
  p384_fe_mul(b, a, t);
  p384_fe_sub(a0, a0, a1);
  p384_fe_sub(b0, b0, b1);
  p384_fe_mul(t, a0, b0);
  p384_fe_mul(i, b, t);
  p384_fe_mul_small(t, ee, 12);
  p384_fe_mul_small(a, s, 64);
  p384_fe_sub(t, t, a);
  p384_fe_mul(b, z, t);
  p384_fe_add(b, b, ee);
  p384_fe_sub(b, b, see);
  p384_fe_mul_small(t, se, 48);
  p384_fe_sub(b, b, t);
  p384_fe_mul(t, se, FR_K);
  p384_fe_sub(b, b, t);
  p384_fe_cmov(b, b, ONE, sq);
  p384_fe_mul(y2, r, b);
  p384_fe_cmov(num, num, x, sq);
  p384_fe_mul(t, u, uu);
  p384_fe_cmov(u3, t, FA_W3, sq);
  p384_fe_mul(t, z2, zp);
  p384_fe_add(t, t, t);
  p384_fe_add(a, t, t);
  p384_fe_cmov(q, a, t, sq);
  p384_fe_mul(a, hv, zp);
  p384_fe_mul(b, a, q);
  p384_fe_cmov(t, FA_MM, FA_MP, sq);
  p384_fe_mul(big, b, t);
  p384_fe_mul(a, y2, u3);
  p384_fe_sub(a, a, big);
  p384_fe_mul(slope, a, i);
  p384_fe_mul(j, h, i);
  p384_fe_sqr(t, j);
  p384_fe_mul(tj, z, t);
  p384_fe_mul(a, num, q);
  p384_fe_mul(x1, a, tj);
  p384_fe_sqr(a, slope);
  p384_fe_mul(b, h, tj);
  p384_fe_sub(a, a, b);
  p384_fe_sub(a, a, x1);
  p384_fe_sub(a, a, x1);
  p384_fe_carry(px, a);
  p384_fe_sub(t, x1, px);
  p384_fe_mul(a, slope, t);
  p384_fe_mul(t, tj, j);
  p384_fe_mul(b, big, t);
  p384_fe_sub(py, a, b);
}
FASTP_STATIC void p384_sswu_begin(uint64_t s[48], const uint8_t in[72]) {
  uint64_t uu[6]; uint64_t t[6]; uint64_t a[6]; uint64_t b[6];
  p384_fe_from_wide(& s [ 0 ], in);
  p384_fe_sqr(uu, & s [ 0 ]);
  p384_fe_mul_small(t, uu, 12);
  p384_fe_neg(& s [ 6 ], t);
  p384_fe_sqr(a, t);
  p384_fe_sub(a, a, t);
  p384_fe_add(t, a, ONE);
  p384_fe_mul(& s [ 12 ], B, t);
  uint64_t z = p384_fe_is_zero(a);
  p384_fe_cmov(a, a, SSWU_C1, z);
  p384_triple(& s [ 18 ], a);
  p384_fe_sqr(& s [ 24 ], & s [ 18 ]);
  p384_fe_mul(& s [ 36 ], & s [ 24 ], & s [ 18 ]);
  p384_triple(t, & s [ 24 ]);
  p384_fe_sqr(a, & s [ 12 ]);
  p384_fe_sub(a, a, t);
  p384_fe_mul(b, a, & s [ 12 ]);
  p384_fe_mul(t, B, & s [ 36 ]);
  p384_fe_add(& s [ 30 ], b, t);
  p384_fe_mul(& s [ 42 ], & s [ 30 ], & s [ 36 ]);
}
FASTP_STATIC uint64_t p384_sswu_root(uint64_t y1[6], const uint64_t s[48], const uint64_t power[6]) {
  uint64_t yy[6]; uint64_t t[6];
  p384_fe_mul(y1, & s [ 30 ], power);
  p384_fe_sqr(yy, y1);
  p384_fe_mul(t, yy, & s [ 36 ]);
  uint64_t sq = p384_fe_equal(& s [ 30 ], t);
  return sq;
}
FASTP_STATIC void p384_sswu_end(uint64_t x[6], uint64_t y[6], const uint64_t s[48], const uint64_t y1[6], uint64_t sq) {
  uint64_t t[6]; uint64_t a[6];
  p384_fe_mul(x, & s [ 6 ], & s [ 12 ]);
  p384_fe_cmov(x, x, & s [ 12 ], sq);
  p384_fe_mul(t, y1, SSWU_C2);
  p384_fe_mul(a, & s [ 6 ], & s [ 0 ]);
  p384_fe_mul(y, a, t);
  p384_fe_cmov(y, y, y1, sq);
  uint64_t odd_u = p384_fe_is_odd(& s [ 0 ]);
  uint64_t odd_y = p384_fe_is_odd(y);
  uint64_t flip = p384_mask_xor(odd_u, odd_y);
  p384_fe_cneg(y, y, flip);
}
FASTP_STATIC void p384_sswu_point(uint64_t p[18], const uint64_t s[48], const uint64_t power[6]) {
  uint64_t y[6]; uint64_t y1[6];
  uint64_t sq = p384_sswu_root(y1, s, power);
  p384_sswu_end(& p [ 0 ], y, s, y1, sq);
  p384_fe_mul(& p [ 6 ], y, & s [ 18 ]);
  p384_fe_carry(& p [ 12 ], & s [ 18 ]);
}
FASTP_STATIC void p384_sswu_encode(uint64_t p[18], const uint8_t in[72]) {
  uint64_t s[48];
  uint64_t power[6];
  p384_sswu_begin(s, in);
  p384_pow_m3d4(power, & s [ 42 ]);
  p384_sswu_point(p, s, power);
}
FASTP_STATIC void p384_sswu_affine(uint64_t x[6], uint64_t y[6], const uint64_t s[48], const uint64_t power[6], const uint64_t y1[6], uint64_t sq) {
  uint64_t xn[6]; uint64_t i[6]; uint64_t j[6];
  p384_sswu_end(xn, y, s, y1, sq);
  uint64_t not_sq = p384_mask_not(sq);
  p384_fe_mul(i, power, y1);
  p384_fe_cneg(i, i, not_sq);
  p384_fe_mul(j, i, & s [ 24 ]);
  p384_fe_mul(x, xn, j);
}
FASTP_STATIC void p384_sswu_encode_inverse_in_power(uint64_t x[6], uint64_t y[6], const uint8_t in[72]) {
  uint64_t s[48];
  uint64_t power[6]; uint64_t y1[6];
  p384_sswu_begin(s, in);
  p384_pow_m3d4(power, & s [ 42 ]);
  uint64_t sq = p384_sswu_root(y1, s, power);
  p384_sswu_affine(x, y, s, power, y1, sq);
}
FASTP_STATIC void p384_sswu_hash(uint64_t p[18], const uint8_t in[144]) {
  uint64_t s[48]; uint64_t t[48];
  uint64_t a[6]; uint64_t b[6];
  uint64_t q0[18]; uint64_t q1[18];
  p384_sswu_begin(s, in);
  p384_sswu_begin(t, & in [ 72 ]);
  p384_pow2_m3d4(a, b, & s [ 42 ], & t [ 42 ]);
  p384_sswu_point(q0, s, a);
  p384_sswu_point(q1, t, b);
  p384_point_add(p, q0, q1);
}
FASTP_STATIC void p384_sswu_hash_serial(uint64_t p[18], const uint8_t in[144]) {
  uint64_t q0[18]; uint64_t q1[18];
  p384_sswu_encode(q0, in);
  p384_sswu_encode(q1, & in [ 72 ]);
  p384_point_add(p, q0, q1);
}
FASTP_STATIC void p384_sswu_hash_inverse_in_power(uint64_t px[6], uint64_t py[6], const uint8_t in[144]) {
  uint64_t s[48]; uint64_t t[48];
  uint64_t a1[6]; uint64_t a2[6]; uint64_t b1[6]; uint64_t b2[6]; uint64_t e11[6]; uint64_t e12[6]; uint64_t e21[6]; uint64_t e22[6]; uint64_t e1[6]; uint64_t e2[6]; uint64_t e[6]; uint64_t c[6]; uint64_t g[6]; uint64_t ps[6]; uint64_t pt[6]; uint64_t ys[6]; uint64_t yt[6]; uint64_t x0[6]; uint64_t y0[6]; uint64_t x1[6]; uint64_t y1[6]; uint64_t i[6]; uint64_t slope[6]; uint64_t u[6]; uint64_t v[6];
  p384_sswu_begin(s, in);
  p384_sswu_begin(t, & in [ 72 ]);
  p384_fe_mul(a1, & s [ 12 ], & t [ 18 ]);
  p384_fe_mul(a2, a1, & s [ 6 ]);
  p384_fe_mul(b1, & t [ 12 ], & s [ 18 ]);
  p384_fe_mul(b2, b1, & t [ 6 ]);
  p384_fe_sub(e11, a1, b1);
  p384_fe_sub(e12, a1, b2);
  p384_fe_sub(e21, a2, b1);
  p384_fe_sub(e22, a2, b2);
  p384_fe_mul(e1, e11, e12);
  p384_fe_mul(e2, e21, e22);
  p384_fe_mul(e, e1, e2);
  p384_fe_sqr(u, e);
  p384_fe_mul(c, & s [ 42 ], u);
  p384_pow2_m3d4(g, pt, c, & t [ 42 ]);
  p384_fe_mul(ps, g, e);
  uint64_t sq_s = p384_sswu_root(ys, s, ps);
  uint64_t sq_t = p384_sswu_root(yt, t, pt);
  p384_sswu_affine(x0, y0, s, ps, ys, sq_s);
  p384_sswu_affine(x1, y1, t, pt, yt, sq_t);
  p384_fe_mul(u, g, ys);
  p384_fe_mul(i, u, & s [ 36 ]);
  uint64_t not_sq = p384_mask_not(sq_s);
  p384_fe_cneg(i, i, not_sq);
  p384_fe_cmov(u, e1, e2, sq_s);
  p384_fe_mul(v, i, u);
  p384_fe_cmov(e11, e21, e11, sq_s);
  p384_fe_cmov(e12, e22, e12, sq_s);
  p384_fe_cmov(u, e11, e12, sq_t);
  p384_fe_mul(i, v, u);
  p384_fe_mul(u, & s [ 18 ], & t [ 18 ]);
  p384_fe_mul(v, i, u);
  p384_fe_carry(y0, y0);
  p384_fe_carry(y1, y1);
  p384_fe_sub(u, y0, y1);
  p384_fe_mul(slope, u, v);
  p384_fe_sqr(u, slope);
  p384_fe_sub(u, u, x0);
  p384_fe_sub(u, u, x1);
  p384_fe_carry(u, u);
  p384_fe_sub(v, x0, u);
  p384_fe_mul(c, slope, v);
  p384_fe_sub(c, c, y0);
  uint64_t none = p384_fe_is_zero(e);
  p384_fe_cmov(px, u, ZERO, none);
  p384_fe_cmov(py, c, ZERO, none);
}
FASTP_STATIC void p384_sswu_numerators(uint64_t xn[6], uint64_t yn[6], const uint64_t s[48], const uint64_t c[6], const uint64_t r[6]) {
  uint64_t t[6]; uint64_t a[6];
  uint64_t sq = p384_is_root(r, c);
  p384_fe_mul(xn, & s [ 6 ], & s [ 12 ]);
  p384_fe_cmov(xn, xn, & s [ 12 ], sq);
  p384_fe_mul(t, r, SSWU_C2);
  p384_fe_mul(a, & s [ 6 ], & s [ 0 ]);
  p384_fe_mul(yn, a, t);
  p384_fe_cmov(yn, yn, r, sq);
}
FASTP_STATIC uint64_t p384_sswu_scale(uint64_t x[6], uint64_t y[6], const uint64_t s[48], const uint64_t xn[6], const uint64_t yn[6], const uint64_t i[6]) {
  uint64_t ii[6];
  p384_fe_mul(x, xn, i);
  p384_fe_sqr(ii, i);
  p384_fe_mul(y, yn, ii);
  uint64_t odd_u = p384_fe_is_odd(& s [ 0 ]);
  uint64_t odd_y = p384_fe_is_odd(y);
  uint64_t flip = p384_mask_xor(odd_u, odd_y);
  return flip;
}
FASTP_STATIC void p384_sswu_hash_forward(uint64_t px[6], uint64_t py[6], const uint8_t in[144]) {
  uint64_t s[48]; uint64_t t[48];
  uint64_t c0[6]; uint64_t c1[6]; uint64_t r0[6]; uint64_t r1[6]; uint64_t xn0[6]; uint64_t xn1[6]; uint64_t yn0[6]; uint64_t yn1[6]; uint64_t den[6]; uint64_t w[6]; uint64_t i[6]; uint64_t iw[6]; uint64_t id[6]; uint64_t i0[6]; uint64_t i1[6]; uint64_t x0[6]; uint64_t x1[6]; uint64_t y0[6]; uint64_t y1[6]; uint64_t slope[6]; uint64_t u[6]; uint64_t v[6];
  p384_sswu_begin(s, in);
  p384_sswu_begin(t, & in [ 72 ]);
  p384_fe_mul(c0, & s [ 30 ], & s [ 18 ]);
  p384_fe_mul(c1, & t [ 30 ], & t [ 18 ]);
  p384_pow2_p1d4(r0, r1, c0, c1);
  p384_sswu_numerators(xn0, yn0, s, c0, r0);
  p384_sswu_numerators(xn1, yn1, t, c1, r1);
  p384_fe_mul(u, xn0, & t [ 18 ]);
  p384_fe_mul(v, xn1, & s [ 18 ]);
  p384_fe_sub(den, u, v);
  uint64_t equal = p384_fe_is_zero(den);
  p384_fe_add(u, yn0, yn0);
  p384_fe_cmov(den, den, u, equal);
  p384_fe_mul(w, & s [ 18 ], & t [ 18 ]);
  p384_fe_mul(u, w, den);
  p384_fe_inv(i, u);
  p384_fe_mul(iw, i, den);
  p384_fe_mul(id, i, w);
  p384_fe_mul(i0, iw, & t [ 18 ]);
  p384_fe_mul(i1, iw, & s [ 18 ]);
  uint64_t flip0 = p384_sswu_scale(x0, y0, s, xn0, yn0, i0);
  uint64_t flip1 = p384_sswu_scale(x1, y1, t, xn1, yn1, i1);
  p384_fe_cneg(y0, y0, flip0);
  p384_fe_cneg(y1, y1, flip1);
  p384_fe_carry(y0, y0);
  p384_fe_carry(y1, y1);
  p384_fe_sqr(u, x0);
  p384_fe_sub(u, u, ONE);
  p384_triple(v, u);
  p384_fe_cneg(v, v, flip0);
  p384_fe_sub(u, y0, y1);
  p384_fe_cmov(u, u, v, equal);
  p384_fe_cmov(w, w, & s [ 24 ], equal);
  p384_fe_mul(v, u, w);
  p384_fe_mul(slope, v, id);
  p384_fe_sqr(u, slope);
  p384_fe_sub(u, u, x0);
  p384_fe_sub(u, u, x1);
  p384_fe_carry(u, u);
  p384_fe_sub(v, x0, u);
  p384_fe_mul(w, slope, v);
  p384_fe_sub(w, w, y0);
  p384_fe_add(v, y0, y1);
  uint64_t opposite = p384_fe_is_zero(v);
  uint64_t none = p384_mask_and(equal, opposite);
  p384_fe_cmov(px, u, ZERO, none);
  p384_fe_cmov(py, w, ZERO, none);
}
FASTP_STATIC void p384_total_begin(uint64_t s[24], const uint8_t in[48]) {
  p384_fe_from_bytes(& s [ 0 ], in);
  p384_fe_sqr(& s [ 6 ], & s [ 0 ]);
  p384_abscissa(& s [ 12 ], & s [ 18 ], & s [ 6 ]);
}
FASTP_STATIC void p384_total_end(uint64_t p[18], const uint64_t s[24], const uint64_t root[6]) {
  uint64_t y[6];
  uint64_t sq = p384_is_root(root, & s [ 18 ]);
  uint64_t odd = p384_fe_is_odd(& s [ 0 ]);
  uint64_t flip = p384_mask_and(sq, odd);
  uint64_t other = p384_mask_not(sq);
  p384_fe_cneg(y, root, flip);
  p384_assemble(p, & s [ 0 ], & s [ 6 ], & s [ 12 ], y, other);
}
FASTP_STATIC void p384_total_branch(uint64_t p[18], const uint8_t in[48]) {
  uint64_t s[24];
  uint64_t y[6];
  p384_total_begin(s, in);
  p384_pow_p1d4(y, & s [ 18 ]);
  p384_total_end(p, s, y);
}
FASTP_STATIC void p384_total_twice(uint64_t p[18], const uint8_t in[96]) {
  uint64_t s[24]; uint64_t t[24];
  uint64_t y[6]; uint64_t z[6];
  uint64_t p1[18]; uint64_t p2[18];
  p384_total_begin(s, in);
  p384_total_begin(t, & in [ 48 ]);
  p384_pow2_p1d4(y, z, & s [ 18 ], & t [ 18 ]);
  p384_total_end(p1, s, y);
  p384_total_end(p2, t, z);
  p384_point_add(p, p1, p2);
}
FASTP_STATIC void p384_total_twice_serial(uint64_t p[18], const uint8_t in[96]) {
  uint64_t p1[18]; uint64_t p2[18];
  p384_total_branch(p1, in);
  p384_total_branch(p2, & in [ 48 ]);
  p384_point_add(p, p1, p2);
}
FASTP_STATIC void p384_scaled_rhs(uint64_t x[6], uint64_t r[6], const uint64_t n[6], const uint64_t d[6], const uint64_t dd[6], const uint64_t bd4[6]) {
  uint64_t s[6]; uint64_t t[6];
  p384_fe_mul(x, d, n);
  p384_fe_sqr(s, n);
  p384_triple(t, dd);
  p384_fe_sub(s, s, t);
  p384_fe_mul(t, x, s);
  p384_fe_add(t, t, bd4);
  p384_nonzero(r, t);
}
FASTP_STATIC void p384_two_symbols(uint64_t p[18], const uint8_t in[96]) {
  uint64_t m[6]; uint64_t s[6]; uint64_t mm[6]; uint64_t ss[6]; uint64_t d[6]; uint64_t n[6]; uint64_t dn[6]; uint64_t dd[6]; uint64_t h[6]; uint64_t plus[6]; uint64_t minus[6]; uint64_t e[6]; uint64_t n1[6]; uint64_t n2[6]; uint64_t n3[6]; uint64_t d3[6]; uint64_t d2[6]; uint64_t dd3[6]; uint64_t dd2[6]; uint64_t bd4[6]; uint64_t x1[6]; uint64_t x2[6]; uint64_t x3[6]; uint64_t r1[6]; uint64_t r2[6]; uint64_t r3[6]; uint64_t y[6]; uint64_t a[6]; uint64_t b[6];
  uint64_t sq [ 2 ];
  p384_fe_from_bytes(m, in);
  p384_fe_from_bytes(s, & in [ 48 ]);
  p384_fe_sqr(mm, m);
  p384_fe_sqr(ss, s);
  p384_triple(a, mm);
  p384_fe_add(d, ONE, a);
  p384_fe_sub(n, ONE, a);
  p384_fe_mul(dn, d, n);
  p384_fe_sqr(dd, d);
  p384_fe_sqr(a, n);
  p384_fe_mul_small(a, a, 8);
  p384_fe_mul_small(b, dd, 6);
  p384_fe_sub(a, a, b);
  p384_fe_mul(h, dn, a);
  p384_fe_sqr(a, dd);
  p384_fe_mul(b, B, a);
  p384_fe_add(h, h, b);
  p384_fe_carry(h, h);
  p384_fe_add(plus, ss, h);
  p384_fe_sub(minus, ss, h);
  p384_fe_mul(a, mm, ss);
  p384_fe_mul_small(e, a, 144);
  p384_fe_mul(a, dn, e);
  p384_fe_sqr(n3, plus);
  p384_fe_add(n3, n3, a);
  p384_fe_add(n3, n3, a);
  p384_fe_mul(d3, dd, e);
  p384_fe_mul(d2, d, plus);
  p384_fe_mul(a, m, minus);
  p384_fe_mul_small(a, a, 6);
  p384_fe_mul(b, n, plus);
  p384_fe_sub(n1, a, b);
  p384_fe_neg(n2, a);
  p384_fe_sub(n2, n2, b);
  p384_fe_sqr(dd3, d3);
  p384_fe_sqr(a, dd3);
  p384_fe_mul(b, B, a);
  p384_scaled_rhs(x3, r3, n3, d3, dd3, b);
  p384_fe_sqr(dd2, d2);
  p384_fe_sqr(a, dd2);
  p384_fe_mul(bd4, B, a);
  p384_scaled_rhs(x2, r2, n2, d2, dd2, bd4);
  p384_scaled_rhs(x1, r1, n1, d2, dd2, bd4);
  p384_fe_is_square2(sq, r3, r2);
  p384_fe_cmov(x1, x1, x2, sq [ 1 ]);
  p384_fe_cmov(& p [ 0 ], x1, x3, sq [ 0 ]);
  p384_fe_cmov(r1, r1, r2, sq [ 1 ]);
  p384_fe_cmov(r1, r1, r3, sq [ 0 ]);
  p384_fe_cmov(& p [ 12 ], dd2, dd3, sq [ 0 ]);
  p384_pow_p1d4(y, r1);
  uint64_t odd = p384_fe_is_odd(s);
  p384_fe_cneg(& p [ 6 ], y, odd);
}
FASTP_STATIC void p384_sixth_begin(uint64_t t[6], uint64_t tt[6], uint64_t t4[6], uint64_t f[6], uint64_t s[24], const uint8_t in[96]) {
  uint64_t a[6]; uint64_t b[6];
  p384_fe_from_bytes(t, in);
  p384_nonzero(t, t);
  p384_total_begin(s, & in [ 48 ]);
  p384_fe_sqr(tt, t);
  p384_fe_sqr(t4, tt);
  p384_fe_sqr(a, t4);
  p384_fe_mul_small(a, a, 27);
  p384_fe_mul_small(b, t4, 18);
  p384_fe_sub(f, b, a);
  p384_fe_mul(a, B, tt);
  p384_fe_mul_small(a, a, 4);
  p384_fe_sub(f, f, a);
  p384_fe_add(f, f, ONE);
}
FASTP_STATIC void p384_sixth_root(uint64_t p[18], const uint8_t in[96]) {
  uint64_t s[24];
  uint64_t t[6]; uint64_t tt[6]; uint64_t t4[6]; uint64_t f[6]; uint64_t aa[6]; uint64_t k[6]; uint64_t l[6]; uint64_t c[6]; uint64_t z[6]; uint64_t zz[6]; uint64_t z3[6]; uint64_t r[6]; uint64_t tk[6]; uint64_t w[6]; uint64_t g[6]; uint64_t a[6]; uint64_t b[6];
  uint64_t p1[18]; uint64_t p2[18];
  p384_sixth_begin(t, tt, t4, f, s, in);
  p384_fe_mul(aa, t, f);
  p384_fe_add(aa, aa, aa);
  p384_fe_mul(k, aa, & s [ 18 ]);
  p384_fe_mul(l, aa, k);
  p384_fe_sqr(a, k);
  p384_fe_mul(c, a, l);
  p384_pow_p1d12(z, c);
  p384_fe_sqr(zz, z);
  p384_fe_mul(z3, zz, z);
  uint64_t sq = p384_is_root(z3, c);
  uint64_t other = p384_mask_not(sq);
  p384_fe_cneg(r, zz, other);
  p384_fe_mul(tk, t, k);
  p384_fe_mul(a, tt, tk);
  p384_triple(w, a);
  p384_fe_add(a, r, w);
  p384_fe_add(& p1 [ 0 ], a, w);
  p384_fe_mul(b, t, a);
  p384_triple(b, b);
  p384_fe_sub(& p1 [ 6 ], b, k);
  p384_fe_add(& p1 [ 12 ], tk, tk);
  p384_fe_neg(a, & s [ 0 ]);
  p384_fe_cmov(a, a, ONE, sq);
  p384_fe_mul(g, l, a);
  p384_other_numerator(a, & s [ 6 ]);
  p384_fe_cmov(a, a, & s [ 12 ], sq);
  p384_fe_mul(& p2 [ 0 ], g, a);
  uint64_t odd = p384_fe_is_odd(& s [ 0 ]);
  uint64_t flip = p384_mask_and(sq, odd);
  p384_fe_cneg(& p2 [ 6 ], z3, flip);
  p384_fe_cmov(a, & s [ 6 ], ONE, sq);
  p384_fe_mul(& p2 [ 12 ], g, a);
  p384_point_add(p, p1, p2);
}
FASTP_STATIC void p384_sixth_root_inverse_in_power(uint64_t px[6], uint64_t py[6], const uint8_t in[96]) {
  uint64_t s[24];
  uint64_t t[6]; uint64_t tt[6]; uint64_t t4[6]; uint64_t f[6]; uint64_t u1[6]; uint64_t n[6]; uint64_t tt3[6]; uint64_t tt4[6]; uint64_t ap[6]; uint64_t am[6]; uint64_t app[6]; uint64_t amm[6]; uint64_t mp[6]; uint64_t mm[6]; uint64_t mpm[6]; uint64_t m[6]; uint64_t tm[6]; uint64_t fm[6]; uint64_t bb[6]; uint64_t k[6]; uint64_t kk[6]; uint64_t l[6]; uint64_t c[6]; uint64_t power[6]; uint64_t g[6]; uint64_t z[6]; uint64_t zz[6]; uint64_t j[6];
  uint64_t ik[6]; uint64_t i[6]; uint64_t xi[6]; uint64_t im[6]; uint64_t iu[6]; uint64_t iuu[6]; uint64_t x1[6]; uint64_t y1[6]; uint64_t x2[6]; uint64_t y2[6]; uint64_t d[6]; uint64_t dx[6]; uint64_t slope[6]; uint64_t a[6]; uint64_t b[6];
  p384_sixth_begin(t, tt, t4, f, s, in);
  p384_nonzero(u1, & s [ 0 ]);
  p384_other_numerator(n, & s [ 6 ]);
  p384_triple(tt3, tt);
  p384_fe_mul_small(tt4, tt, 4);
  p384_fe_sub(ap, & s [ 12 ], tt3);
  p384_fe_mul(a, tt3, & s [ 6 ]);
  p384_fe_sub(am, n, a);
  p384_fe_sqr(app, ap);
  p384_fe_sqr(amm, am);
  p384_fe_mul(a, app, ap);
  p384_fe_mul(mp, tt4, a);
  p384_fe_carry(f, f);
  p384_fe_sub(mp, mp, f);
  p384_fe_mul(a, amm, am);
  p384_fe_mul(mm, tt4, a);
  p384_fe_sqr(a, & s [ 6 ]);
  p384_fe_mul(b, a, & s [ 6 ]);
  p384_fe_mul(a, f, b);
  p384_fe_sub(mm, mm, a);
  p384_fe_mul(mpm, mp, mm);
  p384_fe_mul(m, mpm, u1);
  p384_fe_sqr(a, m);
  p384_fe_mul(fm, f, a);
  p384_fe_mul(tm, t, m);
  p384_fe_add(tm, tm, tm);
  p384_fe_mul(bb, fm, tm);
  p384_fe_mul(k, bb, & s [ 18 ]);
  p384_fe_mul(l, bb, k);
  p384_fe_sqr(kk, k);
  p384_fe_mul(c, kk, l);
  p384_pow_m11d12(power, c);
  p384_fe_mul(g, kk, power);
  p384_fe_mul(z, g, l);
  p384_fe_sqr(zz, z);
  p384_fe_mul(j, zz, g);
  uint64_t sq = p384_is_root(j, & s [ 18 ]);
  uint64_t other = p384_mask_not(sq);
  p384_fe_mul(a, power, zz);
  p384_fe_sqr(b, a);
  p384_fe_mul(a, k, l);
  p384_fe_mul(ik, a, b);
  p384_fe_cneg(a, ik, other);
  p384_fe_mul(b, & s [ 18 ], a);
  p384_fe_mul(i, fm, b);
  p384_fe_mul(a, zz, ik);
  p384_fe_mul(xi, a, i);
  p384_fe_mul(im, t, i);
  p384_fe_add(im, im, im);
  p384_fe_mul(iu, mpm, im);
  p384_fe_sqr(iuu, iu);
  p384_fe_add(x1, xi, tt3);
  p384_fe_carry(x1, x1);
  p384_fe_mul(a, t, x1);
  p384_triple(y1, a);
  p384_fe_mul_small(a, t4, 9);
  p384_fe_add(a, a, ONE);
  p384_fe_mul(b, m, i);
  p384_fe_mul(c, a, b);
  p384_fe_sub(y1, y1, c);
  p384_fe_carry(y1, y1);
  p384_fe_mul(a, n, iuu);
  p384_fe_cmov(x2, a, & s [ 12 ], sq);
  p384_fe_carry(x2, x2);
  uint64_t odd = p384_fe_is_odd(& s [ 0 ]);
  uint64_t flip = p384_mask_or(other, odd);
  p384_fe_mul(a, iuu, iu);
  p384_fe_cmov(a, a, ONE, sq);
  p384_fe_mul(y2, j, a);
  p384_fe_cneg(y2, y2, flip);
  p384_fe_cmov(d, & s [ 6 ], ONE, sq);
  p384_fe_mul(dx, d, xi);
  p384_fe_cmov(a, am, ap, sq);
  p384_fe_add(a, a, dx);
  p384_fe_mul(b, dx, a);
  p384_fe_cmov(a, amm, app, sq);
  p384_fe_add(a, a, b);
  p384_fe_cmov(b, mp, mm, sq);
  p384_fe_mul(c, d, b);
  p384_fe_mul(b, a, c);
  p384_fe_mul(a, u1, im);
  p384_fe_mul(c, tt4, a);
  p384_fe_mul(a, b, c);
  p384_fe_sub(b, y2, y1);
  p384_fe_mul(slope, a, b);
  p384_fe_sqr(a, slope);
  p384_fe_sub(a, a, x1);
  p384_fe_sub(a, a, x2);
  p384_fe_carry(a, a);
  p384_fe_sub(b, x1, a);
  p384_fe_mul(c, slope, b);
  p384_fe_sub(c, c, y1);
  uint64_t none = p384_fe_is_zero(mpm);
  p384_fe_cmov(px, a, ZERO, none);
  p384_fe_cmov(py, c, ZERO, none);
}
FASTP_STATIC void p384_put_words(uint64_t out[6], const uint64_t a[6]) {
  for ( size_t i = 0 ; i < 6 ; i ++ ) { out [ i ] = ld ( a , i ); }
}
FASTP_STATIC void p384_put_point(uint64_t out[18], const uint64_t p[18]) {
  p384_put_words(out, & p [ 0 ]);
  p384_put_words(& out [ 6 ], & p [ 6 ]);
  p384_put_words(& out [ 12 ], & p [ 12 ]);
}
FASTP_STATIC void p384_put_affine(uint8_t out[96], const uint64_t x[6], const uint64_t y[6]) {
  p384_fe_to_bytes(out, x);
  p384_fe_to_bytes(& out [ 48 ], y);
}
FASTP_PUBLIC void p384_derive_a_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_derive_a(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_derive_a_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_derive_a(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_derive_a_serial_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_derive_a_serial(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_derive_a_serial_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_derive_a_serial(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_derive_b_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_derive_b(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_derive_b_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_derive_b(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_derive_b_x2_projective(uint64_t out[36], const uint8_t in[192]) {
  uint64_t p[18]; uint64_t q[18];
  p384_derive_b_x2(p, q, in);
  p384_put_point(out, p);
  p384_put_point(& out [ 18 ], q);
}
FASTP_PUBLIC void p384_derive_b_x2_affine(uint8_t out[192], const uint8_t in[192]) {
  uint64_t p[18]; uint64_t q[18];
  uint64_t x1[6]; uint64_t y1[6]; uint64_t x2[6]; uint64_t y2[6];
  p384_derive_b_x2(p, q, in);
  p384_point_to_affine2(x1, y1, x2, y2, p, q);
  p384_put_affine(out, x1, y1);
  p384_put_affine(& out [ 96 ], x2, y2);
}
FASTP_PUBLIC void p384_derive_c_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t x[6]; uint64_t y[6];
  p384_derive_c(x, y, in);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_derive_ac_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t x[6]; uint64_t y[6];
  p384_derive_ac(x, y, in);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_derive_c_gcd_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t x[6]; uint64_t y[6];
  p384_derive_c_gcd(x, y, in);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_derive_d_x_only(uint64_t out[12], const uint8_t in[96]) {
  uint64_t x[6]; uint64_t z[6];
  p384_derive_d(x, z, in);
  p384_put_words(out, x);
  p384_put_words(& out [ 6 ], z);
}
FASTP_PUBLIC void p384_fourth_root_written_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_fourth_root_written(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_fourth_root_written_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_fourth_root_written(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_fourth_root_shared_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_fourth_root_shared(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_fourth_root_shared_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_fourth_root_shared(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_fourth_root_forward_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_fourth_root_forward(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_fourth_root_forward_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_fourth_root_forward(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_fourth_root_forward_x2_projective(uint64_t out[36], const uint8_t in[192]) {
  uint64_t p[18]; uint64_t q[18];
  p384_fourth_root_forward_x2(p, q, in);
  p384_put_point(out, p);
  p384_put_point(& out [ 18 ], q);
}
FASTP_PUBLIC void p384_fourth_root_forward_x2_affine(uint8_t out[192], const uint8_t in[192]) {
  uint64_t p[18]; uint64_t q[18];
  uint64_t x1[6]; uint64_t y1[6]; uint64_t x2[6]; uint64_t y2[6];
  p384_fourth_root_forward_x2(p, q, in);
  p384_point_to_affine2(x1, y1, x2, y2, p, q);
  p384_put_affine(out, x1, y1);
  p384_put_affine(& out [ 96 ], x2, y2);
}
FASTP_PUBLIC void p384_fourth_root_inverse_in_power_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t x[6]; uint64_t y[6];
  p384_fourth_root_inverse_in_power(x, y, in);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_sswu_hash_projective(uint64_t out[18], const uint8_t in[144]) {
  uint64_t p[18];
  p384_sswu_hash(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_sswu_hash_affine(uint8_t out[96], const uint8_t in[144]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_sswu_hash(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_sswu_hash_serial_projective(uint64_t out[18], const uint8_t in[144]) {
  uint64_t p[18];
  p384_sswu_hash_serial(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_sswu_hash_serial_affine(uint8_t out[96], const uint8_t in[144]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_sswu_hash_serial(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_sswu_hash_forward_affine(uint8_t out[96], const uint8_t in[144]) {
  uint64_t x[6]; uint64_t y[6];
  p384_sswu_hash_forward(x, y, in);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_sswu_hash_inverse_in_power_affine(uint8_t out[96], const uint8_t in[144]) {
  uint64_t x[6]; uint64_t y[6];
  p384_sswu_hash_inverse_in_power(x, y, in);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_sswu_encode_projective(uint64_t out[18], const uint8_t in[72]) {
  uint64_t p[18];
  p384_sswu_encode(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_sswu_encode_affine(uint8_t out[96], const uint8_t in[72]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_sswu_encode(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_sswu_encode_inverse_in_power_affine(uint8_t out[96], const uint8_t in[72]) {
  uint64_t x[6]; uint64_t y[6];
  p384_sswu_encode_inverse_in_power(x, y, in);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_total_branch_projective(uint64_t out[18], const uint8_t in[48]) {
  uint64_t p[18];
  p384_total_branch(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_total_branch_affine(uint8_t out[96], const uint8_t in[48]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_total_branch(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_total_twice_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_total_twice(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_total_twice_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_total_twice(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_total_twice_serial_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_total_twice_serial(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_total_twice_serial_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_total_twice_serial(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_two_symbols_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_two_symbols(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_two_symbols_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_two_symbols(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_sixth_root_projective(uint64_t out[18], const uint8_t in[96]) {
  uint64_t p[18];
  p384_sixth_root(p, in);
  p384_put_point(out, p);
}
FASTP_PUBLIC void p384_sixth_root_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t p[18];
  uint64_t x[6]; uint64_t y[6];
  p384_sixth_root(p, in);
  p384_point_to_affine(x, y, p);
  p384_put_affine(out, x, y);
}
FASTP_PUBLIC void p384_sixth_root_inverse_in_power_affine(uint8_t out[96], const uint8_t in[96]) {
  uint64_t x[6]; uint64_t y[6];
  p384_sixth_root_inverse_in_power(x, y, in);
  p384_put_affine(out, x, y);
}
