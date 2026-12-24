/* Written by flatten.py. */
FASTP_STATIC void fastp521_fe_mul_portable(uint64_t r[restrict 9], const uint64_t a[9], const uint64_t b[9]) { for (size_t i = 0; i < 9; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp521_fe_sqr_portable(uint64_t r[restrict 9], const uint64_t a[9]) { for (size_t i = 0; i < 9; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void p521_run_sqr(uint64_t r[restrict 9], const uint64_t a[9], uint64_t n) { for (size_t i = 0; i < 9; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp521_fe_add_portable(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]) { for (size_t i = 0; i < 9; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp521_fe_sub_portable(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]) { for (size_t i = 0; i < 9; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC uint64_t fastp521_fe_is_zero_portable(const uint64_t a[9]) { return (uint64_t)0; }
FASTP_STATIC void fastp521_fe_to_words_portable(uint64_t w[9], const uint64_t a[9]) { for (size_t i = 0; i < 9; i++) { w[i] = (uint64_t)0; } }
FASTP_STATIC uint64_t p521_is_square(const uint64_t x[9]) { return (uint64_t)0; }
FASTP_STATIC void p521_is_square2(uint64_t out[restrict 2], const uint64_t x[9], const uint64_t y[9]) { for (size_t i = 0; i < 2; i++) { out[i] = (uint64_t)0; } }
FASTP_STATIC uint64_t p521_invert_is_square(uint64_t inv[9], const uint64_t x[9]) { for (size_t i = 0; i < 9; i++) { inv[i] = (uint64_t)0; } return (uint64_t)0; }
FASTP_STATIC void fastp521_fe_from_words_portable(uint64_t r[9], const uint64_t w[9]) { for (size_t i = 0; i < 9; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp521_words_from_bytes_portable(uint64_t w[restrict 9], const uint8_t b[66]) { for (size_t i = 0; i < 9; i++) { w[i] = (uint64_t)0; } }
FASTP_STATIC void fastp521_words_to_bytes_portable(uint8_t b[restrict 66], const uint64_t w[9], uint64_t mask) { for (size_t i = 0; i < 66; i++) { b[i] = (uint8_t)0; } }
FASTP_STATIC void p521_pair_load(uint64_t r[restrict 18], const uint64_t a[9], const uint64_t b[9]) { for (size_t i = 0; i < 18; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void p521_pair_store(uint64_t a[restrict 9], uint64_t b[restrict 9], const uint64_t x[18]) { for (size_t i = 0; i < 9; i++) { a[i] = (uint64_t)0; } for (size_t i = 0; i < 9; i++) { b[i] = (uint64_t)0; } }
FASTP_STATIC void p521_pair_mul(uint64_t r[restrict 18], const uint64_t x[18], const uint64_t y[18]) { for (size_t i = 0; i < 18; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void p521_pair_run_sqr(uint64_t r[restrict 18], const uint64_t x[18], uint64_t n) { for (size_t i = 0; i < 18; i++) { r[i] = (uint64_t)0; } }
static const uint64_t ZERO[9] = {0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,};
static const uint64_t ONE[9] = {0x1,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,};
static const uint64_t THREE[9] = {0x3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,};
static const uint64_t B[9] = {0x3451fd46b503f00,0xf7e20f4b0d3c7b,0xbd3bb1bf07357,0x147b1fa4dec594b,0x18ef109e1561939,0x26cc57cee2d2264,0x540eea2da725b9,0x2687e4a688682da,0x51953eb9618e1c,};
static const uint64_t ETA[9] = {0x38021d0996f8a14,0x1a869ae00a71ce6,0x39e23fff77c3657,0x14558070a4bc8ac,0x32db008ce4b75e9,0x1c536cbfa4924e,0x2371806c693e6d8,0x25368815481ebcb,0x11c11923d7e4f8f,};
static const uint64_t X0[9] = {0x1e27f01e8f05a75,0x3a7bc30a5330fca,0x36d7dd923a1e7f,0x12cf9a1d0484f,0x330a080898551a8,0x32839081744480a,0x10e7b71b3899f70,0x20a8ae48a024b87,0x19ac1d63df19f46,};
static const uint64_t X1[9] = {0x162a0d2825fe48a,0x15025dea5da2cb1,0x3d4fbdd89b654d7,0x1468500ac1c10fb,0x25e508957d0c791,0x3448c74d6e8da59,0x34593787a1d8648,0x5df365de843752,0xb6d3687b6feed6,};
static const uint64_t SSWU_C1[9] = {0x4,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,};
static const uint64_t SSWU_C2[9] = {0x2,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,};
static const uint64_t FR_B[9] = {0x145c2a708f15a95,0x114a82bf0ebc50a,0x25651a4ecfeb447,0x31b4ed4dbd3b21b,0x213ec0d2c72cc4,0x89107513d91833,0x207013e2e78987a,0x2de0a8633608ae7,0xb1771a8f72cbd7,};
static const uint64_t FR_BINV[9] = {0x347c3d98263fab6,0x292563381c8612a,0x1a2da6d0eadff96,0x16e839c3fd1ba15,0x8e3804698f1265,0xe1e01bd6863282,0x253df157bcfec40,0x3e16f9879550eb0,0x63ffb50fc2ae89,};
static const uint64_t FR_K[9] = {0x1e5bf55bad6375,0x3e1d7948e1a31c3,0x3e9ed8a3c2200b8,0x63867c6e7fef83,0x3bd6b5332810005,0x2fc2b63db43b6cd,0x2eeeb077688e44f,0x1254e74af7f0993,0x148bfa5f420a349,};
static const uint64_t SQRT2[9] = {0x0,0x0,0x0,0x0,0x20000000,0x0,0x0,0x0,0x0,};
static const uint64_t FR_KP[9] = {0x35d4484429eaa27,0x1ee9954975e1947,0x5acad4ac3f391b,0xeddb684a024fe0,0x1bf92d90d511d48,0x34f2c8f44fae7e,0x32e711732b9e47e,0x2f66181b561a428,0x1ffc915893b210f,};
static const uint64_t FR_KM[9] = {0x113eb9f9bf92d90,0xae791f834f2c8f,0x158690a32e71173,0x24ec843ef66181b,0x53d544fffc9158,0x2ebc328faea2422,0x187e7236f74caa4,0x14049fc02d656a5,0x1aa23a9076edb42,};
static const uint64_t FA_H0[9] = {0x2ed5928da5e3f61,0x2de69071c3e2f1d,0x1a5c1c9cf144f3,0x1191555ece45767,0x330466241c32a29,0x2a45a1219dd02e1,0x916bbf99b97b51,0x3f56b79a4e92e1e,0x19b0dec9284c5da,};
static const uint64_t FA_H1[9] = {0xd7127d2eeaac2a,0xd6f694f51b4104,0xc9249a81ea40ba,0x111914133b49a1d,0x1f21a56bc6ca097,0x2e56a90136d9b93,0x381741d38afc092,0x65a362204c7b44,0x115a5f121f55e7a,};
static const uint64_t FA_H2[9] = {0x328ed82d11553d2,0x329096b0ae4befb,0x336db657e15bf45,0x2ee6ebecc4b65e2,0x20de5a943935f68,0x11a956fec92646c,0x7e8be2c7503f6d,0x39a5c9ddfb384bb,0xea5a0ede0aa185,};
static const uint64_t FA_ETA3[9] = {0x2270d03d8513e23,0x584b8f3930f8be,0x96a9dfd7e4b40c,0x4110f5d20d7edc,0x3c4a91022ebfb68,0x39f64f93c09e898,0x35109af93b3a7ce,0x326d6a6fcf2ae8f,0x1ab5eff996e6436,};
static const uint64_t FA_X0[9] = {0x3b84f2b9b071bf0,0x10dadce58f6ea53,0x3bcf3cc7f5c9517,0x3a4cf94eec3cca0,0x204a1e316867522,0x5e31cff9862179,0x2a2ea0ed1abfcf,0x288c989f53bd6e9,0x1a3735a4a038b2c,};
static const uint64_t FA_X1[9] = {0x1a3fbea5126ab3f,0x2e671e83cebc3c4,0x3071c70dd32d4f9,0x21f9a5940f9c8b5,0x4d62044478ab03,0x37d8998fe6978f0,0x115886994e79a5d,0x1f6d92b4bde6b3a,0x1680a48fe47ba69,};
static const uint64_t FA_ETA[9] = {0x347f7d4a24d5682,0x1cce3d079d78788,0x20e38e1ba65a9f3,0x3f34b281f3916b,0x9ac40888f15607,0x2fb1331fcd2f1e0,0x22b10d329cf34bb,0x3edb25697bcd674,0xd01491fc8f74d2,};
static const uint64_t FA_W2[9] = {0x27adf72675a12a0,0xb3c9343b4f46e2,0x27df7ddaa3db8ba,0x1188a6349d7ddc0,0x2adc1420f044e17,0x3ecbdffbaec0fb,0x1c1f15f3672a8a,0x1b0865bf8d28f46,0x1c24ce6dc025cc8,};
static const uint64_t FA_W3[9] = {0xa02bcdb9d8fa43,0x27d44ad159686f4,0x30ab5e718a4d8f7,0x3742c8a0a43902f,0x1708e0714744164,0x1c238a04f3ad3a0,0x18c04407f3b86e8,0x1bf933841d1049b,0x179c883e60167b8,};
static const uint64_t FA_MP[9] = {0x22d14c7d28d1e63,0x270ae0af4bef0b3,0x118afab3bf4e90d,0x2171ec4a0fa6c06,0x1c45074f6f0d7b1,0xfcf1bbe8ec85ef,0x287787aa0f3b0a5,0x26f288e69f49e4,0x13ad4f9f13c7f9b,};
static const uint64_t FA_MM[9] = {0x3b1ff57b8927900,0x192502b65cd86de,0x3f3989862b227aa,0x116665bab9ebbc0,0x38c021ebf83ef55,0x2d854950a97db5d,0x3a02da0d9453ec2,0x1596e7fff4a404f,0x7dd4a32e5b88e9,};
static const uint64_t FA_IP[9] = {0x1cc1e4781ffc691,0x2af3476c1a68713,0x189d7125039e1b3,0x3190a960b870b5c,0x1a129f0101a67df,0x3b5516cafa7306c,0x202a84d4836f372,0x7152b6a1471d49,0x1084b0a5afd879e,};
static const uint64_t FA_IM[9] = {0x138065edef3e096,0x2d56b8858322cdd,0x95cbb681ff80e7,0x153d52ec2b9a7d4,0x103a36f4d0ef8f7,0x3355c3a15b9267d,0x34d6b95ed61d820,0x2aa3c59660a074f,0x18940bcd2606669,};
static const uint64_t SW_A[9] = {0x16b10b76393e0e2,0x279eee4e7dd4c,0x1e84011819eaaa8,0x18dadf32fe24bec,0x24f289ca27ef58c,0x1f028ce42facd58,0xdda15bb360ef49,0x13e57d7516c28fc,0x97f5435708aa54,};
static const uint64_t SW_B[9] = {0xdfea35c6b0a80d,0x1b16e1e86e25531,0x302330bad5af8f9,0x14505c612ea3840,0x2eabf4b2247273,0x300c78f9ed1ea63,0x3573878be85d98e,0x4a4676fe916498,0x1e2e6115829ee78,};
static const uint64_t SW_A4[9] = {0x1ac42dd8e4f8389,0x9e7bb939f7531,0x3a10046067aaaa0,0x236b7ccbf892fb1,0x13ca27289fbd631,0x3c0a3390beb3562,0x376856ecd83bd25,0xf95f5d45b0a3f0,0x5fd50d5c22a951,};
static const uint64_t SW_X0[9] = {0x6efe0a62f2d2e0,0x2d30a1532f03c89,0x2946947db5a56dd,0x1dc3adea6f152e5,0x1d769fe39997c76,0x49f2df0a26ab4,0x20d62c3f46ccaac,0x363b9df771a0166,0x1aaf4d95e53579,};
static const uint64_t SW_X1[9] = {0x1b1b12c36698e6f,0x33777c3a468fb12,0x3812e533a872637,0x26b78833f9db3b,0x1b58a7ce30138f0,0x3609eb8547e7927,0x18357ce3fe7c16d,0x3949c8e698c0630,0xbadb6172d6baed,};
static const uint64_t SW_X2[9] = {0x2acaedfa0a8a34c,0xdb75307e5402d3,0x1db4b2139a8eec4,0x28e24289e4ac6d4,0x377efce4e004109,0x196b8cc1ab7ea94,0x30e8436b575efd,0xd90a1ae11117d9,0x829749c90d8998,};
static const uint64_t SW_Y0[9] = {0x18b6583cf1eaf79,0x1ff48a38c704745,0xd69301bc3ba78b,0x1d2286ca73117a7,0x3180d7fa88fc8ec,0x1d2e47da15be8bb,0x30ed2ee34cd85bb,0xf016ec3d6db095,0x73aedd228d0a79,};
static const uint64_t SW_Y1[9] = {0xfad8a8932709c4,0x283e599a558fccc,0x258c7e6bdb8ae,0x237f6e0bcb3ce7b,0x2ee25bd19530b8d,0x127ada67215343c,0x22caa5aad9bbdc,0x38478c2a7fc15e6,0x1e23a240588c4d0,};
static const uint64_t SW_K0[9] = {0x287f59f8d133701,0x23e6bf3de078655,0x36ce4e8d26536f6,0x45942dec2ed63c,0x256016a201627ba,0x2a53b96d24d6cb8,0x17c717140c687be,0x2a944bab2bea708,0x83472d990713ad,};
static const uint64_t SW_K1[9] = {0x37bc8b66531fd8a,0x3e35617795f9b71,0x143721db5772187,0x2206d1f360b01aa,0x9f8f9c918f9933,0x276e09b2ba3c794,0x2e38f2b3676749c,0x2a664702ae36b84,0xc7e0b709c7edf0,};
static const uint64_t SW_M0[9] = {0x24440c38834b205,0x14481bb2bca307f,0x9967b2b6060d6a,0x1792165b22d6ff,0x39db65292e96ed9,0x38a1fdff68675df,0x2a12cdb829b9c5a,0x8738e5a7793188,0x208c2dc24d84c9,};
static const uint64_t SW_M1[9] = {0x11569be471d94d7,0xcd4b962dc7f90f,0x2c80cd04d1fbbbb,0x382bc63d6607595,0x143081f53b2fde8,0x633b5c73cbc2ab,0x2c5378bd79c975,0x10c77f7dd15a1cc,0xeb310d77ce8877,};
static const uint64_t SW_N0[9] = {0x6f338393843a90,0x1d7f49f2849bbac,0x22974dbd6af67fa,0x23ad66bd3f055b1,0xb9042a357e85bd,0x16bb6659187d214,0x107462836e04a1b,0x220f6dcc94936df,0x4690b6bece6925,};
static const uint64_t SW_N1[9] = {0xfcbefe42e3f8c9,0xa0d9b1e7ace4ae,0x2cd6c5d879954ca,0x384d961a14d4965,0x1d3244a344df948,0xfd22a0a17074be,0x3a0394794f54da4,0x1c39997680cf214,0xad83a9cc158200,};
FASTP_STATIC uint64_t p521_mask_not(uint64_t a) {
  return hide ( ~ a );
}
FASTP_STATIC uint64_t p521_mask_and(uint64_t a, uint64_t b) {
  return hide ( a & b );
}
FASTP_STATIC uint64_t p521_mask_or(uint64_t a, uint64_t b) {
  return hide ( a | b );
}
FASTP_STATIC uint64_t p521_mask_xor(uint64_t a, uint64_t b) {
  return hide ( a ^ b );
}
FASTP_STATIC uint64_t p521_mask_select(uint64_t u, uint64_t v, uint64_t c) {
  return hide ( choose ( c , v , u ) );
}
FASTP_STATIC void p521_fe_mul(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]) {
  fastp521_fe_mul_portable(r, a, b);
}
FASTP_STATIC void p521_fe_sqr(uint64_t r[9], const uint64_t a[9]) {
  fastp521_fe_sqr_portable(r, a);
}
FASTP_STATIC void p521_fe_sqrn(uint64_t r[9], const uint64_t a[9], uint64_t n) {
  p521_run_sqr(r, a, n);
}
FASTP_STATIC void p521_fe_chain_mul(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]) {
  p521_fe_mul(r, a, b);
}
FASTP_STATIC void p521_fe_add(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]) {
  fastp521_fe_add_portable(r, a, b);
}
FASTP_STATIC void p521_fe_sub(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]) {
  fastp521_fe_sub_portable(r, a, b);
}
FASTP_STATIC void p521_fe_neg(uint64_t r[9], const uint64_t a[9]) {
  fastp521_fe_sub_portable(r, ZERO, a);
}
FASTP_STATIC void p521_fe_cmov(uint64_t r[9], const uint64_t u[9], const uint64_t v[9], uint64_t c) {
  for ( size_t i = 0 ; i < 9 ; i ++ ) { r [ i ] = choose ( c , ld ( v , i ) , ld ( u , i ) ); }
}
FASTP_STATIC void p521_fe_cneg(uint64_t r[9], const uint64_t a[9], uint64_t c) {
  uint64_t n[9];
  p521_fe_neg(n, a);
  p521_fe_cmov(r, a, n, c);
}
FASTP_STATIC void p521_fe_carry(uint64_t r[9], const uint64_t a[9]) {
  uint64_t top = ld ( a , 8 );
  uint64_t c = top >> 57;
  for ( size_t i = 0 ; i < 8 ; i ++ ) { uint64_t x = ld ( a , i ); r [ i ] = ( x & 0x3ffffffffffffff ) + c; c = x >> 58; }
  r [ 8 ] = ( top & 0x1ffffffffffffff ) + c;
}
FASTP_STATIC void p521_fe_mul_small(uint64_t r[9], const uint64_t a[9], uint64_t k) {
  u128 top = mulw ( ld ( a , 8 ) , k );
  uint64_t c = ( uint64_t ) ( top >> 57 );
  for ( size_t i = 0 ; i < 8 ; i ++ ) { u128 x = mulw ( ld ( a , i ) , k ); r [ i ] = ( ( uint64_t ) x & 0x3ffffffffffffff ) + c; c = ( uint64_t ) ( x >> 58 ); }
  r [ 8 ] = ( ( uint64_t ) top & 0x1ffffffffffffff ) + c;
}
FASTP_STATIC uint64_t p521_fe_is_zero(const uint64_t a[9]) {
  uint64_t m = fastp521_fe_is_zero_portable(a);
  return hide ( m );
}
FASTP_STATIC uint64_t p521_fe_equal(const uint64_t a[9], const uint64_t b[9]) {
  uint64_t d[9];
  p521_fe_sub(d, a, b);
  uint64_t m = p521_fe_is_zero(d);
  return m;
}
FASTP_STATIC uint64_t p521_fe_is_odd(const uint64_t a[9]) {
  uint64_t w [ 9 ];
  fastp521_fe_to_words_portable(w, a);
  return hide ( 0 - ( ld ( w , 0 ) & 1 ) );
}
FASTP_STATIC uint64_t p521_fe_is_square(const uint64_t a[9]) {
  uint64_t w [ 9 ];
  fastp521_fe_to_words_portable(w, a);
  uint64_t m = p521_is_square(w);
  return hide ( m );
}
FASTP_STATIC void p521_fe_is_square2(uint64_t m[2], const uint64_t a[9], const uint64_t b[9]) {
  uint64_t w [ 9 ];
  uint64_t x [ 9 ];
  fastp521_fe_to_words_portable(w, a);
  fastp521_fe_to_words_portable(x, b);
  p521_is_square2(m, w, x);
}
FASTP_STATIC void p521_fe_inv(uint64_t r[9], const uint64_t a[9]) {
  uint64_t w [ 9 ];
  uint64_t i [ 9 ];
  fastp521_fe_to_words_portable(w, a);
  p521_invert_is_square(i, w);
  fastp521_fe_from_words_portable(r, i);
}
FASTP_STATIC uint64_t p521_fe_inv_is_square(uint64_t r[9], const uint64_t a[9]) {
  uint64_t w [ 9 ];
  uint64_t i [ 9 ];
  fastp521_fe_to_words_portable(w, a);
  uint64_t m = p521_invert_is_square(i, w);
  fastp521_fe_from_words_portable(r, i);
  return hide ( m );
}
FASTP_STATIC void p521_fe_from_bytes(uint64_t r[9], const uint8_t in[66]) {
  uint64_t w [ 9 ];
  fastp521_words_from_bytes_portable(w, in);
  fastp521_fe_from_words_portable(r, w);
}
FASTP_STATIC void p521_fe_from_wide(uint64_t r[9], const uint8_t in[98]) {
  uint64_t lo[9];
  uint64_t hi[9];
  uint64_t w [ 9 ];
  fastp521_words_from_bytes_portable(w, in);
  p521_fe_from_bytes(lo, & in [ 32 ]);
  uint64_t t [ 9 ] = { 0 };
  for ( size_t i = 0 ; i < 4 ; i ++ ) { t [ i ] = shrd ( ld ( w , i + 4 ) , ld ( w , i + 5 ) , 9 ); }
  t [ 4 ] = ld ( w , 8 ) >> 9;
  fastp521_fe_from_words_portable(hi, t);
  p521_fe_add(r, lo, hi);
  p521_fe_carry(r, r);
}
FASTP_STATIC uint64_t p521_top_bit(const uint8_t in[66]) {
  return hide ( 0 - ( ( uint64_t ) in [ 0 ] >> 7 ) );
}
FASTP_STATIC void p521_fe_to_bytes(uint8_t out[66], const uint64_t a[9]) {
  uint64_t w [ 9 ];
  fastp521_fe_to_words_portable(w, a);
  fastp521_words_to_bytes_portable(out, w, 0xffffffffffffffff);
}
FASTP_STATIC void p521_fe2_load(uint64_t r[18], const uint64_t a[9], const uint64_t b[9]) {
  p521_pair_load(r, a, b);
}
FASTP_STATIC void p521_fe2_store(uint64_t a[9], uint64_t b[9], const uint64_t x[18]) {
  p521_pair_store(a, b, x);
}
FASTP_STATIC void p521_fe2_mul(uint64_t r[18], const uint64_t x[18], const uint64_t y[18]) {
  p521_pair_mul(r, x, y);
}
FASTP_STATIC void p521_fe2_sqrn(uint64_t r[18], const uint64_t x[18], uint64_t n) {
  p521_pair_run_sqr(r, x, n);
}
FASTP_STATIC void p521_chain2_step(uint64_t r[18], const uint64_t a[18], uint64_t n, const uint64_t b[18]) {
  uint64_t t[18];
  p521_fe2_sqrn(t, a, n);
  p521_fe2_mul(r, t, b);
}
FASTP_STATIC void p521_chain2_p1d4(uint64_t r[18], const uint64_t a[18]) {
  p521_fe2_sqrn(r, a, 519);
}
FASTP_STATIC void p521_chain2_p1d8(uint64_t r[18], const uint64_t a[18]) {
  p521_fe2_sqrn(r, a, 518);
}
FASTP_STATIC void p521_chain2_ones512(uint64_t r[18], const uint64_t x8[18]) {
  uint64_t x16[18]; uint64_t x32[18]; uint64_t x64[18]; uint64_t x128[18]; uint64_t x256[18];
  p521_chain2_step(x16, x8, 8, x8);
  p521_chain2_step(x32, x16, 16, x16);
  p521_chain2_step(x64, x32, 32, x32);
  p521_chain2_step(x128, x64, 64, x64);
  p521_chain2_step(x256, x128, 128, x128);
  p521_chain2_step(r, x256, 256, x256);
}
FASTP_STATIC void p521_chain2_m3d4(uint64_t r[18], const uint64_t a[18]) {
  uint64_t x2[18]; uint64_t x3[18]; uint64_t x6[18]; uint64_t x7[18]; uint64_t x8[18]; uint64_t x512[18];
  p521_chain2_step(x2, a, 1, a);
  p521_chain2_step(x3, x2, 1, a);
  p521_chain2_step(x6, x3, 3, x3);
  p521_chain2_step(x7, x6, 1, a);
  p521_chain2_step(x8, x7, 1, a);
  p521_chain2_ones512(x512, x8);
  p521_chain2_step(r, x512, 7, x7);
}
FASTP_STATIC void p521_chain2_m7d8(uint64_t r[18], const uint64_t a[18]) {
  uint64_t x2[18]; uint64_t x4[18]; uint64_t x6[18]; uint64_t x8[18]; uint64_t x512[18];
  p521_chain2_step(x2, a, 1, a);
  p521_chain2_step(x4, x2, 2, x2);
  p521_chain2_step(x6, x4, 2, x2);
  p521_chain2_step(x8, x6, 2, x2);
  p521_chain2_ones512(x512, x8);
  p521_chain2_step(r, x512, 6, x6);
}
FASTP_STATIC void p521_chain_step(uint64_t r[9], const uint64_t a[9], uint64_t n, const uint64_t b[9]) {
  uint64_t t[9];
  p521_fe_sqrn(t, a, n);
  p521_fe_chain_mul(r, t, b);
}
FASTP_STATIC void p521_chain_p1d4(uint64_t r[9], const uint64_t a[9]) {
  p521_fe_sqrn(r, a, 519);
}
FASTP_STATIC void p521_chain_p1d8(uint64_t r[9], const uint64_t a[9]) {
  p521_fe_sqrn(r, a, 518);
}
FASTP_STATIC void p521_chain_ones512(uint64_t r[9], const uint64_t x8[9]) {
  uint64_t x16[9]; uint64_t x32[9]; uint64_t x64[9]; uint64_t x128[9]; uint64_t x256[9];
  p521_chain_step(x16, x8, 8, x8);
  p521_chain_step(x32, x16, 16, x16);
  p521_chain_step(x64, x32, 32, x32);
  p521_chain_step(x128, x64, 64, x64);
  p521_chain_step(x256, x128, 128, x128);
  p521_chain_step(r, x256, 256, x256);
}
FASTP_STATIC void p521_chain_m3d4(uint64_t r[9], const uint64_t a[9]) {
  uint64_t x2[9]; uint64_t x3[9]; uint64_t x6[9]; uint64_t x7[9]; uint64_t x8[9]; uint64_t x512[9];
  p521_chain_step(x2, a, 1, a);
  p521_chain_step(x3, x2, 1, a);
  p521_chain_step(x6, x3, 3, x3);
  p521_chain_step(x7, x6, 1, a);
  p521_chain_step(x8, x7, 1, a);
  p521_chain_ones512(x512, x8);
  p521_chain_step(r, x512, 7, x7);
}
FASTP_STATIC void p521_chain_m7d8(uint64_t r[9], const uint64_t a[9]) {
  uint64_t x2[9]; uint64_t x4[9]; uint64_t x6[9]; uint64_t x8[9]; uint64_t x512[9];
  p521_chain_step(x2, a, 1, a);
  p521_chain_step(x4, x2, 2, x2);
  p521_chain_step(x6, x4, 2, x2);
  p521_chain_step(x8, x6, 2, x2);
  p521_chain_ones512(x512, x8);
  p521_chain_step(r, x512, 6, x6);
}
FASTP_STATIC void p521_pow2_p1d4(uint64_t r[9], uint64_t s[9], const uint64_t a[9], const uint64_t b[9]) {
  uint64_t x[18]; uint64_t y[18];
  p521_fe2_load(x, a, b);
  p521_chain2_p1d4(y, x);
  p521_fe2_store(r, s, y);
  p521_fe_carry(r, r);
  p521_fe_carry(s, s);
}
FASTP_STATIC void p521_pow_p1d4(uint64_t r[9], const uint64_t a[9]) {
  uint64_t x[9];
  p521_fe_carry(x, a);
  p521_chain_p1d4(r, x);
  p521_fe_carry(r, r);
}
FASTP_STATIC void p521_pow2_m3d4(uint64_t r[9], uint64_t s[9], const uint64_t a[9], const uint64_t b[9]) {
  uint64_t x[18]; uint64_t y[18];
  p521_fe2_load(x, a, b);
  p521_chain2_m3d4(y, x);
  p521_fe2_store(r, s, y);
  p521_fe_carry(r, r);
  p521_fe_carry(s, s);
}
FASTP_STATIC void p521_pow_m3d4(uint64_t r[9], const uint64_t a[9]) {
  uint64_t x[9];
  p521_fe_carry(x, a);
  p521_chain_m3d4(r, x);
  p521_fe_carry(r, r);
}
FASTP_STATIC void p521_pow2_p1d8(uint64_t r[9], uint64_t s[9], const uint64_t a[9], const uint64_t b[9]) {
  uint64_t x[18]; uint64_t y[18];
  p521_fe2_load(x, a, b);
  p521_chain2_p1d8(y, x);
  p521_fe2_store(r, s, y);
  p521_fe_carry(r, r);
  p521_fe_carry(s, s);
}
FASTP_STATIC void p521_pow_p1d8(uint64_t r[9], const uint64_t a[9]) {
  uint64_t x[9];
  p521_fe_carry(x, a);
  p521_chain_p1d8(r, x);
  p521_fe_carry(r, r);
}
FASTP_STATIC void p521_pow2_m7d8(uint64_t r[9], uint64_t s[9], const uint64_t a[9], const uint64_t b[9]) {
  uint64_t x[18]; uint64_t y[18];
  p521_fe2_load(x, a, b);
  p521_chain2_m7d8(y, x);
  p521_fe2_store(r, s, y);
  p521_fe_carry(r, r);
  p521_fe_carry(s, s);
}
FASTP_STATIC void p521_pow_m7d8(uint64_t r[9], const uint64_t a[9]) {
  uint64_t x[9];
  p521_fe_carry(x, a);
  p521_chain_m7d8(r, x);
  p521_fe_carry(r, r);
}
FASTP_STATIC void p521_curve_rhs(uint64_t r[9], const uint64_t x[9]) {
  uint64_t xx[9]; uint64_t t[9];
  p521_fe_sqr(xx, x);
  p521_fe_sub(xx, xx, THREE);
  p521_fe_mul(t, xx, x);
  p521_fe_add(r, t, B);
}
FASTP_STATIC void p521_abscissa(uint64_t x[9], uint64_t gx[9], const uint64_t w[9]) {
  p521_fe_mul(x, ETA, w);
  p521_fe_add(x, x, X0);
  p521_curve_rhs(gx, x);
}
FASTP_STATIC void p521_other_numerator(uint64_t n[9], const uint64_t w[9]) {
  p521_fe_mul(n, X1, w);
  p521_fe_sub(n, n, ETA);
}
FASTP_STATIC uint64_t p521_is_root(const uint64_t y[9], const uint64_t a[9]) {
  uint64_t yy[9];
  p521_fe_sqr(yy, y);
  uint64_t sq = p521_fe_equal(a, yy);
  return sq;
}
FASTP_STATIC void p521_triple(uint64_t r[9], const uint64_t a[9]) {
  uint64_t t[9];
  p521_fe_add(t, a, a);
  p521_fe_add(t, t, a);
  p521_fe_carry(r, t);
}
FASTP_STATIC void p521_nonzero(uint64_t r[9], const uint64_t a[9]) {
  uint64_t z = p521_fe_is_zero(a);
  p521_fe_cmov(r, a, ONE, z);
}
FASTP_STATIC void p521_cross(uint64_t r[9], const uint64_t a1[9], const uint64_t b1[9], const uint64_t a2[9], const uint64_t b2[9], const uint64_t aa[9], const uint64_t bb[9]) {
  uint64_t s[9]; uint64_t t[9];
  p521_fe_add(s, a1, b1);
  p521_fe_add(t, a2, b2);
  p521_fe_mul(r, s, t);
  p521_fe_sub(r, r, aa);
  p521_fe_sub(r, r, bb);
}
FASTP_STATIC void p521_point_add(uint64_t r[27], const uint64_t p[27], const uint64_t q[27]) {
  uint64_t xx[9]; uint64_t yy[9]; uint64_t zz[9]; uint64_t xy[9]; uint64_t xz[9]; uint64_t yz[9]; uint64_t t[9]; uint64_t plus[9]; uint64_t minus[9]; uint64_t zz3[9]; uint64_t w[9]; uint64_t m[9]; uint64_t u[9]; uint64_t v[9];
  p521_fe_mul(xx, & p [ 0 ], & q [ 0 ]);
  p521_fe_mul(yy, & p [ 9 ], & q [ 9 ]);
  p521_fe_mul(zz, & p [ 18 ], & q [ 18 ]);
  p521_cross(xy, & p [ 0 ], & p [ 9 ], & q [ 0 ], & q [ 9 ], xx, yy);
  p521_cross(xz, & p [ 0 ], & p [ 18 ], & q [ 0 ], & q [ 18 ], xx, zz);
  p521_cross(yz, & p [ 9 ], & p [ 18 ], & q [ 9 ], & q [ 18 ], yy, zz);
  p521_fe_mul(u, B, zz);
  p521_fe_sub(u, xz, u);
  p521_triple(t, u);
  p521_fe_add(plus, yy, t);
  p521_fe_sub(minus, yy, t);
  p521_triple(zz3, zz);
  p521_fe_mul(u, B, xz);
  p521_fe_sub(u, u, zz3);
  p521_fe_sub(u, u, xx);
  p521_triple(w, u);
  p521_triple(m, xx);
  p521_fe_sub(m, m, zz3);
  p521_fe_mul(u, xy, plus);
  p521_fe_mul(v, yz, w);
  p521_fe_sub(& r [ 0 ], u, v);
  p521_fe_mul(u, minus, plus);
  p521_fe_mul(v, m, w);
  p521_fe_add(& r [ 9 ], u, v);
  p521_fe_mul(u, yz, minus);
  p521_fe_mul(v, xy, m);
  p521_fe_add(& r [ 18 ], u, v);
}
FASTP_STATIC void p521_scale(uint64_t x[9], uint64_t y[9], const uint64_t p[27], const uint64_t i[9]) {
  uint64_t j[9];
  uint64_t z = p521_fe_is_zero(& p [ 18 ]);
  p521_fe_cmov(j, i, ZERO, z);
  p521_fe_mul(x, & p [ 0 ], j);
  p521_fe_mul(y, & p [ 9 ], j);
}
FASTP_STATIC void p521_point_to_affine(uint64_t x[9], uint64_t y[9], const uint64_t p[27]) {
  uint64_t z[9]; uint64_t i[9];
  p521_nonzero(z, & p [ 18 ]);
  p521_fe_inv(i, z);
  p521_scale(x, y, p, i);
}
FASTP_STATIC void p521_point_to_affine2(uint64_t x1[9], uint64_t y1[9], uint64_t x2[9], uint64_t y2[9], const uint64_t p[27], const uint64_t q[27]) {
  uint64_t z1[9]; uint64_t z2[9]; uint64_t zz[9]; uint64_t i[9]; uint64_t i1[9]; uint64_t i2[9];
  p521_nonzero(z1, & p [ 18 ]);
  p521_nonzero(z2, & q [ 18 ]);
  p521_fe_mul(zz, z1, z2);
  p521_fe_inv(i, zz);
  p521_fe_mul(i1, i, z2);
  p521_fe_mul(i2, i, z1);
  p521_scale(x1, y1, p, i1);
  p521_scale(x2, y2, q, i2);
}
FASTP_STATIC void p521_mix(uint64_t s[9], uint64_t t[9], const uint8_t in[132]) {
  uint64_t h0[9]; uint64_t h1[9];
  p521_fe_from_bytes(h0, in);
  p521_fe_from_bytes(h1, & in [ 66 ]);
  p521_fe_add(s, h0, h1);
  p521_fe_add(t, s, h1);
}
FASTP_STATIC void p521_first_try(uint64_t w[9], uint64_t x[9], uint64_t gx[9], const uint64_t s[9]) {
  uint64_t ss[9];
  p521_fe_sqr(ss, s);
  p521_fe_neg(w, ss);
  p521_abscissa(x, gx, w);
}
FASTP_STATIC void p521_choose_element(uint64_t r[9], uint64_t w[9], uint64_t x[9], uint64_t gx[9], const uint64_t s[9], const uint64_t t[9], const uint64_t ws[9], uint64_t good) {
  uint64_t wt[9];
  p521_fe_sqr(wt, t);
  p521_fe_cmov(r, t, s, good);
  p521_fe_cmov(w, wt, ws, good);
  p521_abscissa(x, gx, w);
}
FASTP_STATIC uint64_t p521_signs(uint64_t y[9], const uint64_t s[9], const uint64_t t[9], uint64_t good, uint64_t sq) {
  uint64_t odd_t = p521_fe_is_odd(t);
  uint64_t odd_s = p521_fe_is_odd(s);
  uint64_t flip = p521_mask_and(sq, odd_t);
  p521_fe_cneg(y, y, flip);
  uint64_t not_sq = p521_mask_not(sq);
  uint64_t second = p521_mask_and(good, odd_s);
  uint64_t other = p521_mask_or(not_sq, second);
  return other;
}
FASTP_STATIC void p521_assemble(uint64_t p[27], const uint64_t r[9], const uint64_t w[9], const uint64_t x[9], const uint64_t y[9], uint64_t other) {
  uint64_t n[9]; uint64_t nr[9]; uint64_t wr[9];
  p521_other_numerator(n, w);
  p521_fe_mul(nr, n, r);
  p521_fe_mul(wr, w, r);
  p521_fe_cmov(& p [ 0 ], x, nr, other);
  p521_fe_carry(& p [ 9 ], y);
  p521_fe_cmov(& p [ 18 ], ONE, wr, other);
}
FASTP_STATIC void p521_select_root(uint64_t p[27], const uint64_t s[9], const uint64_t t[9], const uint64_t ws[9], const uint64_t wt[9], const uint64_t xs[9], const uint64_t xt[9], const uint64_t gs[9], const uint64_t gt[9], const uint64_t ys[9], const uint64_t yt[9]) {
  uint64_t r[9]; uint64_t w[9]; uint64_t x[9]; uint64_t y[9];
  uint64_t good = p521_is_root(ys, gs);
  uint64_t sq_t = p521_is_root(yt, gt);
  uint64_t sq = p521_mask_or(good, sq_t);
  p521_fe_cmov(r, t, s, good);
  p521_fe_cmov(w, wt, ws, good);
  p521_fe_cmov(x, xt, xs, good);
  p521_fe_cmov(y, yt, ys, good);
  uint64_t other = p521_signs(y, s, t, good, sq);
  p521_assemble(p, r, w, x, y, other);
}
FASTP_STATIC void p521_derive_a(uint64_t p[27], const uint8_t in[132]) {
  uint64_t s[9]; uint64_t t[9]; uint64_t ws[9]; uint64_t wt[9]; uint64_t xs[9]; uint64_t xt[9]; uint64_t gs[9]; uint64_t gt[9]; uint64_t ys[9]; uint64_t yt[9];
  p521_mix(s, t, in);
  p521_first_try(ws, xs, gs, s);
  p521_fe_sqr(wt, t);
  p521_abscissa(xt, gt, wt);
  p521_pow2_p1d4(ys, yt, gs, gt);
  p521_select_root(p, s, t, ws, wt, xs, xt, gs, gt, ys, yt);
}
FASTP_STATIC void p521_derive_a_serial(uint64_t p[27], const uint8_t in[132]) {
  uint64_t s[9]; uint64_t t[9]; uint64_t ws[9]; uint64_t wt[9]; uint64_t xs[9]; uint64_t xt[9]; uint64_t gs[9]; uint64_t gt[9]; uint64_t ys[9]; uint64_t yt[9];
  p521_mix(s, t, in);
  p521_first_try(ws, xs, gs, s);
  p521_fe_sqr(wt, t);
  p521_abscissa(xt, gt, wt);
  p521_pow_p1d4(ys, gs);
  p521_pow_p1d4(yt, gt);
  p521_select_root(p, s, t, ws, wt, xs, xt, gs, gt, ys, yt);
}
FASTP_STATIC void p521_derive_b(uint64_t p[27], const uint8_t in[132]) {
  uint64_t s[9]; uint64_t t[9]; uint64_t ws[9]; uint64_t r[9]; uint64_t w[9]; uint64_t x[9]; uint64_t gx[9]; uint64_t y[9];
  p521_mix(s, t, in);
  p521_first_try(ws, x, gx, s);
  uint64_t good = p521_fe_is_square(gx);
  p521_choose_element(r, w, x, gx, s, t, ws, good);
  p521_pow_p1d4(y, gx);
  uint64_t sq = p521_is_root(y, gx);
  uint64_t other = p521_signs(y, s, t, good, sq);
  p521_assemble(p, r, w, x, y, other);
}
FASTP_STATIC void p521_derive_b_x2(uint64_t p[27], uint64_t q[27], const uint8_t in[264]) {
  uint64_t s1[9]; uint64_t t1[9]; uint64_t ws1[9]; uint64_t r1[9]; uint64_t w1[9]; uint64_t x1[9]; uint64_t g1[9]; uint64_t y1[9]; uint64_t s2[9]; uint64_t t2[9]; uint64_t ws2[9]; uint64_t r2[9]; uint64_t w2[9]; uint64_t x2[9]; uint64_t g2[9]; uint64_t y2[9];
  uint64_t good [ 2 ];
  p521_mix(s1, t1, in);
  p521_mix(s2, t2, & in [ 132 ]);
  p521_first_try(ws1, x1, g1, s1);
  p521_first_try(ws2, x2, g2, s2);
  p521_fe_is_square2(good, g1, g2);
  p521_choose_element(r1, w1, x1, g1, s1, t1, ws1, good [ 0 ]);
  p521_choose_element(r2, w2, x2, g2, s2, t2, ws2, good [ 1 ]);
  p521_pow2_p1d4(y1, y2, g1, g2);
  uint64_t sq1 = p521_is_root(y1, g1);
  uint64_t sq2 = p521_is_root(y2, g2);
  uint64_t other1 = p521_signs(y1, s1, t1, good [ 0 ], sq1);
  uint64_t other2 = p521_signs(y2, s2, t2, good [ 1 ], sq2);
  p521_assemble(p, r1, w1, x1, y1, other1);
  p521_assemble(q, r2, w2, x2, y2, other2);
}
FASTP_STATIC void p521_assemble_affine(uint64_t px[9], uint64_t py[9], const uint64_t x[9], const uint64_t y[9], const uint64_t j[9], const uint64_t k[9], uint64_t other) {
  uint64_t u[9]; uint64_t v[9];
  p521_fe_mul(u, ETA, j);
  p521_fe_sub(u, X1, u);
  p521_fe_mul(v, y, k);
  p521_fe_cmov(px, x, u, other);
  p521_fe_cmov(py, y, v, other);
}
FASTP_STATIC void p521_scaled_radicand(uint64_t d[9], uint64_t ad[9], uint64_t c[9], const uint64_t gx[9]) {
  p521_nonzero(d, d);
  p521_fe_mul(ad, gx, d);
  p521_fe_mul(c, ad, d);
}
FASTP_STATIC uint64_t p521_root_and_inverse(uint64_t y[9], uint64_t i[9], const uint64_t d[9], const uint64_t ad[9], const uint64_t power[9]) {
  uint64_t id[9];
  p521_fe_mul(y, ad, power);
  p521_fe_mul(i, y, power);
  p521_fe_mul(id, i, d);
  uint64_t sq = p521_fe_equal(id, ONE);
  uint64_t not_sq = p521_mask_not(sq);
  p521_fe_cneg(i, i, not_sq);
  return sq;
}
FASTP_STATIC void p521_finish_affine(uint64_t px[9], uint64_t py[9], const uint64_t s[9], const uint64_t t[9], const uint64_t r[9], const uint64_t x[9], uint64_t y[9], const uint64_t i[9], uint64_t good, uint64_t sq) {
  uint64_t j[9]; uint64_t ir[9]; uint64_t k[9];
  p521_fe_carry(j, i);
  p521_fe_cneg(j, j, good);
  uint64_t other = p521_signs(y, s, t, good, sq);
  p521_fe_mul(ir, i, r);
  p521_fe_mul(k, j, ir);
  p521_assemble_affine(px, py, x, y, j, k, other);
}
FASTP_STATIC void p521_derive_c(uint64_t px[9], uint64_t py[9], const uint8_t in[132]) {
  uint64_t s[9]; uint64_t t[9]; uint64_t ws[9]; uint64_t r[9]; uint64_t w[9]; uint64_t x[9]; uint64_t gx[9]; uint64_t d[9]; uint64_t ad[9]; uint64_t c[9]; uint64_t power[9]; uint64_t y[9]; uint64_t i[9];
  p521_mix(s, t, in);
  p521_first_try(ws, x, gx, s);
  uint64_t good = p521_fe_is_square(gx);
  p521_choose_element(r, w, x, gx, s, t, ws, good);
  p521_fe_carry(d, w);
  p521_fe_cneg(d, d, good);
  p521_scaled_radicand(d, ad, c, gx);
  p521_pow_m3d4(power, c);
  uint64_t sq = p521_root_and_inverse(y, i, d, ad, power);
  p521_finish_affine(px, py, s, t, r, x, y, i, good, sq);
}
FASTP_STATIC void p521_derive_ac(uint64_t px[9], uint64_t py[9], const uint8_t in[132]) {
  uint64_t s[9]; uint64_t t[9]; uint64_t ws[9]; uint64_t ds[9]; uint64_t dt[9]; uint64_t xs[9]; uint64_t xt[9]; uint64_t gs[9]; uint64_t gt[9]; uint64_t as[9]; uint64_t at[9]; uint64_t cs[9]; uint64_t ct[9]; uint64_t ps[9]; uint64_t pt[9]; uint64_t ys[9]; uint64_t yt[9]; uint64_t is[9]; uint64_t it[9]; uint64_t r[9]; uint64_t x[9]; uint64_t y[9]; uint64_t i[9];
  p521_mix(s, t, in);
  p521_fe_sqr(ds, s);
  p521_fe_neg(ws, ds);
  p521_abscissa(xs, gs, ws);
  p521_fe_sqr(dt, t);
  p521_abscissa(xt, gt, dt);
  p521_scaled_radicand(ds, as, cs, gs);
  p521_scaled_radicand(dt, at, ct, gt);
  p521_pow2_m3d4(ps, pt, cs, ct);
  uint64_t good = p521_root_and_inverse(ys, is, ds, as, ps);
  uint64_t sq_t = p521_root_and_inverse(yt, it, dt, at, pt);
  uint64_t sq = p521_mask_or(good, sq_t);
  p521_fe_cmov(r, t, s, good);
  p521_fe_cmov(x, xt, xs, good);
  p521_fe_cmov(y, yt, ys, good);
  p521_fe_cmov(i, it, is, good);
  p521_finish_affine(px, py, s, t, r, x, y, i, good, sq);
}
FASTP_STATIC void p521_derive_c_gcd(uint64_t px[9], uint64_t py[9], const uint8_t in[132]) {
  uint64_t s[9]; uint64_t t[9]; uint64_t s1[9]; uint64_t t1[9]; uint64_t st[9]; uint64_t ws[9]; uint64_t r[9]; uint64_t w[9]; uint64_t x[9]; uint64_t gx[9]; uint64_t e[9]; uint64_t d[9]; uint64_t inverse[9]; uint64_t u[9]; uint64_t v[9]; uint64_t i[9]; uint64_t y[9]; uint64_t j[9]; uint64_t k[9];
  p521_mix(s, t, in);
  p521_nonzero(s1, s);
  p521_nonzero(t1, t);
  p521_first_try(ws, x, gx, s);
  p521_fe_mul(st, s1, t1);
  p521_fe_mul(e, gx, st);
  p521_fe_mul(d, e, st);
  uint64_t good = p521_fe_inv_is_square(inverse, d);
  p521_fe_cmov(u, s1, t1, good);
  p521_fe_mul(v, e, inverse);
  p521_fe_mul(i, v, u);
  p521_choose_element(r, w, x, gx, s, t, ws, good);
  p521_pow_p1d4(y, gx);
  uint64_t sq = p521_is_root(y, gx);
  uint64_t other = p521_signs(y, s, t, good, sq);
  p521_fe_sqr(j, i);
  p521_fe_cneg(j, j, good);
  p521_fe_mul(k, j, i);
  p521_assemble_affine(px, py, x, y, j, k, other);
}
FASTP_STATIC void p521_derive_d(uint64_t px[9], uint64_t pz[9], const uint8_t in[132]) {
  uint64_t s[9]; uint64_t t[9]; uint64_t ws[9]; uint64_t wt[9]; uint64_t xs[9]; uint64_t xt[9]; uint64_t gs[9]; uint64_t gt[9]; uint64_t w[9]; uint64_t x[9]; uint64_t n[9];
  uint64_t m [ 2 ];
  p521_mix(s, t, in);
  p521_first_try(ws, xs, gs, s);
  p521_fe_sqr(wt, t);
  p521_abscissa(xt, gt, wt);
  p521_fe_is_square2(m, gs, gt);
  uint64_t odd_s = p521_fe_is_odd(s);
  uint64_t not_sq = p521_mask_not(m [ 1 ]);
  uint64_t other = p521_mask_select(not_sq, odd_s, m [ 0 ]);
  p521_fe_cmov(w, wt, ws, m [ 0 ]);
  p521_fe_cmov(x, xt, xs, m [ 0 ]);
  p521_other_numerator(n, w);
  p521_fe_cmov(px, x, n, other);
  p521_fe_cmov(pz, ONE, w, other);
}
FASTP_STATIC void p521_radicand(uint64_t u[9], uint64_t v[9], uint64_t uu[9], uint64_t x[9], uint64_t s[9], const uint8_t in[132]) {
  uint64_t gx[9]; uint64_t vv[9];
  p521_fe_from_bytes(u, in);
  p521_fe_from_bytes(v, & in [ 66 ]);
  p521_nonzero(v, v);
  p521_fe_sqr(uu, u);
  p521_abscissa(x, gx, uu);
  p521_fe_sqr(vv, v);
  p521_fe_mul(s, gx, vv);
}
FASTP_STATIC void p521_fourth_root_written(uint64_t p[27], const uint8_t in[132]) {
  uint64_t u[9]; uint64_t v[9]; uint64_t uu[9]; uint64_t x[9]; uint64_t s[9]; uint64_t l[9]; uint64_t ll[9]; uint64_t n[9]; uint64_t k[9]; uint64_t q[9]; uint64_t sq_[9]; uint64_t c[9]; uint64_t rho[9]; uint64_t r[9]; uint64_t rr[9]; uint64_t z[9]; uint64_t j[9]; uint64_t jj[9]; uint64_t f[9]; uint64_t m[9]; uint64_t mm[9]; uint64_t e[9]; uint64_t ee[9]; uint64_t t[9]; uint64_t a[9]; uint64_t b[9];
  uint64_t p1[27]; uint64_t p2[27];
  p521_radicand(u, v, uu, x, s, in);
  p521_fe_sub(l, ONE, s);
  p521_fe_sqr(ll, l);
  p521_fe_mul_small(t, s, 16);
  p521_fe_add(n, ll, t);
  p521_fe_mul(t, s, l);
  p521_fe_mul(k, FR_K, t);
  p521_fe_sqr(t, n);
  p521_fe_mul(a, t, n);
  p521_fe_mul(t, ll, l);
  p521_fe_mul(b, k, t);
  p521_fe_add(a, a, b);
  p521_fe_mul(q, FR_B, a);
  p521_fe_mul(sq_, s, q);
  p521_fe_mul(c, sq_, q);
  p521_pow_m7d8(rho, c);
  p521_fe_mul(r, rho, sq_);
  p521_fe_sqr(rr, r);
  p521_fe_mul(z, rr, q);
  uint64_t sq = p521_is_root(z, s);
  uint64_t odd = p521_fe_is_odd(u);
  p521_fe_cneg(r, r, odd);
  p521_other_numerator(t, uu);
  p521_fe_cmov(x, t, x, sq);
  p521_fe_cmov(j, u, ONE, sq);
  p521_fe_mul(f, j, v);
  p521_fe_mul(& p1 [ 0 ], x, f);
  p521_fe_carry(& p1 [ 9 ], z);
  p521_fe_sqr(jj, j);
  p521_fe_mul(& p1 [ 18 ], jj, f);
  p521_fe_mul_small(t, z, 4);
  p521_fe_add(m, l, t);
  p521_fe_cmov(m, m, ONE, sq);
  p521_fe_cmov(k, k, ZERO, sq);
  p521_fe_sub(t, ONE, z);
  p521_fe_mul(a, SQRT2, t);
  p521_fe_add(b, ONE, z);
  p521_fe_cmov(t, a, b, sq);
  p521_fe_mul(e, t, m);
  p521_fe_mul(f, r, e);
  p521_fe_sqr(mm, m);
  p521_fe_mul(a, n, mm);
  p521_fe_mul(b, k, l);
  p521_fe_add(a, a, b);
  p521_fe_mul(& p2 [ 0 ], a, f);
  p521_fe_mul(a, mm, m);
  p521_fe_sub(& p2 [ 9 ], a, k);
  p521_fe_sqr(ee, e);
  p521_fe_mul(a, z, ee);
  p521_fe_mul(b, FR_BINV, a);
  p521_fe_mul(& p2 [ 18 ], b, f);
  p521_point_add(p, p1, p2);
}
FASTP_STATIC void p521_second_radicand(uint64_t l[9], uint64_t n[9], uint64_t k[9], uint64_t kl[9], uint64_t q[9], const uint64_t s[9]) {
  uint64_t ll[9]; uint64_t t[9]; uint64_t a[9]; uint64_t b[9];
  p521_fe_sub(l, ONE, s);
  p521_fe_sqr(ll, l);
  p521_fe_mul_small(t, s, 16);
  p521_fe_add(n, ll, t);
  p521_fe_sub(t, l, ll);
  p521_fe_mul(k, t, FR_K);
  p521_fe_mul(kl, k, l);
  p521_fe_sqr(t, n);
  p521_fe_mul(a, t, n);
  p521_fe_mul(b, kl, ll);
  p521_fe_add(q, a, b);
}
FASTP_STATIC void p521_first_point(uint64_t p[27], const uint64_t u[9], const uint64_t uu[9], const uint64_t x[9], const uint64_t y[9], const uint64_t scale[9], uint64_t sq) {
  uint64_t t[9]; uint64_t j[9]; uint64_t f[9];
  p521_fe_cmov(j, u, ONE, sq);
  p521_fe_mul(f, j, scale);
  p521_other_numerator(t, uu);
  p521_fe_cmov(t, t, x, sq);
  p521_fe_mul(& p [ 0 ], t, f);
  p521_fe_carry(& p [ 9 ], y);
  p521_fe_cmov(t, uu, ONE, sq);
  p521_fe_mul(& p [ 18 ], t, f);
}
FASTP_STATIC void p521_fourth_root_shared(uint64_t p[27], const uint8_t in[132]) {
  uint64_t u[9]; uint64_t v[9]; uint64_t uu[9]; uint64_t x[9]; uint64_t s[9]; uint64_t l[9]; uint64_t n[9]; uint64_t k[9]; uint64_t kl[9]; uint64_t q[9]; uint64_t sq_[9]; uint64_t c[9]; uint64_t rho[9]; uint64_t r[9]; uint64_t rr[9]; uint64_t z[9]; uint64_t m[9]; uint64_t mm[9]; uint64_t e[9]; uint64_t f[9]; uint64_t ff[9]; uint64_t t[9]; uint64_t a[9]; uint64_t b[9];
  uint64_t p1[27]; uint64_t p2[27];
  p521_radicand(u, v, uu, x, s, in);
  p521_second_radicand(l, n, k, kl, q, s);
  p521_fe_mul(sq_, s, q);
  p521_fe_mul(c, sq_, q);
  p521_pow_m7d8(rho, c);
  p521_fe_mul(r, rho, sq_);
  p521_fe_sqr(rr, r);
  p521_fe_mul(z, rr, q);
  uint64_t sq = p521_is_root(z, s);
  uint64_t odd = p521_fe_is_odd(u);
  p521_fe_cneg(r, r, odd);
  p521_fe_cneg(z, z, 0xffffffffffffffff);
  p521_fe_carry(z, z);
  p521_first_point(p1, u, uu, x, z, v, sq);
  p521_fe_mul_small(t, z, 4);
  p521_fe_add(m, l, t);
  p521_fe_cmov(m, m, ONE, sq);
  p521_fe_sqr(mm, m);
  p521_fe_sub(a, ONE, z);
  p521_fe_add(b, ONE, z);
  p521_fe_cmov(t, a, b, sq);
  p521_fe_mul(e, t, m);
  p521_fe_mul(a, r, e);
  p521_fe_cmov(t, FR_KM, FR_KP, sq);
  p521_fe_mul(f, a, t);
  p521_fe_mul(a, n, mm);
  p521_fe_cmov(t, kl, ZERO, sq);
  p521_fe_add(a, a, t);
  p521_fe_mul(& p2 [ 0 ], a, f);
  p521_fe_mul(a, mm, m);
  p521_fe_cmov(t, k, ZERO, sq);
  p521_fe_sub(& p2 [ 9 ], a, t);
  p521_fe_sqr(ff, f);
  p521_fe_mul(a, ff, f);
  p521_fe_mul(& p2 [ 18 ], a, q);
  p521_point_add(p, p1, p2);
}
FASTP_STATIC void p521_forward_begin(uint64_t f[108], const uint8_t in[132]) {
  uint64_t kl[9];
  p521_radicand(& f [ 0 ], & f [ 9 ], & f [ 18 ], & f [ 27 ], & f [ 36 ], in);
  p521_second_radicand(& f [ 45 ], & f [ 54 ], & f [ 63 ], kl, & f [ 72 ], & f [ 36 ]);
  p521_fe_mul(& f [ 81 ], & f [ 36 ], & f [ 72 ]);
  p521_fe_sqr(& f [ 90 ], & f [ 72 ]);
  p521_fe_mul(& f [ 99 ], & f [ 36 ], & f [ 90 ]);
}
FASTP_STATIC void p521_forward_end(uint64_t p[27], const uint64_t f[108], const uint64_t root[9]) {
  uint64_t r[9]; uint64_t z[9]; uint64_t vq[9]; uint64_t m[9]; uint64_t mm[9]; uint64_t kq[9]; uint64_t e[9]; uint64_t g[9]; uint64_t gg[9]; uint64_t t[9]; uint64_t a[9]; uint64_t b[9];
  uint64_t p1[27]; uint64_t p2[27];
  p521_fe_sqr(z, root);
  uint64_t sq = p521_is_root(z, & f [ 99 ]);
  uint64_t odd = p521_fe_is_odd(& f [ 0 ]);
  p521_fe_cneg(r, root, odd);
  p521_fe_cneg(z, z, 0xffffffffffffffff);
  p521_fe_mul(vq, & f [ 9 ], & f [ 72 ]);
  p521_first_point(p1, & f [ 0 ], & f [ 18 ], & f [ 27 ], z, vq, sq);
  p521_fe_mul_small(t, z, 4);
  p521_fe_sub(m, & f [ 72 ], & f [ 81 ]);
  p521_fe_add(m, m, t);
  p521_fe_cmov(m, m, & f [ 72 ], sq);
  p521_fe_sqr(mm, m);
  p521_fe_cmov(t, & f [ 63 ], ZERO, sq);
  p521_fe_mul(kq, t, & f [ 90 ]);
  p521_fe_add(t, & f [ 81 ], z);
  p521_triple(a, t);
  p521_fe_mul(b, & f [ 36 ], z);
  p521_fe_add(a, a, b);
  p521_fe_cmov(a, a, z, sq);
  p521_fe_add(e, & f [ 72 ], a);
  p521_fe_mul(a, r, e);
  p521_fe_cmov(t, FR_KM, FR_KP, sq);
  p521_fe_mul(g, a, t);
  p521_fe_mul(a, & f [ 54 ], mm);
  p521_fe_mul(b, kq, & f [ 45 ]);
  p521_fe_add(a, a, b);
  p521_fe_mul(t, a, & f [ 72 ]);
  p521_fe_mul(& p2 [ 0 ], t, g);
  p521_fe_mul(a, mm, m);
  p521_fe_mul(b, kq, & f [ 72 ]);
  p521_fe_sub(a, a, b);
  p521_fe_mul(& p2 [ 9 ], a, & f [ 90 ]);
  p521_fe_sqr(gg, g);
  p521_fe_mul(& p2 [ 18 ], gg, g);
  p521_point_add(p, p1, p2);
}
FASTP_STATIC void p521_fourth_root_forward(uint64_t p[27], const uint8_t in[132]) {
  uint64_t f[108];
  uint64_t r[9];
  p521_forward_begin(f, in);
  p521_pow_p1d8(r, & f [ 99 ]);
  p521_forward_end(p, f, r);
}
FASTP_STATIC void p521_fourth_root_forward_x2(uint64_t p[27], uint64_t q[27], const uint8_t in[264]) {
  uint64_t f[108]; uint64_t g[108];
  uint64_t r[9]; uint64_t s[9];
  p521_forward_begin(f, in);
  p521_forward_begin(g, & in [ 132 ]);
  p521_pow2_p1d8(r, s, & f [ 99 ], & g [ 99 ]);
  p521_forward_end(p, f, r);
  p521_forward_end(q, g, s);
}
FASTP_STATIC void p521_fourth_root_inverse_in_power(uint64_t px[9], uint64_t py[9], const uint8_t in[132]) {
  uint64_t u[9]; uint64_t v[9]; uint64_t uu[9]; uint64_t hv[9]; uint64_t s[9]; uint64_t ss[9]; uint64_t sss[9]; uint64_t e[9]; uint64_t ee[9]; uint64_t se[9]; uint64_t see[9]; uint64_t n[9]; uint64_t ksee[9]; uint64_t q[9]; uint64_t x[9]; uint64_t num[9]; uint64_t xs[9]; uint64_t h0p[9]; uint64_t h1p[9]; uint64_t h0m[9]; uint64_t h1m[9]; uint64_t fu[9]; uint64_t dp[9]; uint64_t dm[9]; uint64_t d1[9]; uint64_t d[9]; uint64_t qd[9]; uint64_t y[9]; uint64_t c[9];
  uint64_t rho[9]; uint64_t w[9]; uint64_t r[9]; uint64_t z[9]; uint64_t sz[9]; uint64_t i[9]; uint64_t z2[9]; uint64_t a0[9]; uint64_t a1[9]; uint64_t b0[9]; uint64_t b1[9]; uint64_t zp[9]; uint64_t h[9]; uint64_t y2[9]; uint64_t u3[9]; uint64_t big[9]; uint64_t slope[9]; uint64_t j[9]; uint64_t tj[9]; uint64_t x1[9]; uint64_t t[9]; uint64_t a[9]; uint64_t b[9];
  p521_fe_from_bytes(u, in);
  p521_fe_from_bytes(v, & in [ 66 ]);
  p521_nonzero(v, v);
  p521_fe_sqr(uu, u);
  p521_fe_sqr(a, uu);
  p521_fe_add(a, a, FA_H1);
  p521_fe_add(b, uu, FA_H2);
  p521_fe_mul(t, a, b);
  p521_fe_add(t, t, FA_H0);
  p521_fe_mul(hv, t, v);
  p521_fe_mul(t, hv, v);
  p521_fe_mul(s, t, FA_ETA3);
  p521_fe_sqr(ss, s);
  p521_fe_sub(se, s, ss);
  p521_fe_carry(se, se);
  p521_fe_sub(e, ONE, s);
  p521_fe_sub(ee, e, se);
  p521_fe_carry(ee, ee);
  p521_fe_mul(see, s, ee);
  p521_fe_add(sss, see, s);
  p521_fe_sub(sss, sss, se);
  p521_fe_sub(sss, sss, se);
  p521_fe_mul_small(t, s, 16);
  p521_fe_add(n, ee, t);
  p521_fe_mul(ksee, see, FR_K);
  p521_fe_sqr(a, ee);
  p521_fe_add(a, a, ksee);
  p521_fe_mul_small(t, ss, 256);
  p521_fe_sub(big, a, t);
  p521_triple(b, t);
  p521_fe_add(a, a, b);
  p521_fe_mul_small(t, see, 48);
  p521_fe_add(a, a, t);
  p521_fe_mul(q, ee, a);
  p521_fe_mul_small(t, sss, 4096);
  p521_fe_add(q, q, t);
  p521_fe_add(x, uu, FA_X0);
  p521_fe_mul(xs, x, s);
  p521_fe_mul(a, n, FA_W2);
  p521_fe_mul_small(t, xs, 8);
  p521_fe_sub(h0p, a, t);
  p521_fe_add(t, x, xs);
  p521_fe_mul_small(t, t, 4);
  p521_fe_neg(h1p, t);
  p521_fe_sqr(a, h0p);
  p521_fe_sqr(t, h1p);
  p521_fe_mul(b, s, t);
  p521_fe_sub(a, a, b);
  p521_fe_mul(dp, e, a);
  p521_fe_mul(num, uu, FA_X1);
  p521_fe_sub(num, num, FA_ETA);
  p521_fe_cneg(fu, uu, 0xffffffffffffffff);
  p521_fe_add(t, sss, s);
  p521_fe_mul_small(a, t, 48);
  p521_fe_mul_small(t, ss, 160);
  p521_fe_add(t, a, t);
  p521_fe_mul(a, num, t);
  p521_fe_mul(b, fu, big);
  p521_fe_add(h0m, a, b);
  p521_fe_mul(a, fu, n);
  p521_fe_mul(b, num, ee);
  p521_fe_sub(a, a, b);
  p521_fe_mul_small(h1m, a, 8);
  p521_fe_sqr(a, h0m);
  p521_fe_sqr(t, h1m);
  p521_fe_mul(b, see, t);
  p521_fe_add(a, a, b);
  p521_fe_add(t, ss, s);
  p521_fe_mul_small(t, t, 15);
  p521_fe_add(t, t, sss);
  p521_fe_add(t, t, ONE);
  p521_fe_mul(b, u, t);
  p521_fe_mul(dm, a, b);
  p521_fe_mul(d1, dp, dm);
  p521_fe_sqr(d, d1);
  p521_fe_mul(qd, q, d);
  p521_fe_sqr(t, d);
  p521_fe_mul(a, t, s);
  p521_fe_mul(y, a, qd);
  p521_fe_mul(c, y, qd);
  p521_pow_m7d8(rho, c);
  p521_fe_mul(w, rho, y);
  p521_fe_mul(r, w, q);
  p521_fe_mul(z, r, w);
  uint64_t sq = p521_is_root(z, s);
  p521_fe_cneg(z, z, 0xffffffffffffffff);
  p521_fe_carry(z, z);
  p521_fe_sqr(t, qd);
  p521_fe_mul(a, rho, t);
  p521_fe_mul(b, a, w);
  p521_fe_mul(i, b, d1);
  uint64_t odd = p521_fe_is_odd(u);
  p521_fe_cneg(r, r, odd);
  p521_fe_mul(sz, s, z);
  p521_fe_sub(t, sz, s);
  p521_triple(t, t);
  p521_fe_sub(t, t, ss);
  p521_fe_cmov(t, t, s, sq);
  p521_fe_add(z2, z, t);
  p521_triple(t, s);
  p521_fe_cmov(t, t, ZERO, sq);
  p521_fe_add(a0, ONE, t);
  p521_triple(t, z);
  p521_fe_add(t, t, sz);
  p521_fe_carry(t, t);
  p521_fe_cmov(a1, t, z, sq);
  p521_fe_cmov(b0, h0m, h0p, sq);
  p521_fe_sub(t, z, sz);
  p521_fe_cmov(t, t, z, sq);
  p521_fe_cmov(a, h1m, h1p, sq);
  p521_fe_mul(b1, t, a);
  p521_fe_add(h, b0, b1);
  p521_fe_add(zp, a0, a1);
  p521_fe_add(zp, zp, zp);
  p521_fe_cmov(t, dp, dm, sq);
  p521_fe_mul(a, i, t);
  p521_fe_cmov(t, FA_IM, FA_IP, sq);
  p521_fe_mul(b, a, t);
  p521_fe_sub(a0, a0, a1);
  p521_fe_sub(b0, b0, b1);
  p521_fe_mul(t, a0, b0);
  p521_fe_mul(i, b, t);
  p521_fe_mul_small(t, ee, 12);
  p521_fe_mul_small(a, s, 64);
  p521_fe_sub(t, t, a);
  p521_fe_mul(b, z, t);
  p521_fe_add(b, b, ee);
  p521_fe_sub(b, b, see);
  p521_fe_mul_small(t, se, 48);
  p521_fe_sub(b, b, t);
  p521_fe_mul(t, se, FR_K);
  p521_fe_sub(b, b, t);
  p521_fe_cmov(b, b, ONE, sq);
  p521_fe_mul(y2, r, b);
  p521_fe_cmov(num, num, x, sq);
  p521_fe_mul(t, u, uu);
  p521_fe_cmov(u3, t, FA_W3, sq);
  p521_fe_mul(t, z2, zp);
  p521_fe_add(t, t, t);
  p521_fe_add(a, t, t);
  p521_fe_cmov(q, a, t, sq);
  p521_fe_mul(a, hv, zp);
  p521_fe_mul(b, a, q);
  p521_fe_cmov(t, FA_MM, FA_MP, sq);
  p521_fe_mul(big, b, t);
  p521_fe_mul(a, y2, u3);
  p521_fe_sub(a, a, big);
  p521_fe_mul(slope, a, i);
  p521_fe_mul(j, h, i);
  p521_fe_sqr(t, j);
  p521_fe_mul(tj, z, t);
  p521_fe_mul(a, num, q);
  p521_fe_mul(x1, a, tj);
  p521_fe_sqr(a, slope);
  p521_fe_mul(b, h, tj);
  p521_fe_sub(a, a, b);
  p521_fe_sub(a, a, x1);
  p521_fe_sub(a, a, x1);
  p521_fe_carry(px, a);
  p521_fe_sub(t, x1, px);
  p521_fe_mul(a, slope, t);
  p521_fe_mul(t, tj, j);
  p521_fe_mul(b, big, t);
  p521_fe_sub(py, a, b);
}
FASTP_STATIC void p521_sswu_begin(uint64_t s[72], const uint8_t in[98]) {
  uint64_t uu[9]; uint64_t t[9]; uint64_t a[9]; uint64_t b[9];
  p521_fe_from_wide(& s [ 0 ], in);
  p521_fe_sqr(uu, & s [ 0 ]);
  p521_fe_mul_small(t, uu, 4);
  p521_fe_neg(& s [ 9 ], t);
  p521_fe_sqr(a, t);
  p521_fe_sub(a, a, t);
  p521_fe_add(t, a, ONE);
  p521_fe_mul(& s [ 18 ], B, t);
  uint64_t z = p521_fe_is_zero(a);
  p521_fe_cmov(a, a, SSWU_C1, z);
  p521_triple(& s [ 27 ], a);
  p521_fe_sqr(& s [ 36 ], & s [ 27 ]);
  p521_fe_mul(& s [ 54 ], & s [ 36 ], & s [ 27 ]);
  p521_triple(t, & s [ 36 ]);
  p521_fe_sqr(a, & s [ 18 ]);
  p521_fe_sub(a, a, t);
  p521_fe_mul(b, a, & s [ 18 ]);
  p521_fe_mul(t, B, & s [ 54 ]);
  p521_fe_add(& s [ 45 ], b, t);
  p521_fe_mul(& s [ 63 ], & s [ 45 ], & s [ 54 ]);
}
FASTP_STATIC uint64_t p521_sswu_root(uint64_t y1[9], const uint64_t s[72], const uint64_t power[9]) {
  uint64_t yy[9]; uint64_t t[9];
  p521_fe_mul(y1, & s [ 45 ], power);
  p521_fe_sqr(yy, y1);
  p521_fe_mul(t, yy, & s [ 54 ]);
  uint64_t sq = p521_fe_equal(& s [ 45 ], t);
  return sq;
}
FASTP_STATIC void p521_sswu_end(uint64_t x[9], uint64_t y[9], const uint64_t s[72], const uint64_t y1[9], uint64_t sq) {
  uint64_t t[9]; uint64_t a[9];
  p521_fe_mul(x, & s [ 9 ], & s [ 18 ]);
  p521_fe_cmov(x, x, & s [ 18 ], sq);
  p521_fe_mul(t, y1, SSWU_C2);
  p521_fe_mul(a, & s [ 9 ], & s [ 0 ]);
  p521_fe_mul(y, a, t);
  p521_fe_cmov(y, y, y1, sq);
  uint64_t odd_u = p521_fe_is_odd(& s [ 0 ]);
  uint64_t odd_y = p521_fe_is_odd(y);
  uint64_t flip = p521_mask_xor(odd_u, odd_y);
  p521_fe_cneg(y, y, flip);
}
FASTP_STATIC void p521_sswu_point(uint64_t p[27], const uint64_t s[72], const uint64_t power[9]) {
  uint64_t y[9]; uint64_t y1[9];
  uint64_t sq = p521_sswu_root(y1, s, power);
  p521_sswu_end(& p [ 0 ], y, s, y1, sq);
  p521_fe_mul(& p [ 9 ], y, & s [ 27 ]);
  p521_fe_carry(& p [ 18 ], & s [ 27 ]);
}
FASTP_STATIC void p521_sswu_encode(uint64_t p[27], const uint8_t in[98]) {
  uint64_t s[72];
  uint64_t power[9];
  p521_sswu_begin(s, in);
  p521_pow_m3d4(power, & s [ 63 ]);
  p521_sswu_point(p, s, power);
}
FASTP_STATIC void p521_sswu_affine(uint64_t x[9], uint64_t y[9], const uint64_t s[72], const uint64_t power[9], const uint64_t y1[9], uint64_t sq) {
  uint64_t xn[9]; uint64_t i[9]; uint64_t j[9];
  p521_sswu_end(xn, y, s, y1, sq);
  uint64_t not_sq = p521_mask_not(sq);
  p521_fe_mul(i, power, y1);
  p521_fe_cneg(i, i, not_sq);
  p521_fe_mul(j, i, & s [ 36 ]);
  p521_fe_mul(x, xn, j);
}
FASTP_STATIC void p521_sswu_encode_inverse_in_power(uint64_t x[9], uint64_t y[9], const uint8_t in[98]) {
  uint64_t s[72];
  uint64_t power[9]; uint64_t y1[9];
  p521_sswu_begin(s, in);
  p521_pow_m3d4(power, & s [ 63 ]);
  uint64_t sq = p521_sswu_root(y1, s, power);
  p521_sswu_affine(x, y, s, power, y1, sq);
}
FASTP_STATIC void p521_sswu_hash(uint64_t p[27], const uint8_t in[196]) {
  uint64_t s[72]; uint64_t t[72];
  uint64_t a[9]; uint64_t b[9];
  uint64_t q0[27]; uint64_t q1[27];
  p521_sswu_begin(s, in);
  p521_sswu_begin(t, & in [ 98 ]);
  p521_pow2_m3d4(a, b, & s [ 63 ], & t [ 63 ]);
  p521_sswu_point(q0, s, a);
  p521_sswu_point(q1, t, b);
  p521_point_add(p, q0, q1);
}
FASTP_STATIC void p521_sswu_hash_serial(uint64_t p[27], const uint8_t in[196]) {
  uint64_t q0[27]; uint64_t q1[27];
  p521_sswu_encode(q0, in);
  p521_sswu_encode(q1, & in [ 98 ]);
  p521_point_add(p, q0, q1);
}
FASTP_STATIC void p521_sswu_hash_inverse_in_power(uint64_t px[9], uint64_t py[9], const uint8_t in[196]) {
  uint64_t s[72]; uint64_t t[72];
  uint64_t a1[9]; uint64_t a2[9]; uint64_t b1[9]; uint64_t b2[9]; uint64_t e11[9]; uint64_t e12[9]; uint64_t e21[9]; uint64_t e22[9]; uint64_t e1[9]; uint64_t e2[9]; uint64_t e[9]; uint64_t c[9]; uint64_t g[9]; uint64_t ps[9]; uint64_t pt[9]; uint64_t ys[9]; uint64_t yt[9]; uint64_t x0[9]; uint64_t y0[9]; uint64_t x1[9]; uint64_t y1[9]; uint64_t i[9]; uint64_t slope[9]; uint64_t u[9]; uint64_t v[9];
  p521_sswu_begin(s, in);
  p521_sswu_begin(t, & in [ 98 ]);
  p521_fe_mul(a1, & s [ 18 ], & t [ 27 ]);
  p521_fe_mul(a2, a1, & s [ 9 ]);
  p521_fe_mul(b1, & t [ 18 ], & s [ 27 ]);
  p521_fe_mul(b2, b1, & t [ 9 ]);
  p521_fe_sub(e11, a1, b1);
  p521_fe_sub(e12, a1, b2);
  p521_fe_sub(e21, a2, b1);
  p521_fe_sub(e22, a2, b2);
  p521_fe_mul(e1, e11, e12);
  p521_fe_mul(e2, e21, e22);
  p521_fe_mul(e, e1, e2);
  p521_fe_sqr(u, e);
  p521_fe_mul(c, & s [ 63 ], u);
  p521_pow2_m3d4(g, pt, c, & t [ 63 ]);
  p521_fe_mul(ps, g, e);
  uint64_t sq_s = p521_sswu_root(ys, s, ps);
  uint64_t sq_t = p521_sswu_root(yt, t, pt);
  p521_sswu_affine(x0, y0, s, ps, ys, sq_s);
  p521_sswu_affine(x1, y1, t, pt, yt, sq_t);
  p521_fe_mul(u, g, ys);
  p521_fe_mul(i, u, & s [ 54 ]);
  uint64_t not_sq = p521_mask_not(sq_s);
  p521_fe_cneg(i, i, not_sq);
  p521_fe_cmov(u, e1, e2, sq_s);
  p521_fe_mul(v, i, u);
  p521_fe_cmov(e11, e21, e11, sq_s);
  p521_fe_cmov(e12, e22, e12, sq_s);
  p521_fe_cmov(u, e11, e12, sq_t);
  p521_fe_mul(i, v, u);
  p521_fe_mul(u, & s [ 27 ], & t [ 27 ]);
  p521_fe_mul(v, i, u);
  p521_fe_carry(y0, y0);
  p521_fe_carry(y1, y1);
  p521_fe_sub(u, y0, y1);
  p521_fe_mul(slope, u, v);
  p521_fe_sqr(u, slope);
  p521_fe_sub(u, u, x0);
  p521_fe_sub(u, u, x1);
  p521_fe_carry(u, u);
  p521_fe_sub(v, x0, u);
  p521_fe_mul(c, slope, v);
  p521_fe_sub(c, c, y0);
  uint64_t none = p521_fe_is_zero(e);
  p521_fe_cmov(px, u, ZERO, none);
  p521_fe_cmov(py, c, ZERO, none);
}
FASTP_STATIC void p521_sswu_numerators(uint64_t xn[9], uint64_t yn[9], const uint64_t s[72], const uint64_t c[9], const uint64_t r[9]) {
  uint64_t t[9]; uint64_t a[9];
  uint64_t sq = p521_is_root(r, c);
  p521_fe_mul(xn, & s [ 9 ], & s [ 18 ]);
  p521_fe_cmov(xn, xn, & s [ 18 ], sq);
  p521_fe_mul(t, r, SSWU_C2);
  p521_fe_mul(a, & s [ 9 ], & s [ 0 ]);
  p521_fe_mul(yn, a, t);
  p521_fe_cmov(yn, yn, r, sq);
}
FASTP_STATIC uint64_t p521_sswu_scale(uint64_t x[9], uint64_t y[9], const uint64_t s[72], const uint64_t xn[9], const uint64_t yn[9], const uint64_t i[9]) {
  uint64_t ii[9];
  p521_fe_mul(x, xn, i);
  p521_fe_sqr(ii, i);
  p521_fe_mul(y, yn, ii);
  uint64_t odd_u = p521_fe_is_odd(& s [ 0 ]);
  uint64_t odd_y = p521_fe_is_odd(y);
  uint64_t flip = p521_mask_xor(odd_u, odd_y);
  return flip;
}
FASTP_STATIC void p521_sswu_hash_forward(uint64_t px[9], uint64_t py[9], const uint8_t in[196]) {
  uint64_t s[72]; uint64_t t[72];
  uint64_t c0[9]; uint64_t c1[9]; uint64_t r0[9]; uint64_t r1[9]; uint64_t xn0[9]; uint64_t xn1[9]; uint64_t yn0[9]; uint64_t yn1[9]; uint64_t den[9]; uint64_t w[9]; uint64_t i[9]; uint64_t iw[9]; uint64_t id[9]; uint64_t i0[9]; uint64_t i1[9]; uint64_t x0[9]; uint64_t x1[9]; uint64_t y0[9]; uint64_t y1[9]; uint64_t slope[9]; uint64_t u[9]; uint64_t v[9];
  p521_sswu_begin(s, in);
  p521_sswu_begin(t, & in [ 98 ]);
  p521_fe_mul(c0, & s [ 45 ], & s [ 27 ]);
  p521_fe_mul(c1, & t [ 45 ], & t [ 27 ]);
  p521_pow2_p1d4(r0, r1, c0, c1);
  p521_sswu_numerators(xn0, yn0, s, c0, r0);
  p521_sswu_numerators(xn1, yn1, t, c1, r1);
  p521_fe_mul(u, xn0, & t [ 27 ]);
  p521_fe_mul(v, xn1, & s [ 27 ]);
  p521_fe_sub(den, u, v);
  uint64_t equal = p521_fe_is_zero(den);
  p521_fe_add(u, yn0, yn0);
  p521_fe_cmov(den, den, u, equal);
  p521_fe_mul(w, & s [ 27 ], & t [ 27 ]);
  p521_fe_mul(u, w, den);
  p521_fe_inv(i, u);
  p521_fe_mul(iw, i, den);
  p521_fe_mul(id, i, w);
  p521_fe_mul(i0, iw, & t [ 27 ]);
  p521_fe_mul(i1, iw, & s [ 27 ]);
  uint64_t flip0 = p521_sswu_scale(x0, y0, s, xn0, yn0, i0);
  uint64_t flip1 = p521_sswu_scale(x1, y1, t, xn1, yn1, i1);
  p521_fe_cneg(y0, y0, flip0);
  p521_fe_cneg(y1, y1, flip1);
  p521_fe_carry(y0, y0);
  p521_fe_carry(y1, y1);
  p521_fe_sqr(u, x0);
  p521_fe_sub(u, u, ONE);
  p521_triple(v, u);
  p521_fe_cneg(v, v, flip0);
  p521_fe_sub(u, y0, y1);
  p521_fe_cmov(u, u, v, equal);
  p521_fe_cmov(w, w, & s [ 36 ], equal);
  p521_fe_mul(v, u, w);
  p521_fe_mul(slope, v, id);
  p521_fe_sqr(u, slope);
  p521_fe_sub(u, u, x0);
  p521_fe_sub(u, u, x1);
  p521_fe_carry(u, u);
  p521_fe_sub(v, x0, u);
  p521_fe_mul(w, slope, v);
  p521_fe_sub(w, w, y0);
  p521_fe_add(v, y0, y1);
  uint64_t opposite = p521_fe_is_zero(v);
  uint64_t none = p521_mask_and(equal, opposite);
  p521_fe_cmov(px, u, ZERO, none);
  p521_fe_cmov(py, w, ZERO, none);
}
FASTP_STATIC void p521_total_begin(uint64_t s[36], const uint8_t in[66]) {
  p521_fe_from_bytes(& s [ 0 ], in);
  p521_fe_sqr(& s [ 9 ], & s [ 0 ]);
  p521_abscissa(& s [ 18 ], & s [ 27 ], & s [ 9 ]);
}
FASTP_STATIC void p521_total_end(uint64_t p[27], const uint64_t s[36], const uint64_t root[9]) {
  uint64_t y[9];
  uint64_t sq = p521_is_root(root, & s [ 27 ]);
  uint64_t odd = p521_fe_is_odd(& s [ 0 ]);
  uint64_t flip = p521_mask_and(sq, odd);
  uint64_t other = p521_mask_not(sq);
  p521_fe_cneg(y, root, flip);
  p521_assemble(p, & s [ 0 ], & s [ 9 ], & s [ 18 ], y, other);
}
FASTP_STATIC void p521_total_branch(uint64_t p[27], const uint8_t in[66]) {
  uint64_t s[36];
  uint64_t y[9];
  p521_total_begin(s, in);
  p521_pow_p1d4(y, & s [ 27 ]);
  p521_total_end(p, s, y);
}
FASTP_STATIC void p521_total_twice(uint64_t p[27], const uint8_t in[132]) {
  uint64_t s[36]; uint64_t t[36];
  uint64_t y[9]; uint64_t z[9];
  uint64_t p1[27]; uint64_t p2[27];
  p521_total_begin(s, in);
  p521_total_begin(t, & in [ 66 ]);
  p521_pow2_p1d4(y, z, & s [ 27 ], & t [ 27 ]);
  p521_total_end(p1, s, y);
  p521_total_end(p2, t, z);
  p521_point_add(p, p1, p2);
}
FASTP_STATIC void p521_total_twice_serial(uint64_t p[27], const uint8_t in[132]) {
  uint64_t p1[27]; uint64_t p2[27];
  p521_total_branch(p1, in);
  p521_total_branch(p2, & in [ 66 ]);
  p521_point_add(p, p1, p2);
}
FASTP_STATIC void p521_scaled_rhs(uint64_t x[9], uint64_t r[9], const uint64_t n[9], const uint64_t d[9], const uint64_t dd[9], const uint64_t bd4[9]) {
  uint64_t s[9]; uint64_t t[9];
  p521_fe_mul(x, d, n);
  p521_fe_sqr(s, n);
  p521_triple(t, dd);
  p521_fe_sub(s, s, t);
  p521_fe_mul(t, x, s);
  p521_fe_add(t, t, bd4);
  p521_nonzero(r, t);
}
FASTP_STATIC void p521_two_symbols(uint64_t p[27], const uint8_t in[132]) {
  uint64_t m[9]; uint64_t s[9]; uint64_t mm[9]; uint64_t ss[9]; uint64_t d[9]; uint64_t n[9]; uint64_t dn[9]; uint64_t dd[9]; uint64_t h[9]; uint64_t plus[9]; uint64_t minus[9]; uint64_t e[9]; uint64_t n1[9]; uint64_t n2[9]; uint64_t n3[9]; uint64_t d3[9]; uint64_t d2[9]; uint64_t dd3[9]; uint64_t dd2[9]; uint64_t bd4[9]; uint64_t x1[9]; uint64_t x2[9]; uint64_t x3[9]; uint64_t r1[9]; uint64_t r2[9]; uint64_t r3[9]; uint64_t y[9]; uint64_t a[9]; uint64_t b[9];
  uint64_t sq [ 2 ];
  p521_fe_from_bytes(m, in);
  p521_fe_from_bytes(s, & in [ 66 ]);
  p521_fe_sqr(mm, m);
  p521_fe_sqr(ss, s);
  p521_triple(a, mm);
  p521_fe_add(d, ONE, a);
  p521_fe_sub(n, ONE, a);
  p521_fe_mul(dn, d, n);
  p521_fe_sqr(dd, d);
  p521_fe_sqr(a, n);
  p521_fe_mul_small(a, a, 8);
  p521_fe_mul_small(b, dd, 6);
  p521_fe_sub(a, a, b);
  p521_fe_mul(h, dn, a);
  p521_fe_sqr(a, dd);
  p521_fe_mul(b, B, a);
  p521_fe_add(h, h, b);
  p521_fe_carry(h, h);
  p521_fe_add(plus, ss, h);
  p521_fe_sub(minus, ss, h);
  p521_fe_mul(a, mm, ss);
  p521_fe_mul_small(e, a, 144);
  p521_fe_mul(a, dn, e);
  p521_fe_sqr(n3, plus);
  p521_fe_add(n3, n3, a);
  p521_fe_add(n3, n3, a);
  p521_fe_mul(d3, dd, e);
  p521_fe_mul(d2, d, plus);
  p521_fe_mul(a, m, minus);
  p521_fe_mul_small(a, a, 6);
  p521_fe_mul(b, n, plus);
  p521_fe_sub(n1, a, b);
  p521_fe_neg(n2, a);
  p521_fe_sub(n2, n2, b);
  p521_fe_sqr(dd3, d3);
  p521_fe_sqr(a, dd3);
  p521_fe_mul(b, B, a);
  p521_scaled_rhs(x3, r3, n3, d3, dd3, b);
  p521_fe_sqr(dd2, d2);
  p521_fe_sqr(a, dd2);
  p521_fe_mul(bd4, B, a);
  p521_scaled_rhs(x2, r2, n2, d2, dd2, bd4);
  p521_scaled_rhs(x1, r1, n1, d2, dd2, bd4);
  p521_fe_is_square2(sq, r3, r2);
  p521_fe_cmov(x1, x1, x2, sq [ 1 ]);
  p521_fe_cmov(& p [ 0 ], x1, x3, sq [ 0 ]);
  p521_fe_cmov(r1, r1, r2, sq [ 1 ]);
  p521_fe_cmov(r1, r1, r3, sq [ 0 ]);
  p521_fe_cmov(& p [ 18 ], dd2, dd3, sq [ 0 ]);
  p521_pow_p1d4(y, r1);
  uint64_t odd = p521_fe_is_odd(s);
  p521_fe_cneg(& p [ 9 ], y, odd);
}
FASTP_STATIC void p521_swift_rhs(uint64_t r[9], const uint64_t n[9], const uint64_t d[9]) {
  uint64_t dd[9]; uint64_t s[9]; uint64_t t[9]; uint64_t u[9];
  p521_fe_sqr(dd, d);
  p521_fe_sqr(s, n);
  p521_fe_mul(t, SW_A, dd);
  p521_fe_add(s, s, t);
  p521_fe_mul(t, s, n);
  p521_fe_mul(s, dd, d);
  p521_fe_mul(u, SW_B, s);
  p521_fe_add(t, t, u);
  p521_fe_mul(r, t, d);
}
FASTP_STATIC void p521_linear(uint64_t r[9], const uint64_t c1[9], const uint64_t n[9], const uint64_t c0[9], const uint64_t d[9]) {
  uint64_t s[9];
  p521_fe_mul(r, c1, n);
  p521_fe_mul(s, c0, d);
  p521_fe_add(r, r, s);
}
FASTP_STATIC void p521_swiftec(uint64_t p[27], const uint8_t in[132]) {
  uint64_t u[9]; uint64_t t[9]; uint64_t uu[9]; uint64_t tt[9]; uint64_t h[9]; uint64_t x0[9]; uint64_t y0[9]; uint64_t w[9]; uint64_t x[9]; uint64_t y[9]; uint64_t z[9]; uint64_t uy[9]; uint64_t zz[9]; uint64_t y2[9]; uint64_t n1[9]; uint64_t n2[9]; uint64_t n3[9]; uint64_t g2[9]; uint64_t g3[9]; uint64_t n[9]; uint64_t d[9]; uint64_t g[9]; uint64_t r[9];
  uint64_t dd[9]; uint64_t d4[9]; uint64_t k[9]; uint64_t kk[9]; uint64_t k1d[9]; uint64_t dk[9]; uint64_t m[9]; uint64_t nn[9]; uint64_t ddk[9]; uint64_t mk[9]; uint64_t a[9]; uint64_t b[9];
  uint64_t sq [ 2 ];
  p521_fe_from_bytes(u, in);
  p521_fe_from_bytes(t, & in [ 66 ]);
  p521_fe_sqr(uu, u);
  p521_triple(h, uu);
  p521_fe_add(h, h, SW_A4);
  p521_linear(x0, SW_X2, uu, SW_X1, u);
  p521_fe_add(x0, x0, SW_X0);
  p521_fe_mul(y0, SW_Y1, u);
  p521_fe_add(y0, y0, SW_Y0);
  p521_fe_sqr(tt, t);
  p521_fe_sub(w, h, tt);
  p521_fe_add(z, h, tt);
  p521_fe_add(t, t, t);
  p521_fe_mul(a, t, h);
  p521_fe_mul(b, a, y0);
  p521_fe_mul(x, x0, w);
  p521_fe_sub(x, x, b);
  p521_linear(a, y0, w, x0, t);
  p521_fe_carry(a, a);
  p521_fe_neg(y, a);
  uint64_t zero_y = p521_fe_is_zero(y);
  uint64_t zero_z = p521_fe_is_zero(z);
  uint64_t none = p521_mask_or(zero_y, zero_z);
  p521_fe_cmov(y, y, ONE, zero_y);
  p521_fe_cmov(z, z, ONE, zero_z);
  p521_fe_mul(uy, u, y);
  p521_fe_sqr(zz, z);
  p521_fe_add(y2, y, y);
  p521_fe_mul(a, u, zz);
  p521_fe_sqr(b, y2);
  p521_fe_add(n3, a, b);
  p521_fe_sub(n1, x, uy);
  p521_fe_add(a, x, uy);
  p521_fe_carry(a, a);
  p521_fe_neg(n2, a);
  p521_swift_rhs(g3, n3, zz);
  p521_swift_rhs(g2, n2, y2);
  p521_fe_is_square2(sq, g3, g2);
  p521_fe_cmov(n, n1, n2, sq [ 1 ]);
  p521_fe_cmov(n, n, n3, sq [ 0 ]);
  p521_fe_cmov(d, y2, zz, sq [ 0 ]);
  p521_swift_rhs(g, n, d);
  p521_pow_p1d4(r, g);
  uint64_t sign = p521_top_bit(in);
  p521_fe_cneg(r, r, sign);
  p521_fe_sqr(dd, d);
  p521_fe_sqr(d4, dd);
  p521_fe_mul(k1d, SW_K1, d);
  p521_fe_add(dk, n, k1d);
  p521_linear(k, dk, n, SW_K0, dd);
  p521_fe_add(dk, dk, n);
  p521_fe_carry(dk, dk);
  p521_linear(m, SW_M1, n, SW_M0, d);
  p521_linear(a, SW_N1, n, SW_N0, d);
  p521_fe_mul(nn, a, d4);
  p521_fe_sqr(kk, k);
  p521_fe_mul(ddk, dd, k);
  p521_fe_mul(mk, m, ddk);
  p521_fe_mul(a, n, kk);
  p521_fe_add(a, a, mk);
  p521_fe_add(a, a, nn);
  p521_fe_mul(b, d, k);
  p521_fe_mul(x, a, b);
  p521_fe_mul_small(x, x, 5);
  p521_fe_add(a, mk, nn);
  p521_fe_add(a, a, nn);
  p521_fe_mul(b, dk, a);
  p521_linear(a, SW_M1, k, SW_N1, dd);
  p521_linear(g, kk, k, ddk, a);
  p521_fe_sub(g, g, b);
  p521_fe_mul(y, r, g);
  p521_fe_mul(z, ddk, kk);
  p521_fe_mul_small(z, z, 125);
  p521_fe_cmov(& p [ 0 ], x, ZERO, none);
  p521_fe_cmov(& p [ 9 ], y, ONE, none);
  p521_fe_cmov(& p [ 18 ], z, ZERO, none);
}
FASTP_STATIC void p521_put_words(uint64_t out[9], const uint64_t a[9]) {
  for ( size_t i = 0 ; i < 9 ; i ++ ) { out [ i ] = ld ( a , i ); }
}
FASTP_STATIC void p521_put_point(uint64_t out[27], const uint64_t p[27]) {
  p521_put_words(out, & p [ 0 ]);
  p521_put_words(& out [ 9 ], & p [ 9 ]);
  p521_put_words(& out [ 18 ], & p [ 18 ]);
}
FASTP_STATIC void p521_put_affine(uint8_t out[132], const uint64_t x[9], const uint64_t y[9]) {
  p521_fe_to_bytes(out, x);
  p521_fe_to_bytes(& out [ 66 ], y);
}
FASTP_PUBLIC void p521_derive_a_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_derive_a(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_derive_a_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_derive_a(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_derive_a_serial_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_derive_a_serial(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_derive_a_serial_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_derive_a_serial(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_derive_b_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_derive_b(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_derive_b_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_derive_b(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_derive_b_x2_projective(uint64_t out[54], const uint8_t in[264]) {
  uint64_t p[27]; uint64_t q[27];
  p521_derive_b_x2(p, q, in);
  p521_put_point(out, p);
  p521_put_point(& out [ 27 ], q);
}
FASTP_PUBLIC void p521_derive_b_x2_affine(uint8_t out[264], const uint8_t in[264]) {
  uint64_t p[27]; uint64_t q[27];
  uint64_t x1[9]; uint64_t y1[9]; uint64_t x2[9]; uint64_t y2[9];
  p521_derive_b_x2(p, q, in);
  p521_point_to_affine2(x1, y1, x2, y2, p, q);
  p521_put_affine(out, x1, y1);
  p521_put_affine(& out [ 132 ], x2, y2);
}
FASTP_PUBLIC void p521_derive_c_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t x[9]; uint64_t y[9];
  p521_derive_c(x, y, in);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_derive_ac_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t x[9]; uint64_t y[9];
  p521_derive_ac(x, y, in);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_derive_c_gcd_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t x[9]; uint64_t y[9];
  p521_derive_c_gcd(x, y, in);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_derive_d_x_only(uint64_t out[18], const uint8_t in[132]) {
  uint64_t x[9]; uint64_t z[9];
  p521_derive_d(x, z, in);
  p521_put_words(out, x);
  p521_put_words(& out [ 9 ], z);
}
FASTP_PUBLIC void p521_fourth_root_written_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_fourth_root_written(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_fourth_root_written_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_fourth_root_written(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_fourth_root_shared_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_fourth_root_shared(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_fourth_root_shared_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_fourth_root_shared(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_fourth_root_forward_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_fourth_root_forward(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_fourth_root_forward_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_fourth_root_forward(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_fourth_root_forward_x2_projective(uint64_t out[54], const uint8_t in[264]) {
  uint64_t p[27]; uint64_t q[27];
  p521_fourth_root_forward_x2(p, q, in);
  p521_put_point(out, p);
  p521_put_point(& out [ 27 ], q);
}
FASTP_PUBLIC void p521_fourth_root_forward_x2_affine(uint8_t out[264], const uint8_t in[264]) {
  uint64_t p[27]; uint64_t q[27];
  uint64_t x1[9]; uint64_t y1[9]; uint64_t x2[9]; uint64_t y2[9];
  p521_fourth_root_forward_x2(p, q, in);
  p521_point_to_affine2(x1, y1, x2, y2, p, q);
  p521_put_affine(out, x1, y1);
  p521_put_affine(& out [ 132 ], x2, y2);
}
FASTP_PUBLIC void p521_fourth_root_inverse_in_power_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t x[9]; uint64_t y[9];
  p521_fourth_root_inverse_in_power(x, y, in);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_sswu_hash_projective(uint64_t out[27], const uint8_t in[196]) {
  uint64_t p[27];
  p521_sswu_hash(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_sswu_hash_affine(uint8_t out[132], const uint8_t in[196]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_sswu_hash(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_sswu_hash_serial_projective(uint64_t out[27], const uint8_t in[196]) {
  uint64_t p[27];
  p521_sswu_hash_serial(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_sswu_hash_serial_affine(uint8_t out[132], const uint8_t in[196]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_sswu_hash_serial(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_sswu_hash_forward_affine(uint8_t out[132], const uint8_t in[196]) {
  uint64_t x[9]; uint64_t y[9];
  p521_sswu_hash_forward(x, y, in);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_sswu_hash_inverse_in_power_affine(uint8_t out[132], const uint8_t in[196]) {
  uint64_t x[9]; uint64_t y[9];
  p521_sswu_hash_inverse_in_power(x, y, in);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_sswu_encode_projective(uint64_t out[27], const uint8_t in[98]) {
  uint64_t p[27];
  p521_sswu_encode(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_sswu_encode_affine(uint8_t out[132], const uint8_t in[98]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_sswu_encode(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_sswu_encode_inverse_in_power_affine(uint8_t out[132], const uint8_t in[98]) {
  uint64_t x[9]; uint64_t y[9];
  p521_sswu_encode_inverse_in_power(x, y, in);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_total_branch_projective(uint64_t out[27], const uint8_t in[66]) {
  uint64_t p[27];
  p521_total_branch(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_total_branch_affine(uint8_t out[132], const uint8_t in[66]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_total_branch(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_total_twice_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_total_twice(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_total_twice_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_total_twice(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_total_twice_serial_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_total_twice_serial(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_total_twice_serial_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_total_twice_serial(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_two_symbols_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_two_symbols(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_two_symbols_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_two_symbols(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
FASTP_PUBLIC void p521_swiftec_projective(uint64_t out[27], const uint8_t in[132]) {
  uint64_t p[27];
  p521_swiftec(p, in);
  p521_put_point(out, p);
}
FASTP_PUBLIC void p521_swiftec_affine(uint8_t out[132], const uint8_t in[132]) {
  uint64_t p[27];
  uint64_t x[9]; uint64_t y[9];
  p521_swiftec(p, in);
  p521_point_to_affine(x, y, p);
  p521_put_affine(out, x, y);
}
