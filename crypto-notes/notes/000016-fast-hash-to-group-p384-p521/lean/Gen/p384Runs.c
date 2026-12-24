/* Written by flatten.py. */
FASTP_STATIC void fastp384_fe_sqr_portable(uint64_t r[restrict 6], const uint64_t a[6]) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp384_fe_tighten_portable(uint64_t r[6], const uint64_t a[6]) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp384_fe_mul_portable(uint64_t r[restrict 6], const uint64_t a[6], const uint64_t b[6]) { for (size_t i = 0; i < 6; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void p384_run_sqr(uint64_t r[6], const uint64_t a[6], uint64_t n) {
  uint64_t t [ 6 ];
  uint64_t twice = ( n - 1 ) >> 1;
  if ( ( n & 1 ) != 0 ) { fastp384_fe_sqr_portable(r, a); }
  else { fastp384_fe_sqr_portable(t, a); fastp384_fe_sqr_portable(r, t); }
  for ( size_t i = 0 ; i < 512 && i < twice ; i ++ ) { fastp384_fe_sqr_portable(t, r); fastp384_fe_sqr_portable(r, t); }
}
FASTP_STATIC void p384_pair_load(uint64_t r[12], const uint64_t a[6], const uint64_t b[6]) {
  fastp384_fe_tighten_portable(r, a);
  fastp384_fe_tighten_portable(& r [ 6 ], b);
}
FASTP_STATIC void p384_pair_store(uint64_t a[6], uint64_t b[6], const uint64_t x[12]) {
  for ( size_t i = 0 ; i < 6 ; i ++ ) { a [ i ] = ld ( x , i ); }
  for ( size_t i = 0 ; i < 6 ; i ++ ) { b [ i ] = ld ( x , i + 6 ); }
}
FASTP_STATIC void p384_pair_mul(uint64_t r[12], const uint64_t x[12], const uint64_t y[12]) {
  fastp384_fe_mul_portable(r, x, y);
  fastp384_fe_mul_portable(& r [ 6 ], & x [ 6 ], & y [ 6 ]);
}
FASTP_STATIC void p384_pair_run_sqr(uint64_t r[12], const uint64_t x[12], uint64_t n) {
  uint64_t t [ 12 ];
  uint64_t twice = ( n - 1 ) >> 1;
  if ( ( n & 1 ) != 0 ) { fastp384_fe_sqr_portable(r, x); fastp384_fe_sqr_portable(& r [ 6 ], & x [ 6 ]); }
  else { fastp384_fe_sqr_portable(t, x); fastp384_fe_sqr_portable(& t [ 6 ], & x [ 6 ]); fastp384_fe_sqr_portable(r, t); fastp384_fe_sqr_portable(& r [ 6 ], & t [ 6 ]); }
  for ( size_t i = 0 ; i < 512 && i < twice ; i ++ ) { fastp384_fe_sqr_portable(t, r); fastp384_fe_sqr_portable(& t [ 6 ], & r [ 6 ]); fastp384_fe_sqr_portable(r, t); fastp384_fe_sqr_portable(& r [ 6 ], & t [ 6 ]); }
}
