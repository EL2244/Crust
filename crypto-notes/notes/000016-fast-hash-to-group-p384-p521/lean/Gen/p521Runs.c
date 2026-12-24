/* Written by flatten.py. */
FASTP_STATIC void fastp521_fe_sqr_portable(uint64_t r[restrict 9], const uint64_t a[9]) { for (size_t i = 0; i < 9; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp521_fe_tighten_portable(uint64_t r[9], const uint64_t a[9]) { for (size_t i = 0; i < 9; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void fastp521_fe_mul_portable(uint64_t r[restrict 9], const uint64_t a[9], const uint64_t b[9]) { for (size_t i = 0; i < 9; i++) { r[i] = (uint64_t)0; } }
FASTP_STATIC void p521_run_sqr(uint64_t r[9], const uint64_t a[9], uint64_t n) {
  uint64_t t [ 9 ];
  uint64_t twice = ( n - 1 ) >> 1;
  if ( ( n & 1 ) != 0 ) { fastp521_fe_sqr_portable(r, a); }
  else { fastp521_fe_sqr_portable(t, a); fastp521_fe_sqr_portable(r, t); }
  for ( size_t i = 0 ; i < 512 && i < twice ; i ++ ) { fastp521_fe_sqr_portable(t, r); fastp521_fe_sqr_portable(r, t); }
}
FASTP_STATIC void p521_pair_load(uint64_t r[18], const uint64_t a[9], const uint64_t b[9]) {
  fastp521_fe_tighten_portable(r, a);
  fastp521_fe_tighten_portable(& r [ 9 ], b);
}
FASTP_STATIC void p521_pair_store(uint64_t a[9], uint64_t b[9], const uint64_t x[18]) {
  for ( size_t i = 0 ; i < 9 ; i ++ ) { a [ i ] = ld ( x , i ); }
  for ( size_t i = 0 ; i < 9 ; i ++ ) { b [ i ] = ld ( x , i + 9 ); }
}
FASTP_STATIC void p521_pair_mul(uint64_t r[18], const uint64_t x[18], const uint64_t y[18]) {
  fastp521_fe_mul_portable(r, x, y);
  fastp521_fe_mul_portable(& r [ 9 ], & x [ 9 ], & y [ 9 ]);
}
FASTP_STATIC void p521_pair_run_sqr(uint64_t r[18], const uint64_t x[18], uint64_t n) {
  uint64_t t [ 18 ];
  uint64_t twice = ( n - 1 ) >> 1;
  if ( ( n & 1 ) != 0 ) { fastp521_fe_sqr_portable(r, x); fastp521_fe_sqr_portable(& r [ 9 ], & x [ 9 ]); }
  else { fastp521_fe_sqr_portable(t, x); fastp521_fe_sqr_portable(& t [ 9 ], & x [ 9 ]); fastp521_fe_sqr_portable(r, t); fastp521_fe_sqr_portable(& r [ 9 ], & t [ 9 ]); }
  for ( size_t i = 0 ; i < 512 && i < twice ; i ++ ) { fastp521_fe_sqr_portable(t, r); fastp521_fe_sqr_portable(& t [ 9 ], & r [ 9 ]); fastp521_fe_sqr_portable(r, t); fastp521_fe_sqr_portable(& r [ 9 ], & t [ 9 ]); }
}
