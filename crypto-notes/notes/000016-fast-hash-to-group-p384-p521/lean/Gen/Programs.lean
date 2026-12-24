-- Written by PrintPrograms.lean.
import Proof.Program.Sigs
namespace HashToGroup.Program.Gen

def fe_chain_mul : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_mul, [.r 0, .r 1], 1⟩],
  [.r 2]⟩

def fe_cneg : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_neg, [.r 0], 1⟩,
  /- 3 -/ ⟨.fe_cmov, [.r 0, .r 2, .r 1], 1⟩],
  [.r 3]⟩

def fe_equal : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_sub, [.r 0, .r 1], 1⟩,
  /- 3 -/ ⟨.fe_is_zero, [.r 2], 1⟩],
  [.r 3]⟩

def chain2_step : Prog Key Cst := ⟨3, [
  /- 3 -/ ⟨.fe2_sqrn, [.r 0, .r 1], 1⟩,
  /- 4 -/ ⟨.fe2_mul, [.r 3, .r 2], 1⟩],
  [.r 4]⟩

def pow2_p1d4 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe2_load, [.r 0, .r 1], 1⟩,
  /- 3 -/ ⟨.chain2_p1d4, [.r 2], 1⟩,
  /- 4 -/ ⟨.fe2_store, [.r 3], 2⟩,
  /- 6 -/ ⟨.fe_carry, [.r 4], 1⟩,
  /- 7 -/ ⟨.fe_carry, [.r 5], 1⟩],
  [.r 6, .r 7]⟩

def pow2_m3d4 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe2_load, [.r 0, .r 1], 1⟩,
  /- 3 -/ ⟨.chain2_m3d4, [.r 2], 1⟩,
  /- 4 -/ ⟨.fe2_store, [.r 3], 2⟩,
  /- 6 -/ ⟨.fe_carry, [.r 4], 1⟩,
  /- 7 -/ ⟨.fe_carry, [.r 5], 1⟩],
  [.r 6, .r 7]⟩

def pow2_p1d8 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe2_load, [.r 0, .r 1], 1⟩,
  /- 3 -/ ⟨.chain2_p1d8, [.r 2], 1⟩,
  /- 4 -/ ⟨.fe2_store, [.r 3], 2⟩,
  /- 6 -/ ⟨.fe_carry, [.r 4], 1⟩,
  /- 7 -/ ⟨.fe_carry, [.r 5], 1⟩],
  [.r 6, .r 7]⟩

def pow2_m7d8 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe2_load, [.r 0, .r 1], 1⟩,
  /- 3 -/ ⟨.chain2_m7d8, [.r 2], 1⟩,
  /- 4 -/ ⟨.fe2_store, [.r 3], 2⟩,
  /- 6 -/ ⟨.fe_carry, [.r 4], 1⟩,
  /- 7 -/ ⟨.fe_carry, [.r 5], 1⟩],
  [.r 6, .r 7]⟩

def curve_rhs : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_sqr, [.r 0], 1⟩,
  /- 2 -/ ⟨.fe_sub, [.r 1, .c .THREE], 1⟩,
  /- 3 -/ ⟨.fe_mul, [.r 2, .r 0], 1⟩,
  /- 4 -/ ⟨.fe_add, [.r 3, .c .B], 1⟩],
  [.r 4]⟩

def abscissa : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_mul, [.c .ETA, .r 0], 1⟩,
  /- 2 -/ ⟨.fe_add, [.r 1, .c .X0], 1⟩,
  /- 3 -/ ⟨.curve_rhs, [.r 2], 1⟩],
  [.r 2, .r 3]⟩

def other_numerator : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_mul, [.c .X1, .r 0], 1⟩,
  /- 2 -/ ⟨.fe_sub, [.r 1, .c .ETA], 1⟩],
  [.r 2]⟩

def is_root : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_sqr, [.r 0], 1⟩,
  /- 3 -/ ⟨.fe_equal, [.r 1, .r 2], 1⟩],
  [.r 3]⟩

def triple : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_add, [.r 0, .r 0], 1⟩,
  /- 2 -/ ⟨.fe_add, [.r 1, .r 0], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def nonzero : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_is_zero, [.r 0], 1⟩,
  /- 2 -/ ⟨.fe_cmov, [.r 0, .c .ONE, .r 1], 1⟩],
  [.r 2]⟩

def cross : Prog Key Cst := ⟨6, [
  /- 6 -/ ⟨.fe_add, [.r 0, .r 1], 1⟩,
  /- 7 -/ ⟨.fe_add, [.r 2, .r 3], 1⟩,
  /- 8 -/ ⟨.fe_mul, [.r 6, .r 7], 1⟩,
  /- 9 -/ ⟨.fe_sub, [.r 8, .r 4], 1⟩,
  /- 10 -/ ⟨.fe_sub, [.r 9, .r 5], 1⟩],
  [.r 10]⟩

def point_add : Prog Key Cst := ⟨6, [
  /- 6 -/ ⟨.fe_mul, [.r 0, .r 3], 1⟩,
  /- 7 -/ ⟨.fe_mul, [.r 1, .r 4], 1⟩,
  /- 8 -/ ⟨.fe_mul, [.r 2, .r 5], 1⟩,
  /- 9 -/ ⟨.cross, [.r 0, .r 1, .r 3, .r 4, .r 6, .r 7], 1⟩,
  /- 10 -/ ⟨.cross, [.r 0, .r 2, .r 3, .r 5, .r 6, .r 8], 1⟩,
  /- 11 -/ ⟨.cross, [.r 1, .r 2, .r 4, .r 5, .r 7, .r 8], 1⟩,
  /- 12 -/ ⟨.fe_mul, [.c .B, .r 8], 1⟩,
  /- 13 -/ ⟨.fe_sub, [.r 10, .r 12], 1⟩,
  /- 14 -/ ⟨.triple, [.r 13], 1⟩,
  /- 15 -/ ⟨.fe_add, [.r 7, .r 14], 1⟩,
  /- 16 -/ ⟨.fe_sub, [.r 7, .r 14], 1⟩,
  /- 17 -/ ⟨.triple, [.r 8], 1⟩,
  /- 18 -/ ⟨.fe_mul, [.c .B, .r 10], 1⟩,
  /- 19 -/ ⟨.fe_sub, [.r 18, .r 17], 1⟩,
  /- 20 -/ ⟨.fe_sub, [.r 19, .r 6], 1⟩,
  /- 21 -/ ⟨.triple, [.r 20], 1⟩,
  /- 22 -/ ⟨.triple, [.r 6], 1⟩,
  /- 23 -/ ⟨.fe_sub, [.r 22, .r 17], 1⟩,
  /- 24 -/ ⟨.fe_mul, [.r 9, .r 15], 1⟩,
  /- 25 -/ ⟨.fe_mul, [.r 11, .r 21], 1⟩,
  /- 26 -/ ⟨.fe_sub, [.r 24, .r 25], 1⟩,
  /- 27 -/ ⟨.fe_mul, [.r 16, .r 15], 1⟩,
  /- 28 -/ ⟨.fe_mul, [.r 23, .r 21], 1⟩,
  /- 29 -/ ⟨.fe_add, [.r 27, .r 28], 1⟩,
  /- 30 -/ ⟨.fe_mul, [.r 11, .r 16], 1⟩,
  /- 31 -/ ⟨.fe_mul, [.r 9, .r 23], 1⟩,
  /- 32 -/ ⟨.fe_add, [.r 30, .r 31], 1⟩],
  [.r 26, .r 29, .r 32]⟩

def scale : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.fe_is_zero, [.r 2], 1⟩,
  /- 5 -/ ⟨.fe_cmov, [.r 3, .c .ZERO, .r 4], 1⟩,
  /- 6 -/ ⟨.fe_mul, [.r 0, .r 5], 1⟩,
  /- 7 -/ ⟨.fe_mul, [.r 1, .r 5], 1⟩],
  [.r 6, .r 7]⟩

def point_to_affine : Prog Key Cst := ⟨3, [
  /- 3 -/ ⟨.nonzero, [.r 2], 1⟩,
  /- 4 -/ ⟨.fe_inv, [.r 3], 1⟩,
  /- 5 -/ ⟨.scale, [.r 0, .r 1, .r 2, .r 4], 2⟩],
  [.r 5, .r 6]⟩

def point_to_affine2 : Prog Key Cst := ⟨6, [
  /- 6 -/ ⟨.nonzero, [.r 2], 1⟩,
  /- 7 -/ ⟨.nonzero, [.r 5], 1⟩,
  /- 8 -/ ⟨.fe_mul, [.r 6, .r 7], 1⟩,
  /- 9 -/ ⟨.fe_inv, [.r 8], 1⟩,
  /- 10 -/ ⟨.fe_mul, [.r 9, .r 7], 1⟩,
  /- 11 -/ ⟨.fe_mul, [.r 9, .r 6], 1⟩,
  /- 12 -/ ⟨.scale, [.r 0, .r 1, .r 2, .r 10], 2⟩,
  /- 14 -/ ⟨.scale, [.r 3, .r 4, .r 5, .r 11], 2⟩],
  [.r 12, .r 13, .r 14, .r 15]⟩

def mix : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_from_bytes, [.r 0], 1⟩,
  /- 3 -/ ⟨.fe_from_bytes, [.r 1], 1⟩,
  /- 4 -/ ⟨.fe_add, [.r 2, .r 3], 1⟩,
  /- 5 -/ ⟨.fe_add, [.r 4, .r 3], 1⟩],
  [.r 4, .r 5]⟩

def first_try : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_sqr, [.r 0], 1⟩,
  /- 2 -/ ⟨.fe_neg, [.r 1], 1⟩,
  /- 3 -/ ⟨.abscissa, [.r 2], 2⟩],
  [.r 2, .r 3, .r 4]⟩

def choose_element : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.fe_sqr, [.r 1], 1⟩,
  /- 5 -/ ⟨.fe_cmov, [.r 1, .r 0, .r 3], 1⟩,
  /- 6 -/ ⟨.fe_cmov, [.r 4, .r 2, .r 3], 1⟩,
  /- 7 -/ ⟨.abscissa, [.r 6], 2⟩],
  [.r 5, .r 6, .r 7, .r 8]⟩

def signs : Prog Key Cst := ⟨5, [
  /- 5 -/ ⟨.fe_is_odd, [.r 2], 1⟩,
  /- 6 -/ ⟨.fe_is_odd, [.r 1], 1⟩,
  /- 7 -/ ⟨.mask_and, [.r 4, .r 5], 1⟩,
  /- 8 -/ ⟨.fe_cneg, [.r 0, .r 7], 1⟩,
  /- 9 -/ ⟨.mask_not, [.r 4], 1⟩,
  /- 10 -/ ⟨.mask_and, [.r 3, .r 6], 1⟩,
  /- 11 -/ ⟨.mask_or, [.r 9, .r 10], 1⟩],
  [.r 8, .r 11]⟩

def assemble : Prog Key Cst := ⟨5, [
  /- 5 -/ ⟨.other_numerator, [.r 1], 1⟩,
  /- 6 -/ ⟨.fe_mul, [.r 5, .r 0], 1⟩,
  /- 7 -/ ⟨.fe_mul, [.r 1, .r 0], 1⟩,
  /- 8 -/ ⟨.fe_cmov, [.r 2, .r 6, .r 4], 1⟩,
  /- 9 -/ ⟨.fe_carry, [.r 3], 1⟩,
  /- 10 -/ ⟨.fe_cmov, [.c .ONE, .r 7, .r 4], 1⟩],
  [.r 8, .r 9, .r 10]⟩

def select_root : Prog Key Cst := ⟨10, [
  /- 10 -/ ⟨.is_root, [.r 8, .r 6], 1⟩,
  /- 11 -/ ⟨.is_root, [.r 9, .r 7], 1⟩,
  /- 12 -/ ⟨.mask_or, [.r 10, .r 11], 1⟩,
  /- 13 -/ ⟨.fe_cmov, [.r 1, .r 0, .r 10], 1⟩,
  /- 14 -/ ⟨.fe_cmov, [.r 3, .r 2, .r 10], 1⟩,
  /- 15 -/ ⟨.fe_cmov, [.r 5, .r 4, .r 10], 1⟩,
  /- 16 -/ ⟨.fe_cmov, [.r 9, .r 8, .r 10], 1⟩,
  /- 17 -/ ⟨.signs, [.r 16, .r 0, .r 1, .r 10, .r 12], 2⟩,
  /- 19 -/ ⟨.assemble, [.r 13, .r 14, .r 15, .r 17, .r 18], 3⟩],
  [.r 19, .r 20, .r 21]⟩

def derive_a : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.mix, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.first_try, [.r 2], 3⟩,
  /- 7 -/ ⟨.fe_sqr, [.r 3], 1⟩,
  /- 8 -/ ⟨.abscissa, [.r 7], 2⟩,
  /- 10 -/ ⟨.pow2_p1d4, [.r 6, .r 9], 2⟩,
  /- 12 -/ ⟨.select_root, [.r 2, .r 3, .r 4, .r 7, .r 5, .r 8, .r 6, .r 9, .r 10, .r 11], 3⟩],
  [.r 12, .r 13, .r 14]⟩

def derive_a_serial : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.mix, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.first_try, [.r 2], 3⟩,
  /- 7 -/ ⟨.fe_sqr, [.r 3], 1⟩,
  /- 8 -/ ⟨.abscissa, [.r 7], 2⟩,
  /- 10 -/ ⟨.pow_p1d4, [.r 6], 1⟩,
  /- 11 -/ ⟨.pow_p1d4, [.r 9], 1⟩,
  /- 12 -/ ⟨.select_root, [.r 2, .r 3, .r 4, .r 7, .r 5, .r 8, .r 6, .r 9, .r 10, .r 11], 3⟩],
  [.r 12, .r 13, .r 14]⟩

def derive_b : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.mix, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.first_try, [.r 2], 3⟩,
  /- 7 -/ ⟨.fe_is_square, [.r 6], 1⟩,
  /- 8 -/ ⟨.choose_element, [.r 2, .r 3, .r 4, .r 7], 4⟩,
  /- 12 -/ ⟨.pow_p1d4, [.r 11], 1⟩,
  /- 13 -/ ⟨.is_root, [.r 12, .r 11], 1⟩,
  /- 14 -/ ⟨.signs, [.r 12, .r 2, .r 3, .r 7, .r 13], 2⟩,
  /- 16 -/ ⟨.assemble, [.r 8, .r 9, .r 10, .r 14, .r 15], 3⟩],
  [.r 16, .r 17, .r 18]⟩

def derive_b_x2 : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.mix, [.r 0, .r 1], 2⟩,
  /- 6 -/ ⟨.mix, [.r 2, .r 3], 2⟩,
  /- 8 -/ ⟨.first_try, [.r 4], 3⟩,
  /- 11 -/ ⟨.first_try, [.r 6], 3⟩,
  /- 14 -/ ⟨.fe_is_square2, [.r 10, .r 13], 2⟩,
  /- 16 -/ ⟨.choose_element, [.r 4, .r 5, .r 8, .r 14], 4⟩,
  /- 20 -/ ⟨.choose_element, [.r 6, .r 7, .r 11, .r 15], 4⟩,
  /- 24 -/ ⟨.pow2_p1d4, [.r 19, .r 23], 2⟩,
  /- 26 -/ ⟨.is_root, [.r 24, .r 19], 1⟩,
  /- 27 -/ ⟨.is_root, [.r 25, .r 23], 1⟩,
  /- 28 -/ ⟨.signs, [.r 24, .r 4, .r 5, .r 14, .r 26], 2⟩,
  /- 30 -/ ⟨.signs, [.r 25, .r 6, .r 7, .r 15, .r 27], 2⟩,
  /- 32 -/ ⟨.assemble, [.r 16, .r 17, .r 18, .r 28, .r 29], 3⟩,
  /- 35 -/ ⟨.assemble, [.r 20, .r 21, .r 22, .r 30, .r 31], 3⟩],
  [.r 32, .r 33, .r 34, .r 35, .r 36, .r 37]⟩

def assemble_affine : Prog Key Cst := ⟨5, [
  /- 5 -/ ⟨.fe_mul, [.c .ETA, .r 2], 1⟩,
  /- 6 -/ ⟨.fe_sub, [.c .X1, .r 5], 1⟩,
  /- 7 -/ ⟨.fe_mul, [.r 1, .r 3], 1⟩,
  /- 8 -/ ⟨.fe_cmov, [.r 0, .r 6, .r 4], 1⟩,
  /- 9 -/ ⟨.fe_cmov, [.r 1, .r 7, .r 4], 1⟩],
  [.r 8, .r 9]⟩

def scaled_radicand : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.nonzero, [.r 0], 1⟩,
  /- 3 -/ ⟨.fe_mul, [.r 1, .r 2], 1⟩,
  /- 4 -/ ⟨.fe_mul, [.r 3, .r 2], 1⟩],
  [.r 2, .r 3, .r 4]⟩

def root_and_inverse : Prog Key Cst := ⟨3, [
  /- 3 -/ ⟨.fe_mul, [.r 1, .r 2], 1⟩,
  /- 4 -/ ⟨.fe_mul, [.r 3, .r 2], 1⟩,
  /- 5 -/ ⟨.fe_mul, [.r 4, .r 0], 1⟩,
  /- 6 -/ ⟨.fe_equal, [.r 5, .c .ONE], 1⟩,
  /- 7 -/ ⟨.mask_not, [.r 6], 1⟩,
  /- 8 -/ ⟨.fe_cneg, [.r 4, .r 7], 1⟩],
  [.r 3, .r 8, .r 6]⟩

def finish_affine : Prog Key Cst := ⟨8, [
  /- 8 -/ ⟨.fe_carry, [.r 5], 1⟩,
  /- 9 -/ ⟨.fe_cneg, [.r 8, .r 6], 1⟩,
  /- 10 -/ ⟨.signs, [.r 4, .r 0, .r 1, .r 6, .r 7], 2⟩,
  /- 12 -/ ⟨.fe_mul, [.r 5, .r 2], 1⟩,
  /- 13 -/ ⟨.fe_mul, [.r 9, .r 12], 1⟩,
  /- 14 -/ ⟨.assemble_affine, [.r 3, .r 10, .r 9, .r 13, .r 11], 2⟩],
  [.r 14, .r 15, .r 10]⟩

def derive_c : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.mix, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.first_try, [.r 2], 3⟩,
  /- 7 -/ ⟨.fe_is_square, [.r 6], 1⟩,
  /- 8 -/ ⟨.choose_element, [.r 2, .r 3, .r 4, .r 7], 4⟩,
  /- 12 -/ ⟨.fe_carry, [.r 9], 1⟩,
  /- 13 -/ ⟨.fe_cneg, [.r 12, .r 7], 1⟩,
  /- 14 -/ ⟨.scaled_radicand, [.r 13, .r 11], 3⟩,
  /- 17 -/ ⟨.pow_m3d4, [.r 16], 1⟩,
  /- 18 -/ ⟨.root_and_inverse, [.r 14, .r 15, .r 17], 3⟩,
  /- 21 -/ ⟨.finish_affine, [.r 2, .r 3, .r 8, .r 10, .r 18, .r 19, .r 7, .r 20], 3⟩],
  [.r 21, .r 22]⟩

def derive_ac : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.mix, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.fe_sqr, [.r 2], 1⟩,
  /- 5 -/ ⟨.fe_neg, [.r 4], 1⟩,
  /- 6 -/ ⟨.abscissa, [.r 5], 2⟩,
  /- 8 -/ ⟨.fe_sqr, [.r 3], 1⟩,
  /- 9 -/ ⟨.abscissa, [.r 8], 2⟩,
  /- 11 -/ ⟨.scaled_radicand, [.r 4, .r 7], 3⟩,
  /- 14 -/ ⟨.scaled_radicand, [.r 8, .r 10], 3⟩,
  /- 17 -/ ⟨.pow2_m3d4, [.r 13, .r 16], 2⟩,
  /- 19 -/ ⟨.root_and_inverse, [.r 11, .r 12, .r 17], 3⟩,
  /- 22 -/ ⟨.root_and_inverse, [.r 14, .r 15, .r 18], 3⟩,
  /- 25 -/ ⟨.mask_or, [.r 21, .r 24], 1⟩,
  /- 26 -/ ⟨.fe_cmov, [.r 3, .r 2, .r 21], 1⟩,
  /- 27 -/ ⟨.fe_cmov, [.r 9, .r 6, .r 21], 1⟩,
  /- 28 -/ ⟨.fe_cmov, [.r 22, .r 19, .r 21], 1⟩,
  /- 29 -/ ⟨.fe_cmov, [.r 23, .r 20, .r 21], 1⟩,
  /- 30 -/ ⟨.finish_affine, [.r 2, .r 3, .r 26, .r 27, .r 28, .r 29, .r 21, .r 25], 3⟩],
  [.r 30, .r 31]⟩

def derive_c_gcd : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.mix, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.nonzero, [.r 2], 1⟩,
  /- 5 -/ ⟨.nonzero, [.r 3], 1⟩,
  /- 6 -/ ⟨.first_try, [.r 2], 3⟩,
  /- 9 -/ ⟨.fe_mul, [.r 4, .r 5], 1⟩,
  /- 10 -/ ⟨.fe_mul, [.r 8, .r 9], 1⟩,
  /- 11 -/ ⟨.fe_mul, [.r 10, .r 9], 1⟩,
  /- 12 -/ ⟨.fe_inv_is_square, [.r 11], 2⟩,
  /- 14 -/ ⟨.fe_cmov, [.r 4, .r 5, .r 13], 1⟩,
  /- 15 -/ ⟨.fe_mul, [.r 10, .r 12], 1⟩,
  /- 16 -/ ⟨.fe_mul, [.r 15, .r 14], 1⟩,
  /- 17 -/ ⟨.choose_element, [.r 2, .r 3, .r 6, .r 13], 4⟩,
  /- 21 -/ ⟨.pow_p1d4, [.r 20], 1⟩,
  /- 22 -/ ⟨.is_root, [.r 21, .r 20], 1⟩,
  /- 23 -/ ⟨.signs, [.r 21, .r 2, .r 3, .r 13, .r 22], 2⟩,
  /- 25 -/ ⟨.fe_sqr, [.r 16], 1⟩,
  /- 26 -/ ⟨.fe_cneg, [.r 25, .r 13], 1⟩,
  /- 27 -/ ⟨.fe_mul, [.r 26, .r 16], 1⟩,
  /- 28 -/ ⟨.assemble_affine, [.r 19, .r 23, .r 26, .r 27, .r 24], 2⟩],
  [.r 28, .r 29]⟩

def derive_d : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.mix, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.first_try, [.r 2], 3⟩,
  /- 7 -/ ⟨.fe_sqr, [.r 3], 1⟩,
  /- 8 -/ ⟨.abscissa, [.r 7], 2⟩,
  /- 10 -/ ⟨.fe_is_square2, [.r 6, .r 9], 2⟩,
  /- 12 -/ ⟨.fe_is_odd, [.r 2], 1⟩,
  /- 13 -/ ⟨.mask_not, [.r 11], 1⟩,
  /- 14 -/ ⟨.mask_select, [.r 13, .r 12, .r 10], 1⟩,
  /- 15 -/ ⟨.fe_cmov, [.r 7, .r 4, .r 10], 1⟩,
  /- 16 -/ ⟨.fe_cmov, [.r 8, .r 5, .r 10], 1⟩,
  /- 17 -/ ⟨.other_numerator, [.r 15], 1⟩,
  /- 18 -/ ⟨.fe_cmov, [.r 16, .r 17, .r 14], 1⟩,
  /- 19 -/ ⟨.fe_cmov, [.c .ONE, .r 15, .r 14], 1⟩],
  [.r 18, .r 19]⟩

def radicand : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_from_bytes, [.r 0], 1⟩,
  /- 3 -/ ⟨.fe_from_bytes, [.r 1], 1⟩,
  /- 4 -/ ⟨.nonzero, [.r 3], 1⟩,
  /- 5 -/ ⟨.fe_sqr, [.r 2], 1⟩,
  /- 6 -/ ⟨.abscissa, [.r 5], 2⟩,
  /- 8 -/ ⟨.fe_sqr, [.r 4], 1⟩,
  /- 9 -/ ⟨.fe_mul, [.r 7, .r 8], 1⟩],
  [.r 2, .r 4, .r 5, .r 6, .r 9]⟩

def fourth_root_written : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.radicand, [.r 0, .r 1], 5⟩,
  /- 7 -/ ⟨.fe_sub, [.c .ONE, .r 6], 1⟩,
  /- 8 -/ ⟨.fe_sqr, [.r 7], 1⟩,
  /- 9 -/ ⟨.fe_mul_small, [.r 6, .n 16], 1⟩,
  /- 10 -/ ⟨.fe_add, [.r 8, .r 9], 1⟩,
  /- 11 -/ ⟨.fe_mul, [.r 6, .r 7], 1⟩,
  /- 12 -/ ⟨.fe_mul, [.c .FR_K, .r 11], 1⟩,
  /- 13 -/ ⟨.fe_sqr, [.r 10], 1⟩,
  /- 14 -/ ⟨.fe_mul, [.r 13, .r 10], 1⟩,
  /- 15 -/ ⟨.fe_mul, [.r 8, .r 7], 1⟩,
  /- 16 -/ ⟨.fe_mul, [.r 12, .r 15], 1⟩,
  /- 17 -/ ⟨.fe_add, [.r 14, .r 16], 1⟩,
  /- 18 -/ ⟨.fe_mul, [.c .FR_B, .r 17], 1⟩,
  /- 19 -/ ⟨.fe_mul, [.r 6, .r 18], 1⟩,
  /- 20 -/ ⟨.fe_mul, [.r 19, .r 18], 1⟩,
  /- 21 -/ ⟨.pow_m7d8, [.r 20], 1⟩,
  /- 22 -/ ⟨.fe_mul, [.r 21, .r 19], 1⟩,
  /- 23 -/ ⟨.fe_sqr, [.r 22], 1⟩,
  /- 24 -/ ⟨.fe_mul, [.r 23, .r 18], 1⟩,
  /- 25 -/ ⟨.is_root, [.r 24, .r 6], 1⟩,
  /- 26 -/ ⟨.fe_is_odd, [.r 2], 1⟩,
  /- 27 -/ ⟨.fe_cneg, [.r 22, .r 26], 1⟩,
  /- 28 -/ ⟨.other_numerator, [.r 4], 1⟩,
  /- 29 -/ ⟨.fe_cmov, [.r 28, .r 5, .r 25], 1⟩,
  /- 30 -/ ⟨.fe_cmov, [.r 2, .c .ONE, .r 25], 1⟩,
  /- 31 -/ ⟨.fe_mul, [.r 30, .r 3], 1⟩,
  /- 32 -/ ⟨.fe_mul, [.r 29, .r 31], 1⟩,
  /- 33 -/ ⟨.fe_carry, [.r 24], 1⟩,
  /- 34 -/ ⟨.fe_sqr, [.r 30], 1⟩,
  /- 35 -/ ⟨.fe_mul, [.r 34, .r 31], 1⟩,
  /- 36 -/ ⟨.fe_mul_small, [.r 24, .n 4], 1⟩,
  /- 37 -/ ⟨.fe_add, [.r 7, .r 36], 1⟩,
  /- 38 -/ ⟨.fe_cmov, [.r 37, .c .ONE, .r 25], 1⟩,
  /- 39 -/ ⟨.fe_cmov, [.r 12, .c .ZERO, .r 25], 1⟩,
  /- 40 -/ ⟨.fe_sub, [.c .ONE, .r 24], 1⟩,
  /- 41 -/ ⟨.fe_mul, [.c .SQRT2, .r 40], 1⟩,
  /- 42 -/ ⟨.fe_add, [.c .ONE, .r 24], 1⟩,
  /- 43 -/ ⟨.fe_cmov, [.r 41, .r 42, .r 25], 1⟩,
  /- 44 -/ ⟨.fe_mul, [.r 43, .r 38], 1⟩,
  /- 45 -/ ⟨.fe_mul, [.r 27, .r 44], 1⟩,
  /- 46 -/ ⟨.fe_sqr, [.r 38], 1⟩,
  /- 47 -/ ⟨.fe_mul, [.r 10, .r 46], 1⟩,
  /- 48 -/ ⟨.fe_mul, [.r 39, .r 7], 1⟩,
  /- 49 -/ ⟨.fe_add, [.r 47, .r 48], 1⟩,
  /- 50 -/ ⟨.fe_mul, [.r 49, .r 45], 1⟩,
  /- 51 -/ ⟨.fe_mul, [.r 46, .r 38], 1⟩,
  /- 52 -/ ⟨.fe_sub, [.r 51, .r 39], 1⟩,
  /- 53 -/ ⟨.fe_sqr, [.r 44], 1⟩,
  /- 54 -/ ⟨.fe_mul, [.r 24, .r 53], 1⟩,
  /- 55 -/ ⟨.fe_mul, [.c .FR_BINV, .r 54], 1⟩,
  /- 56 -/ ⟨.fe_mul, [.r 55, .r 45], 1⟩,
  /- 57 -/ ⟨.point_add, [.r 32, .r 33, .r 35, .r 50, .r 52, .r 56], 3⟩],
  [.r 57, .r 58, .r 59]⟩

def second_radicand : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_sub, [.c .ONE, .r 0], 1⟩,
  /- 2 -/ ⟨.fe_sqr, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_mul_small, [.r 0, .n 16], 1⟩,
  /- 4 -/ ⟨.fe_add, [.r 2, .r 3], 1⟩,
  /- 5 -/ ⟨.fe_sub, [.r 1, .r 2], 1⟩,
  /- 6 -/ ⟨.fe_mul, [.r 5, .c .FR_K], 1⟩,
  /- 7 -/ ⟨.fe_mul, [.r 6, .r 1], 1⟩,
  /- 8 -/ ⟨.fe_sqr, [.r 4], 1⟩,
  /- 9 -/ ⟨.fe_mul, [.r 8, .r 4], 1⟩,
  /- 10 -/ ⟨.fe_mul, [.r 7, .r 2], 1⟩,
  /- 11 -/ ⟨.fe_add, [.r 9, .r 10], 1⟩],
  [.r 1, .r 4, .r 6, .r 7, .r 11]⟩

def first_point : Prog Key Cst := ⟨6, [
  /- 6 -/ ⟨.fe_cmov, [.r 0, .c .ONE, .r 5], 1⟩,
  /- 7 -/ ⟨.fe_mul, [.r 6, .r 4], 1⟩,
  /- 8 -/ ⟨.other_numerator, [.r 1], 1⟩,
  /- 9 -/ ⟨.fe_cmov, [.r 8, .r 2, .r 5], 1⟩,
  /- 10 -/ ⟨.fe_mul, [.r 9, .r 7], 1⟩,
  /- 11 -/ ⟨.fe_carry, [.r 3], 1⟩,
  /- 12 -/ ⟨.fe_cmov, [.r 1, .c .ONE, .r 5], 1⟩,
  /- 13 -/ ⟨.fe_mul, [.r 12, .r 7], 1⟩],
  [.r 10, .r 11, .r 13]⟩

def fourth_root_shared (w : Which) : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.radicand, [.r 0, .r 1], 5⟩,
  /- 7 -/ ⟨.second_radicand, [.r 6], 5⟩,
  /- 12 -/ ⟨.fe_mul, [.r 6, .r 11], 1⟩,
  /- 13 -/ ⟨.fe_mul, [.r 12, .r 11], 1⟩,
  /- 14 -/ ⟨.pow_m7d8, [.r 13], 1⟩,
  /- 15 -/ ⟨.fe_mul, [.r 14, .r 12], 1⟩,
  /- 16 -/ ⟨.fe_sqr, [.r 15], 1⟩,
  /- 17 -/ ⟨.fe_mul, [.r 16, .r 11], 1⟩,
  /- 18 -/ ⟨.is_root, [.r 17, .r 6], 1⟩,
  /- 19 -/ ⟨.fe_is_odd, [.r 2], 1⟩,
  /- 20 -/ ⟨.fe_cneg, [.r 15, .r 19], 1⟩,
  /- 21 -/ ⟨.fe_cneg, [.r 17, .b (w.pick false true)], 1⟩,
  /- 22 -/ ⟨.fe_carry, [.r 21], 1⟩,
  /- 23 -/ ⟨.first_point, [.r 2, .r 4, .r 5, .r 22, .r 3, .r 18], 3⟩,
  /- 26 -/ ⟨.fe_mul_small, [.r 22, .n 4], 1⟩,
  /- 27 -/ ⟨.fe_add, [.r 7, .r 26], 1⟩,
  /- 28 -/ ⟨.fe_cmov, [.r 27, .c .ONE, .r 18], 1⟩,
  /- 29 -/ ⟨.fe_sqr, [.r 28], 1⟩,
  /- 30 -/ ⟨.fe_sub, [.c .ONE, .r 22], 1⟩,
  /- 31 -/ ⟨.fe_add, [.c .ONE, .r 22], 1⟩,
  /- 32 -/ ⟨.fe_cmov, [.r 30, .r 31, .r 18], 1⟩,
  /- 33 -/ ⟨.fe_mul, [.r 32, .r 28], 1⟩,
  /- 34 -/ ⟨.fe_mul, [.r 20, .r 33], 1⟩,
  /- 35 -/ ⟨.fe_cmov, [.c .FR_KM, .c .FR_KP, .r 18], 1⟩,
  /- 36 -/ ⟨.fe_mul, [.r 34, .r 35], 1⟩,
  /- 37 -/ ⟨.fe_mul, [.r 8, .r 29], 1⟩,
  /- 38 -/ ⟨.fe_cmov, [.r 10, .c .ZERO, .r 18], 1⟩,
  /- 39 -/ ⟨.fe_add, [.r 37, .r 38], 1⟩,
  /- 40 -/ ⟨.fe_mul, [.r 39, .r 36], 1⟩,
  /- 41 -/ ⟨.fe_mul, [.r 29, .r 28], 1⟩,
  /- 42 -/ ⟨.fe_cmov, [.r 9, .c .ZERO, .r 18], 1⟩,
  /- 43 -/ ⟨.fe_sub, [.r 41, .r 42], 1⟩,
  /- 44 -/ ⟨.fe_sqr, [.r 36], 1⟩,
  /- 45 -/ ⟨.fe_mul, [.r 44, .r 36], 1⟩,
  /- 46 -/ ⟨.fe_mul, [.r 45, .r 11], 1⟩,
  /- 47 -/ ⟨.point_add, [.r 23, .r 24, .r 25, .r 40, .r 43, .r 46], 3⟩],
  [.r 47, .r 48, .r 49]⟩

def forward_begin : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.radicand, [.r 0, .r 1], 5⟩,
  /- 7 -/ ⟨.second_radicand, [.r 6], 5⟩,
  /- 12 -/ ⟨.fe_mul, [.r 6, .r 11], 1⟩,
  /- 13 -/ ⟨.fe_sqr, [.r 11], 1⟩,
  /- 14 -/ ⟨.fe_mul, [.r 6, .r 13], 1⟩],
  [.r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9, .r 11, .r 12, .r 13, .r 14]⟩

def forward_end (w : Which) : Prog Key Cst := ⟨13, [
  /- 13 -/ ⟨.fe_sqr, [.r 12], 1⟩,
  /- 14 -/ ⟨.is_root, [.r 13, .r 11], 1⟩,
  /- 15 -/ ⟨.fe_is_odd, [.r 0], 1⟩,
  /- 16 -/ ⟨.fe_cneg, [.r 12, .r 15], 1⟩,
  /- 17 -/ ⟨.fe_cneg, [.r 13, .b (w.pick false true)], 1⟩,
  /- 18 -/ ⟨.fe_mul, [.r 1, .r 8], 1⟩,
  /- 19 -/ ⟨.first_point, [.r 0, .r 2, .r 3, .r 17, .r 18, .r 14], 3⟩,
  /- 22 -/ ⟨.fe_mul_small, [.r 17, .n 4], 1⟩,
  /- 23 -/ ⟨.fe_sub, [.r 8, .r 9], 1⟩,
  /- 24 -/ ⟨.fe_add, [.r 23, .r 22], 1⟩,
  /- 25 -/ ⟨.fe_cmov, [.r 24, .r 8, .r 14], 1⟩,
  /- 26 -/ ⟨.fe_sqr, [.r 25], 1⟩,
  /- 27 -/ ⟨.fe_cmov, [.r 7, .c .ZERO, .r 14], 1⟩,
  /- 28 -/ ⟨.fe_mul, [.r 27, .r 10], 1⟩,
  /- 29 -/ ⟨.fe_add, [.r 9, .r 17], 1⟩,
  /- 30 -/ ⟨.triple, [.r 29], 1⟩,
  /- 31 -/ ⟨.fe_mul, [.r 4, .r 17], 1⟩,
  /- 32 -/ ⟨.fe_add, [.r 30, .r 31], 1⟩,
  /- 33 -/ ⟨.fe_cmov, [.r 32, .r 17, .r 14], 1⟩,
  /- 34 -/ ⟨.fe_add, [.r 8, .r 33], 1⟩,
  /- 35 -/ ⟨.fe_mul, [.r 16, .r 34], 1⟩,
  /- 36 -/ ⟨.fe_cmov, [.c .FR_KM, .c .FR_KP, .r 14], 1⟩,
  /- 37 -/ ⟨.fe_mul, [.r 35, .r 36], 1⟩,
  /- 38 -/ ⟨.fe_mul, [.r 6, .r 26], 1⟩,
  /- 39 -/ ⟨.fe_mul, [.r 28, .r 5], 1⟩,
  /- 40 -/ ⟨.fe_add, [.r 38, .r 39], 1⟩,
  /- 41 -/ ⟨.fe_mul, [.r 40, .r 8], 1⟩,
  /- 42 -/ ⟨.fe_mul, [.r 41, .r 37], 1⟩,
  /- 43 -/ ⟨.fe_mul, [.r 26, .r 25], 1⟩,
  /- 44 -/ ⟨.fe_mul, [.r 28, .r 8], 1⟩,
  /- 45 -/ ⟨.fe_sub, [.r 43, .r 44], 1⟩,
  /- 46 -/ ⟨.fe_mul, [.r 45, .r 10], 1⟩,
  /- 47 -/ ⟨.fe_sqr, [.r 37], 1⟩,
  /- 48 -/ ⟨.fe_mul, [.r 47, .r 37], 1⟩,
  /- 49 -/ ⟨.point_add, [.r 19, .r 20, .r 21, .r 42, .r 46, .r 48], 3⟩],
  [.r 49, .r 50, .r 51]⟩

def fourth_root_forward : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.forward_begin, [.r 0, .r 1], 12⟩,
  /- 14 -/ ⟨.pow_p1d8, [.r 13], 1⟩,
  /- 15 -/ ⟨.forward_end, [.r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9, .r 10, .r 11, .r 12, .r 13, .r 14], 3⟩],
  [.r 15, .r 16, .r 17]⟩

def fourth_root_forward_x2 : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.forward_begin, [.r 0, .r 1], 12⟩,
  /- 16 -/ ⟨.forward_begin, [.r 2, .r 3], 12⟩,
  /- 28 -/ ⟨.pow2_p1d8, [.r 15, .r 27], 2⟩,
  /- 30 -/ ⟨.forward_end, [.r 4, .r 5, .r 6, .r 7, .r 8, .r 9, .r 10, .r 11, .r 12, .r 13, .r 14, .r 15, .r 28], 3⟩,
  /- 33 -/ ⟨.forward_end, [.r 16, .r 17, .r 18, .r 19, .r 20, .r 21, .r 22, .r 23, .r 24, .r 25, .r 26, .r 27, .r 29], 3⟩],
  [.r 30, .r 31, .r 32, .r 33, .r 34, .r 35]⟩

def fourth_root_inverse_in_power (w : Which) : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_from_bytes, [.r 0], 1⟩,
  /- 3 -/ ⟨.fe_from_bytes, [.r 1], 1⟩,
  /- 4 -/ ⟨.nonzero, [.r 3], 1⟩,
  /- 5 -/ ⟨.fe_sqr, [.r 2], 1⟩,
  /- 6 -/ ⟨.fe_sqr, [.r 5], 1⟩,
  /- 7 -/ ⟨.fe_add, [.r 6, .c .FA_H1], 1⟩,
  /- 8 -/ ⟨.fe_add, [.r 5, .c .FA_H2], 1⟩,
  /- 9 -/ ⟨.fe_mul, [.r 7, .r 8], 1⟩,
  /- 10 -/ ⟨.fe_add, [.r 9, .c .FA_H0], 1⟩,
  /- 11 -/ ⟨.fe_mul, [.r 10, .r 4], 1⟩,
  /- 12 -/ ⟨.fe_mul, [.r 11, .r 4], 1⟩,
  /- 13 -/ ⟨.fe_mul, [.r 12, .c .FA_ETA3], 1⟩,
  /- 14 -/ ⟨.fe_sqr, [.r 13], 1⟩,
  /- 15 -/ ⟨.fe_sub, [.r 13, .r 14], 1⟩,
  /- 16 -/ ⟨.fe_carry, [.r 15], 1⟩,
  /- 17 -/ ⟨.fe_sub, [.c .ONE, .r 13], 1⟩,
  /- 18 -/ ⟨.fe_sub, [.r 17, .r 16], 1⟩,
  /- 19 -/ ⟨.fe_carry, [.r 18], 1⟩,
  /- 20 -/ ⟨.fe_mul, [.r 13, .r 19], 1⟩,
  /- 21 -/ ⟨.fe_add, [.r 20, .r 13], 1⟩,
  /- 22 -/ ⟨.fe_sub, [.r 21, .r 16], 1⟩,
  /- 23 -/ ⟨.fe_sub, [.r 22, .r 16], 1⟩,
  /- 24 -/ ⟨.fe_mul_small, [.r 13, .n 16], 1⟩,
  /- 25 -/ ⟨.fe_add, [.r 19, .r 24], 1⟩,
  /- 26 -/ ⟨.fe_mul, [.r 20, .c .FR_K], 1⟩,
  /- 27 -/ ⟨.fe_sqr, [.r 19], 1⟩,
  /- 28 -/ ⟨.fe_add, [.r 27, .r 26], 1⟩,
  /- 29 -/ ⟨.fe_mul_small, [.r 14, .n 256], 1⟩,
  /- 30 -/ ⟨.fe_sub, [.r 28, .r 29], 1⟩,
  /- 31 -/ ⟨.triple, [.r 29], 1⟩,
  /- 32 -/ ⟨.fe_add, [.r 28, .r 31], 1⟩,
  /- 33 -/ ⟨.fe_mul_small, [.r 20, .n 48], 1⟩,
  /- 34 -/ ⟨.fe_add, [.r 32, .r 33], 1⟩,
  /- 35 -/ ⟨.fe_mul, [.r 19, .r 34], 1⟩,
  /- 36 -/ ⟨.fe_mul_small, [.r 23, .n 4096], 1⟩,
  /- 37 -/ ⟨.fe_add, [.r 35, .r 36], 1⟩,
  /- 38 -/ ⟨.fe_add, [.r 5, .c .FA_X0], 1⟩,
  /- 39 -/ ⟨.fe_mul, [.r 38, .r 13], 1⟩,
  /- 40 -/ ⟨.fe_mul, [.r 25, .c .FA_W2], 1⟩,
  /- 41 -/ ⟨.fe_mul_small, [.r 39, .n 8], 1⟩,
  /- 42 -/ ⟨.fe_sub, [.r 40, .r 41], 1⟩,
  /- 43 -/ ⟨.fe_add, [.r 38, .r 39], 1⟩,
  /- 44 -/ ⟨.fe_mul_small, [.r 43, .n 4], 1⟩,
  /- 45 -/ ⟨.fe_neg, [.r 44], 1⟩,
  /- 46 -/ ⟨.fe_sqr, [.r 42], 1⟩,
  /- 47 -/ ⟨.fe_sqr, [.r 45], 1⟩,
  /- 48 -/ ⟨.fe_mul, [.r 13, .r 47], 1⟩,
  /- 49 -/ ⟨.fe_sub, [.r 46, .r 48], 1⟩,
  /- 50 -/ ⟨.fe_mul, [.r 17, .r 49], 1⟩,
  /- 51 -/ ⟨.fe_mul, [.r 5, .c .FA_X1], 1⟩,
  /- 52 -/ ⟨.fe_sub, [.r 51, .c .FA_ETA], 1⟩,
  /- 53 -/ ⟨.fe_cneg, [.r 5, .b (w.pick false true)], 1⟩,
  /- 54 -/ ⟨.fe_add, [.r 23, .r 13], 1⟩,
  /- 55 -/ ⟨.fe_mul_small, [.r 54, .n 48], 1⟩,
  /- 56 -/ ⟨.fe_mul_small, [.r 14, .n 160], 1⟩,
  /- 57 -/ ⟨.fe_add, [.r 55, .r 56], 1⟩,
  /- 58 -/ ⟨.fe_mul, [.r 52, .r 57], 1⟩,
  /- 59 -/ ⟨.fe_mul, [.r 53, .r 30], 1⟩,
  /- 60 -/ ⟨.fe_add, [.r 58, .r 59], 1⟩,
  /- 61 -/ ⟨.fe_mul, [.r 53, .r 25], 1⟩,
  /- 62 -/ ⟨.fe_mul, [.r 52, .r 19], 1⟩,
  /- 63 -/ ⟨.fe_sub, [.r 61, .r 62], 1⟩,
  /- 64 -/ ⟨.fe_mul_small, [.r 63, .n 8], 1⟩,
  /- 65 -/ ⟨.fe_sqr, [.r 60], 1⟩,
  /- 66 -/ ⟨.fe_sqr, [.r 64], 1⟩,
  /- 67 -/ ⟨.fe_mul, [.r 20, .r 66], 1⟩,
  /- 68 -/ ⟨.fe_add, [.r 65, .r 67], 1⟩,
  /- 69 -/ ⟨.fe_add, [.r 14, .r 13], 1⟩,
  /- 70 -/ ⟨.fe_mul_small, [.r 69, .n 15], 1⟩,
  /- 71 -/ ⟨.fe_add, [.r 70, .r 23], 1⟩,
  /- 72 -/ ⟨.fe_add, [.r 71, .c .ONE], 1⟩,
  /- 73 -/ ⟨.fe_mul, [.r 2, .r 72], 1⟩,
  /- 74 -/ ⟨.fe_mul, [.r 68, .r 73], 1⟩,
  /- 75 -/ ⟨.fe_mul, [.r 50, .r 74], 1⟩,
  /- 76 -/ ⟨.fe_sqr, [.r 75], 1⟩,
  /- 77 -/ ⟨.fe_mul, [.r 37, .r 76], 1⟩,
  /- 78 -/ ⟨.fe_sqr, [.r 76], 1⟩,
  /- 79 -/ ⟨.fe_mul, [.r 78, .r 13], 1⟩,
  /- 80 -/ ⟨.fe_mul, [.r 79, .r 77], 1⟩,
  /- 81 -/ ⟨.fe_mul, [.r 80, .r 77], 1⟩,
  /- 82 -/ ⟨.pow_m7d8, [.r 81], 1⟩,
  /- 83 -/ ⟨.fe_mul, [.r 82, .r 80], 1⟩,
  /- 84 -/ ⟨.fe_mul, [.r 83, .r 37], 1⟩,
  /- 85 -/ ⟨.fe_mul, [.r 84, .r 83], 1⟩,
  /- 86 -/ ⟨.is_root, [.r 85, .r 13], 1⟩,
  /- 87 -/ ⟨.fe_cneg, [.r 85, .b (w.pick false true)], 1⟩,
  /- 88 -/ ⟨.fe_carry, [.r 87], 1⟩,
  /- 89 -/ ⟨.fe_sqr, [.r 77], 1⟩,
  /- 90 -/ ⟨.fe_mul, [.r 82, .r 89], 1⟩,
  /- 91 -/ ⟨.fe_mul, [.r 90, .r 83], 1⟩,
  /- 92 -/ ⟨.fe_mul, [.r 91, .r 75], 1⟩,
  /- 93 -/ ⟨.fe_is_odd, [.r 2], 1⟩,
  /- 94 -/ ⟨.fe_cneg, [.r 84, .r 93], 1⟩,
  /- 95 -/ ⟨.fe_mul, [.r 13, .r 88], 1⟩,
  /- 96 -/ ⟨.fe_sub, [.r 95, .r 13], 1⟩,
  /- 97 -/ ⟨.triple, [.r 96], 1⟩,
  /- 98 -/ ⟨.fe_sub, [.r 97, .r 14], 1⟩,
  /- 99 -/ ⟨.fe_cmov, [.r 98, .r 13, .r 86], 1⟩,
  /- 100 -/ ⟨.fe_add, [.r 88, .r 99], 1⟩,
  /- 101 -/ ⟨.triple, [.r 13], 1⟩,
  /- 102 -/ ⟨.fe_cmov, [.r 101, .c .ZERO, .r 86], 1⟩,
  /- 103 -/ ⟨.fe_add, [.c .ONE, .r 102], 1⟩,
  /- 104 -/ ⟨.triple, [.r 88], 1⟩,
  /- 105 -/ ⟨.fe_add, [.r 104, .r 95], 1⟩,
  /- 106 -/ ⟨.fe_carry, [.r 105], 1⟩,
  /- 107 -/ ⟨.fe_cmov, [.r 106, .r 88, .r 86], 1⟩,
  /- 108 -/ ⟨.fe_cmov, [.r 60, .r 42, .r 86], 1⟩,
  /- 109 -/ ⟨.fe_sub, [.r 88, .r 95], 1⟩,
  /- 110 -/ ⟨.fe_cmov, [.r 109, .r 88, .r 86], 1⟩,
  /- 111 -/ ⟨.fe_cmov, [.r 64, .r 45, .r 86], 1⟩,
  /- 112 -/ ⟨.fe_mul, [.r 110, .r 111], 1⟩,
  /- 113 -/ ⟨.fe_add, [.r 108, .r 112], 1⟩,
  /- 114 -/ ⟨.fe_add, [.r 103, .r 107], 1⟩,
  /- 115 -/ ⟨.fe_add, [.r 114, .r 114], 1⟩,
  /- 116 -/ ⟨.fe_cmov, [.r 50, .r 74, .r 86], 1⟩,
  /- 117 -/ ⟨.fe_mul, [.r 92, .r 116], 1⟩,
  /- 118 -/ ⟨.fe_cmov, [.c .FA_IM, .c .FA_IP, .r 86], 1⟩,
  /- 119 -/ ⟨.fe_mul, [.r 117, .r 118], 1⟩,
  /- 120 -/ ⟨.fe_sub, [.r 103, .r 107], 1⟩,
  /- 121 -/ ⟨.fe_sub, [.r 108, .r 112], 1⟩,
  /- 122 -/ ⟨.fe_mul, [.r 120, .r 121], 1⟩,
  /- 123 -/ ⟨.fe_mul, [.r 119, .r 122], 1⟩,
  /- 124 -/ ⟨.fe_mul_small, [.r 19, .n 12], 1⟩,
  /- 125 -/ ⟨.fe_mul_small, [.r 13, .n 64], 1⟩,
  /- 126 -/ ⟨.fe_sub, [.r 124, .r 125], 1⟩,
  /- 127 -/ ⟨.fe_mul, [.r 88, .r 126], 1⟩,
  /- 128 -/ ⟨.fe_add, [.r 127, .r 19], 1⟩,
  /- 129 -/ ⟨.fe_sub, [.r 128, .r 20], 1⟩,
  /- 130 -/ ⟨.fe_mul_small, [.r 16, .n 48], 1⟩,
  /- 131 -/ ⟨.fe_sub, [.r 129, .r 130], 1⟩,
  /- 132 -/ ⟨.fe_mul, [.r 16, .c .FR_K], 1⟩,
  /- 133 -/ ⟨.fe_sub, [.r 131, .r 132], 1⟩,
  /- 134 -/ ⟨.fe_cmov, [.r 133, .c .ONE, .r 86], 1⟩,
  /- 135 -/ ⟨.fe_mul, [.r 94, .r 134], 1⟩,
  /- 136 -/ ⟨.fe_cmov, [.r 52, .r 38, .r 86], 1⟩,
  /- 137 -/ ⟨.fe_mul, [.r 2, .r 5], 1⟩,
  /- 138 -/ ⟨.fe_cmov, [.r 137, .c .FA_W3, .r 86], 1⟩,
  /- 139 -/ ⟨.fe_mul, [.r 100, .r 115], 1⟩,
  /- 140 -/ ⟨.fe_add, [.r 139, .r 139], 1⟩,
  /- 141 -/ ⟨.fe_add, [.r 140, .r 140], 1⟩,
  /- 142 -/ ⟨.fe_cmov, [.r 141, .r 140, .r 86], 1⟩,
  /- 143 -/ ⟨.fe_mul, [.r 11, .r 115], 1⟩,
  /- 144 -/ ⟨.fe_mul, [.r 143, .r 142], 1⟩,
  /- 145 -/ ⟨.fe_cmov, [.c .FA_MM, .c .FA_MP, .r 86], 1⟩,
  /- 146 -/ ⟨.fe_mul, [.r 144, .r 145], 1⟩,
  /- 147 -/ ⟨.fe_mul, [.r 135, .r 138], 1⟩,
  /- 148 -/ ⟨.fe_sub, [.r 147, .r 146], 1⟩,
  /- 149 -/ ⟨.fe_mul, [.r 148, .r 123], 1⟩,
  /- 150 -/ ⟨.fe_mul, [.r 113, .r 123], 1⟩,
  /- 151 -/ ⟨.fe_sqr, [.r 150], 1⟩,
  /- 152 -/ ⟨.fe_mul, [.r 88, .r 151], 1⟩,
  /- 153 -/ ⟨.fe_mul, [.r 136, .r 142], 1⟩,
  /- 154 -/ ⟨.fe_mul, [.r 153, .r 152], 1⟩,
  /- 155 -/ ⟨.fe_sqr, [.r 149], 1⟩,
  /- 156 -/ ⟨.fe_mul, [.r 113, .r 152], 1⟩,
  /- 157 -/ ⟨.fe_sub, [.r 155, .r 156], 1⟩,
  /- 158 -/ ⟨.fe_sub, [.r 157, .r 154], 1⟩,
  /- 159 -/ ⟨.fe_sub, [.r 158, .r 154], 1⟩,
  /- 160 -/ ⟨.fe_carry, [.r 159], 1⟩,
  /- 161 -/ ⟨.fe_sub, [.r 154, .r 160], 1⟩,
  /- 162 -/ ⟨.fe_mul, [.r 149, .r 161], 1⟩,
  /- 163 -/ ⟨.fe_mul, [.r 152, .r 150], 1⟩,
  /- 164 -/ ⟨.fe_mul, [.r 146, .r 163], 1⟩,
  /- 165 -/ ⟨.fe_sub, [.r 162, .r 164], 1⟩],
  [.r 160, .r 165]⟩

def sswu_begin (w : Which) : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_from_wide, [.r 0], 1⟩,
  /- 2 -/ ⟨.fe_sqr, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_mul_small, [.r 2, .n (w.pick 12 4)], 1⟩,
  /- 4 -/ ⟨.fe_neg, [.r 3], 1⟩,
  /- 5 -/ ⟨.fe_sqr, [.r 3], 1⟩,
  /- 6 -/ ⟨.fe_sub, [.r 5, .r 3], 1⟩,
  /- 7 -/ ⟨.fe_add, [.r 6, .c .ONE], 1⟩,
  /- 8 -/ ⟨.fe_mul, [.c .B, .r 7], 1⟩,
  /- 9 -/ ⟨.fe_is_zero, [.r 6], 1⟩,
  /- 10 -/ ⟨.fe_cmov, [.r 6, .c .SSWU_C1, .r 9], 1⟩,
  /- 11 -/ ⟨.triple, [.r 10], 1⟩,
  /- 12 -/ ⟨.fe_sqr, [.r 11], 1⟩,
  /- 13 -/ ⟨.fe_mul, [.r 12, .r 11], 1⟩,
  /- 14 -/ ⟨.triple, [.r 12], 1⟩,
  /- 15 -/ ⟨.fe_sqr, [.r 8], 1⟩,
  /- 16 -/ ⟨.fe_sub, [.r 15, .r 14], 1⟩,
  /- 17 -/ ⟨.fe_mul, [.r 16, .r 8], 1⟩,
  /- 18 -/ ⟨.fe_mul, [.c .B, .r 13], 1⟩,
  /- 19 -/ ⟨.fe_add, [.r 17, .r 18], 1⟩,
  /- 20 -/ ⟨.fe_mul, [.r 19, .r 13], 1⟩],
  [.r 1, .r 4, .r 8, .r 11, .r 12, .r 19, .r 13, .r 20]⟩

def sswu_root : Prog Key Cst := ⟨9, [
  /- 9 -/ ⟨.fe_mul, [.r 5, .r 8], 1⟩,
  /- 10 -/ ⟨.fe_sqr, [.r 9], 1⟩,
  /- 11 -/ ⟨.fe_mul, [.r 10, .r 6], 1⟩,
  /- 12 -/ ⟨.fe_equal, [.r 5, .r 11], 1⟩],
  [.r 9, .r 12]⟩

def sswu_end : Prog Key Cst := ⟨10, [
  /- 10 -/ ⟨.fe_mul, [.r 1, .r 2], 1⟩,
  /- 11 -/ ⟨.fe_cmov, [.r 10, .r 2, .r 9], 1⟩,
  /- 12 -/ ⟨.fe_mul, [.r 8, .c .SSWU_C2], 1⟩,
  /- 13 -/ ⟨.fe_mul, [.r 1, .r 0], 1⟩,
  /- 14 -/ ⟨.fe_mul, [.r 13, .r 12], 1⟩,
  /- 15 -/ ⟨.fe_cmov, [.r 14, .r 8, .r 9], 1⟩,
  /- 16 -/ ⟨.fe_is_odd, [.r 0], 1⟩,
  /- 17 -/ ⟨.fe_is_odd, [.r 15], 1⟩,
  /- 18 -/ ⟨.mask_xor, [.r 16, .r 17], 1⟩,
  /- 19 -/ ⟨.fe_cneg, [.r 15, .r 18], 1⟩],
  [.r 11, .r 19]⟩

def sswu_point : Prog Key Cst := ⟨9, [
  /- 9 -/ ⟨.sswu_root, [.r 0, .r 1, .r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8], 2⟩,
  /- 11 -/ ⟨.sswu_end, [.r 0, .r 1, .r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 9, .r 10], 2⟩,
  /- 13 -/ ⟨.fe_mul, [.r 12, .r 3], 1⟩,
  /- 14 -/ ⟨.fe_carry, [.r 3], 1⟩],
  [.r 11, .r 13, .r 14]⟩

def sswu_encode : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.sswu_begin, [.r 0], 8⟩,
  /- 9 -/ ⟨.pow_m3d4, [.r 8], 1⟩,
  /- 10 -/ ⟨.sswu_point, [.r 1, .r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9], 3⟩],
  [.r 10, .r 11, .r 12]⟩

def sswu_affine : Prog Key Cst := ⟨11, [
  /- 11 -/ ⟨.sswu_end, [.r 0, .r 1, .r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 9, .r 10], 2⟩,
  /- 13 -/ ⟨.mask_not, [.r 10], 1⟩,
  /- 14 -/ ⟨.fe_mul, [.r 8, .r 9], 1⟩,
  /- 15 -/ ⟨.fe_cneg, [.r 14, .r 13], 1⟩,
  /- 16 -/ ⟨.fe_mul, [.r 15, .r 4], 1⟩,
  /- 17 -/ ⟨.fe_mul, [.r 11, .r 16], 1⟩],
  [.r 17, .r 12]⟩

def sswu_encode_inverse_in_power : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.sswu_begin, [.r 0], 8⟩,
  /- 9 -/ ⟨.pow_m3d4, [.r 8], 1⟩,
  /- 10 -/ ⟨.sswu_root, [.r 1, .r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9], 2⟩,
  /- 12 -/ ⟨.sswu_affine, [.r 1, .r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9, .r 10, .r 11], 2⟩],
  [.r 12, .r 13]⟩

def sswu_hash : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_begin, [.r 0], 8⟩,
  /- 10 -/ ⟨.sswu_begin, [.r 1], 8⟩,
  /- 18 -/ ⟨.pow2_m3d4, [.r 9, .r 17], 2⟩,
  /- 20 -/ ⟨.sswu_point, [.r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9, .r 18], 3⟩,
  /- 23 -/ ⟨.sswu_point, [.r 10, .r 11, .r 12, .r 13, .r 14, .r 15, .r 16, .r 17, .r 19], 3⟩,
  /- 26 -/ ⟨.point_add, [.r 20, .r 21, .r 22, .r 23, .r 24, .r 25], 3⟩],
  [.r 26, .r 27, .r 28]⟩

def sswu_hash_serial : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_encode, [.r 0], 3⟩,
  /- 5 -/ ⟨.sswu_encode, [.r 1], 3⟩,
  /- 8 -/ ⟨.point_add, [.r 2, .r 3, .r 4, .r 5, .r 6, .r 7], 3⟩],
  [.r 8, .r 9, .r 10]⟩

def sswu_hash_inverse_in_power : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_begin, [.r 0], 8⟩,
  /- 10 -/ ⟨.sswu_begin, [.r 1], 8⟩,
  /- 18 -/ ⟨.fe_mul, [.r 4, .r 13], 1⟩,
  /- 19 -/ ⟨.fe_mul, [.r 18, .r 3], 1⟩,
  /- 20 -/ ⟨.fe_mul, [.r 12, .r 5], 1⟩,
  /- 21 -/ ⟨.fe_mul, [.r 20, .r 11], 1⟩,
  /- 22 -/ ⟨.fe_sub, [.r 18, .r 20], 1⟩,
  /- 23 -/ ⟨.fe_sub, [.r 18, .r 21], 1⟩,
  /- 24 -/ ⟨.fe_sub, [.r 19, .r 20], 1⟩,
  /- 25 -/ ⟨.fe_sub, [.r 19, .r 21], 1⟩,
  /- 26 -/ ⟨.fe_mul, [.r 22, .r 23], 1⟩,
  /- 27 -/ ⟨.fe_mul, [.r 24, .r 25], 1⟩,
  /- 28 -/ ⟨.fe_mul, [.r 26, .r 27], 1⟩,
  /- 29 -/ ⟨.fe_sqr, [.r 28], 1⟩,
  /- 30 -/ ⟨.fe_mul, [.r 9, .r 29], 1⟩,
  /- 31 -/ ⟨.pow2_m3d4, [.r 30, .r 17], 2⟩,
  /- 33 -/ ⟨.fe_mul, [.r 31, .r 28], 1⟩,
  /- 34 -/ ⟨.sswu_root, [.r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9, .r 33], 2⟩,
  /- 36 -/ ⟨.sswu_root, [.r 10, .r 11, .r 12, .r 13, .r 14, .r 15, .r 16, .r 17, .r 32], 2⟩,
  /- 38 -/ ⟨.sswu_affine, [.r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9, .r 33, .r 34, .r 35], 2⟩,
  /- 40 -/ ⟨.sswu_affine, [.r 10, .r 11, .r 12, .r 13, .r 14, .r 15, .r 16, .r 17, .r 32, .r 36, .r 37], 2⟩,
  /- 42 -/ ⟨.fe_mul, [.r 31, .r 34], 1⟩,
  /- 43 -/ ⟨.fe_mul, [.r 42, .r 8], 1⟩,
  /- 44 -/ ⟨.mask_not, [.r 35], 1⟩,
  /- 45 -/ ⟨.fe_cneg, [.r 43, .r 44], 1⟩,
  /- 46 -/ ⟨.fe_cmov, [.r 26, .r 27, .r 35], 1⟩,
  /- 47 -/ ⟨.fe_mul, [.r 45, .r 46], 1⟩,
  /- 48 -/ ⟨.fe_cmov, [.r 24, .r 22, .r 35], 1⟩,
  /- 49 -/ ⟨.fe_cmov, [.r 25, .r 23, .r 35], 1⟩,
  /- 50 -/ ⟨.fe_cmov, [.r 48, .r 49, .r 37], 1⟩,
  /- 51 -/ ⟨.fe_mul, [.r 47, .r 50], 1⟩,
  /- 52 -/ ⟨.fe_mul, [.r 5, .r 13], 1⟩,
  /- 53 -/ ⟨.fe_mul, [.r 51, .r 52], 1⟩,
  /- 54 -/ ⟨.fe_carry, [.r 39], 1⟩,
  /- 55 -/ ⟨.fe_carry, [.r 41], 1⟩,
  /- 56 -/ ⟨.fe_sub, [.r 54, .r 55], 1⟩,
  /- 57 -/ ⟨.fe_mul, [.r 56, .r 53], 1⟩,
  /- 58 -/ ⟨.fe_sqr, [.r 57], 1⟩,
  /- 59 -/ ⟨.fe_sub, [.r 58, .r 38], 1⟩,
  /- 60 -/ ⟨.fe_sub, [.r 59, .r 40], 1⟩,
  /- 61 -/ ⟨.fe_carry, [.r 60], 1⟩,
  /- 62 -/ ⟨.fe_sub, [.r 38, .r 61], 1⟩,
  /- 63 -/ ⟨.fe_mul, [.r 57, .r 62], 1⟩,
  /- 64 -/ ⟨.fe_sub, [.r 63, .r 54], 1⟩,
  /- 65 -/ ⟨.fe_is_zero, [.r 28], 1⟩,
  /- 66 -/ ⟨.fe_cmov, [.r 61, .c .ZERO, .r 65], 1⟩,
  /- 67 -/ ⟨.fe_cmov, [.r 64, .c .ZERO, .r 65], 1⟩],
  [.r 66, .r 67]⟩

def sswu_numerators : Prog Key Cst := ⟨10, [
  /- 10 -/ ⟨.is_root, [.r 9, .r 8], 1⟩,
  /- 11 -/ ⟨.fe_mul, [.r 1, .r 2], 1⟩,
  /- 12 -/ ⟨.fe_cmov, [.r 11, .r 2, .r 10], 1⟩,
  /- 13 -/ ⟨.fe_mul, [.r 9, .c .SSWU_C2], 1⟩,
  /- 14 -/ ⟨.fe_mul, [.r 1, .r 0], 1⟩,
  /- 15 -/ ⟨.fe_mul, [.r 14, .r 13], 1⟩,
  /- 16 -/ ⟨.fe_cmov, [.r 15, .r 9, .r 10], 1⟩],
  [.r 12, .r 16]⟩

def sswu_scale : Prog Key Cst := ⟨11, [
  /- 11 -/ ⟨.fe_mul, [.r 8, .r 10], 1⟩,
  /- 12 -/ ⟨.fe_sqr, [.r 10], 1⟩,
  /- 13 -/ ⟨.fe_mul, [.r 9, .r 12], 1⟩,
  /- 14 -/ ⟨.fe_is_odd, [.r 0], 1⟩,
  /- 15 -/ ⟨.fe_is_odd, [.r 13], 1⟩,
  /- 16 -/ ⟨.mask_xor, [.r 14, .r 15], 1⟩],
  [.r 11, .r 13, .r 16]⟩

def sswu_hash_forward : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_begin, [.r 0], 8⟩,
  /- 10 -/ ⟨.sswu_begin, [.r 1], 8⟩,
  /- 18 -/ ⟨.fe_mul, [.r 7, .r 5], 1⟩,
  /- 19 -/ ⟨.fe_mul, [.r 15, .r 13], 1⟩,
  /- 20 -/ ⟨.pow2_p1d4, [.r 18, .r 19], 2⟩,
  /- 22 -/ ⟨.sswu_numerators, [.r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9, .r 18, .r 20], 2⟩,
  /- 24 -/ ⟨.sswu_numerators, [.r 10, .r 11, .r 12, .r 13, .r 14, .r 15, .r 16, .r 17, .r 19, .r 21], 2⟩,
  /- 26 -/ ⟨.fe_mul, [.r 22, .r 13], 1⟩,
  /- 27 -/ ⟨.fe_mul, [.r 24, .r 5], 1⟩,
  /- 28 -/ ⟨.fe_sub, [.r 26, .r 27], 1⟩,
  /- 29 -/ ⟨.fe_is_zero, [.r 28], 1⟩,
  /- 30 -/ ⟨.fe_add, [.r 23, .r 23], 1⟩,
  /- 31 -/ ⟨.fe_cmov, [.r 28, .r 30, .r 29], 1⟩,
  /- 32 -/ ⟨.fe_mul, [.r 5, .r 13], 1⟩,
  /- 33 -/ ⟨.fe_mul, [.r 32, .r 31], 1⟩,
  /- 34 -/ ⟨.fe_inv, [.r 33], 1⟩,
  /- 35 -/ ⟨.fe_mul, [.r 34, .r 31], 1⟩,
  /- 36 -/ ⟨.fe_mul, [.r 34, .r 32], 1⟩,
  /- 37 -/ ⟨.fe_mul, [.r 35, .r 13], 1⟩,
  /- 38 -/ ⟨.fe_mul, [.r 35, .r 5], 1⟩,
  /- 39 -/ ⟨.sswu_scale, [.r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .r 9, .r 22, .r 23, .r 37], 3⟩,
  /- 42 -/ ⟨.sswu_scale, [.r 10, .r 11, .r 12, .r 13, .r 14, .r 15, .r 16, .r 17, .r 24, .r 25, .r 38], 3⟩,
  /- 45 -/ ⟨.fe_cneg, [.r 40, .r 41], 1⟩,
  /- 46 -/ ⟨.fe_cneg, [.r 43, .r 44], 1⟩,
  /- 47 -/ ⟨.fe_carry, [.r 45], 1⟩,
  /- 48 -/ ⟨.fe_carry, [.r 46], 1⟩,
  /- 49 -/ ⟨.fe_sqr, [.r 39], 1⟩,
  /- 50 -/ ⟨.fe_sub, [.r 49, .c .ONE], 1⟩,
  /- 51 -/ ⟨.triple, [.r 50], 1⟩,
  /- 52 -/ ⟨.fe_cneg, [.r 51, .r 41], 1⟩,
  /- 53 -/ ⟨.fe_sub, [.r 47, .r 48], 1⟩,
  /- 54 -/ ⟨.fe_cmov, [.r 53, .r 52, .r 29], 1⟩,
  /- 55 -/ ⟨.fe_cmov, [.r 32, .r 6, .r 29], 1⟩,
  /- 56 -/ ⟨.fe_mul, [.r 54, .r 55], 1⟩,
  /- 57 -/ ⟨.fe_mul, [.r 56, .r 36], 1⟩,
  /- 58 -/ ⟨.fe_sqr, [.r 57], 1⟩,
  /- 59 -/ ⟨.fe_sub, [.r 58, .r 39], 1⟩,
  /- 60 -/ ⟨.fe_sub, [.r 59, .r 42], 1⟩,
  /- 61 -/ ⟨.fe_carry, [.r 60], 1⟩,
  /- 62 -/ ⟨.fe_sub, [.r 39, .r 61], 1⟩,
  /- 63 -/ ⟨.fe_mul, [.r 57, .r 62], 1⟩,
  /- 64 -/ ⟨.fe_sub, [.r 63, .r 47], 1⟩,
  /- 65 -/ ⟨.fe_add, [.r 47, .r 48], 1⟩,
  /- 66 -/ ⟨.fe_is_zero, [.r 65], 1⟩,
  /- 67 -/ ⟨.mask_and, [.r 29, .r 66], 1⟩,
  /- 68 -/ ⟨.fe_cmov, [.r 61, .c .ZERO, .r 67], 1⟩,
  /- 69 -/ ⟨.fe_cmov, [.r 64, .c .ZERO, .r 67], 1⟩],
  [.r 68, .r 69]⟩

def total_begin : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_from_bytes, [.r 0], 1⟩,
  /- 2 -/ ⟨.fe_sqr, [.r 1], 1⟩,
  /- 3 -/ ⟨.abscissa, [.r 2], 2⟩],
  [.r 1, .r 2, .r 3, .r 4]⟩

def total_end : Prog Key Cst := ⟨5, [
  /- 5 -/ ⟨.is_root, [.r 4, .r 3], 1⟩,
  /- 6 -/ ⟨.fe_is_odd, [.r 0], 1⟩,
  /- 7 -/ ⟨.mask_and, [.r 5, .r 6], 1⟩,
  /- 8 -/ ⟨.mask_not, [.r 5], 1⟩,
  /- 9 -/ ⟨.fe_cneg, [.r 4, .r 7], 1⟩,
  /- 10 -/ ⟨.assemble, [.r 0, .r 1, .r 2, .r 9, .r 8], 3⟩],
  [.r 10, .r 11, .r 12]⟩

def total_branch : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.total_begin, [.r 0], 4⟩,
  /- 5 -/ ⟨.pow_p1d4, [.r 4], 1⟩,
  /- 6 -/ ⟨.total_end, [.r 1, .r 2, .r 3, .r 4, .r 5], 3⟩],
  [.r 6, .r 7, .r 8]⟩

def total_twice : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.total_begin, [.r 0], 4⟩,
  /- 6 -/ ⟨.total_begin, [.r 1], 4⟩,
  /- 10 -/ ⟨.pow2_p1d4, [.r 5, .r 9], 2⟩,
  /- 12 -/ ⟨.total_end, [.r 2, .r 3, .r 4, .r 5, .r 10], 3⟩,
  /- 15 -/ ⟨.total_end, [.r 6, .r 7, .r 8, .r 9, .r 11], 3⟩,
  /- 18 -/ ⟨.point_add, [.r 12, .r 13, .r 14, .r 15, .r 16, .r 17], 3⟩],
  [.r 18, .r 19, .r 20]⟩

def total_twice_serial : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.total_branch, [.r 0], 3⟩,
  /- 5 -/ ⟨.total_branch, [.r 1], 3⟩,
  /- 8 -/ ⟨.point_add, [.r 2, .r 3, .r 4, .r 5, .r 6, .r 7], 3⟩],
  [.r 8, .r 9, .r 10]⟩

def scaled_rhs : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.fe_mul, [.r 1, .r 0], 1⟩,
  /- 5 -/ ⟨.fe_sqr, [.r 0], 1⟩,
  /- 6 -/ ⟨.triple, [.r 2], 1⟩,
  /- 7 -/ ⟨.fe_sub, [.r 5, .r 6], 1⟩,
  /- 8 -/ ⟨.fe_mul, [.r 4, .r 7], 1⟩,
  /- 9 -/ ⟨.fe_add, [.r 8, .r 3], 1⟩,
  /- 10 -/ ⟨.nonzero, [.r 9], 1⟩],
  [.r 4, .r 10]⟩

def two_symbols : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_from_bytes, [.r 0], 1⟩,
  /- 3 -/ ⟨.fe_from_bytes, [.r 1], 1⟩,
  /- 4 -/ ⟨.fe_sqr, [.r 2], 1⟩,
  /- 5 -/ ⟨.fe_sqr, [.r 3], 1⟩,
  /- 6 -/ ⟨.triple, [.r 4], 1⟩,
  /- 7 -/ ⟨.fe_add, [.c .ONE, .r 6], 1⟩,
  /- 8 -/ ⟨.fe_sub, [.c .ONE, .r 6], 1⟩,
  /- 9 -/ ⟨.fe_mul, [.r 7, .r 8], 1⟩,
  /- 10 -/ ⟨.fe_sqr, [.r 7], 1⟩,
  /- 11 -/ ⟨.fe_sqr, [.r 8], 1⟩,
  /- 12 -/ ⟨.fe_mul_small, [.r 11, .n 8], 1⟩,
  /- 13 -/ ⟨.fe_mul_small, [.r 10, .n 6], 1⟩,
  /- 14 -/ ⟨.fe_sub, [.r 12, .r 13], 1⟩,
  /- 15 -/ ⟨.fe_mul, [.r 9, .r 14], 1⟩,
  /- 16 -/ ⟨.fe_sqr, [.r 10], 1⟩,
  /- 17 -/ ⟨.fe_mul, [.c .B, .r 16], 1⟩,
  /- 18 -/ ⟨.fe_add, [.r 15, .r 17], 1⟩,
  /- 19 -/ ⟨.fe_carry, [.r 18], 1⟩,
  /- 20 -/ ⟨.fe_add, [.r 5, .r 19], 1⟩,
  /- 21 -/ ⟨.fe_sub, [.r 5, .r 19], 1⟩,
  /- 22 -/ ⟨.fe_mul, [.r 4, .r 5], 1⟩,
  /- 23 -/ ⟨.fe_mul_small, [.r 22, .n 144], 1⟩,
  /- 24 -/ ⟨.fe_mul, [.r 9, .r 23], 1⟩,
  /- 25 -/ ⟨.fe_sqr, [.r 20], 1⟩,
  /- 26 -/ ⟨.fe_add, [.r 25, .r 24], 1⟩,
  /- 27 -/ ⟨.fe_add, [.r 26, .r 24], 1⟩,
  /- 28 -/ ⟨.fe_mul, [.r 10, .r 23], 1⟩,
  /- 29 -/ ⟨.fe_mul, [.r 7, .r 20], 1⟩,
  /- 30 -/ ⟨.fe_mul, [.r 2, .r 21], 1⟩,
  /- 31 -/ ⟨.fe_mul_small, [.r 30, .n 6], 1⟩,
  /- 32 -/ ⟨.fe_mul, [.r 8, .r 20], 1⟩,
  /- 33 -/ ⟨.fe_sub, [.r 31, .r 32], 1⟩,
  /- 34 -/ ⟨.fe_neg, [.r 31], 1⟩,
  /- 35 -/ ⟨.fe_sub, [.r 34, .r 32], 1⟩,
  /- 36 -/ ⟨.fe_sqr, [.r 28], 1⟩,
  /- 37 -/ ⟨.fe_sqr, [.r 36], 1⟩,
  /- 38 -/ ⟨.fe_mul, [.c .B, .r 37], 1⟩,
  /- 39 -/ ⟨.scaled_rhs, [.r 27, .r 28, .r 36, .r 38], 2⟩,
  /- 41 -/ ⟨.fe_sqr, [.r 29], 1⟩,
  /- 42 -/ ⟨.fe_sqr, [.r 41], 1⟩,
  /- 43 -/ ⟨.fe_mul, [.c .B, .r 42], 1⟩,
  /- 44 -/ ⟨.scaled_rhs, [.r 35, .r 29, .r 41, .r 43], 2⟩,
  /- 46 -/ ⟨.scaled_rhs, [.r 33, .r 29, .r 41, .r 43], 2⟩,
  /- 48 -/ ⟨.fe_is_square2, [.r 40, .r 45], 2⟩,
  /- 50 -/ ⟨.fe_cmov, [.r 46, .r 44, .r 49], 1⟩,
  /- 51 -/ ⟨.fe_cmov, [.r 50, .r 39, .r 48], 1⟩,
  /- 52 -/ ⟨.fe_cmov, [.r 47, .r 45, .r 49], 1⟩,
  /- 53 -/ ⟨.fe_cmov, [.r 52, .r 40, .r 48], 1⟩,
  /- 54 -/ ⟨.fe_cmov, [.r 41, .r 36, .r 48], 1⟩,
  /- 55 -/ ⟨.pow_p1d4, [.r 53], 1⟩,
  /- 56 -/ ⟨.fe_is_odd, [.r 3], 1⟩,
  /- 57 -/ ⟨.fe_cneg, [.r 55, .r 56], 1⟩],
  [.r 51, .r 57, .r 54]⟩

def put_point : Prog Key Cst := ⟨3, [
  /- 3 -/ ⟨.put_words, [.r 0], 1⟩,
  /- 4 -/ ⟨.put_words, [.r 1], 1⟩,
  /- 5 -/ ⟨.put_words, [.r 2], 1⟩],
  [.r 3, .r 4, .r 5]⟩

def put_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_to_bytes, [.r 0], 1⟩,
  /- 3 -/ ⟨.fe_to_bytes, [.r 1], 1⟩],
  [.r 2, .r 3]⟩

def derive_a_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_a, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def derive_a_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_a, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def derive_a_serial_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_a_serial, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def derive_a_serial_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_a_serial, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def derive_b_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_b, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def derive_b_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_b, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def derive_b_x2_projective : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.derive_b_x2, [.r 0, .r 1, .r 2, .r 3], 6⟩,
  /- 10 -/ ⟨.put_point, [.r 4, .r 5, .r 6], 3⟩,
  /- 13 -/ ⟨.put_point, [.r 7, .r 8, .r 9], 3⟩],
  [.r 10, .r 11, .r 12, .r 13, .r 14, .r 15]⟩

def derive_b_x2_affine : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.derive_b_x2, [.r 0, .r 1, .r 2, .r 3], 6⟩,
  /- 10 -/ ⟨.point_to_affine2, [.r 4, .r 5, .r 6, .r 7, .r 8, .r 9], 4⟩,
  /- 14 -/ ⟨.put_affine, [.r 10, .r 11], 2⟩,
  /- 16 -/ ⟨.put_affine, [.r 12, .r 13], 2⟩],
  [.r 14, .r 15, .r 16, .r 17]⟩

def derive_c_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_c, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.put_affine, [.r 2, .r 3], 2⟩],
  [.r 4, .r 5]⟩

def derive_ac_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_ac, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.put_affine, [.r 2, .r 3], 2⟩],
  [.r 4, .r 5]⟩

def derive_c_gcd_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_c_gcd, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.put_affine, [.r 2, .r 3], 2⟩],
  [.r 4, .r 5]⟩

def derive_d_x_only : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.derive_d, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.put_words, [.r 2], 1⟩,
  /- 5 -/ ⟨.put_words, [.r 3], 1⟩],
  [.r 4, .r 5]⟩

def fourth_root_written_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fourth_root_written, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def fourth_root_written_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fourth_root_written, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def fourth_root_shared_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fourth_root_shared, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def fourth_root_shared_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fourth_root_shared, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def fourth_root_forward_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fourth_root_forward, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def fourth_root_forward_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fourth_root_forward, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def fourth_root_forward_x2_projective : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.fourth_root_forward_x2, [.r 0, .r 1, .r 2, .r 3], 6⟩,
  /- 10 -/ ⟨.put_point, [.r 4, .r 5, .r 6], 3⟩,
  /- 13 -/ ⟨.put_point, [.r 7, .r 8, .r 9], 3⟩],
  [.r 10, .r 11, .r 12, .r 13, .r 14, .r 15]⟩

def fourth_root_forward_x2_affine : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.fourth_root_forward_x2, [.r 0, .r 1, .r 2, .r 3], 6⟩,
  /- 10 -/ ⟨.point_to_affine2, [.r 4, .r 5, .r 6, .r 7, .r 8, .r 9], 4⟩,
  /- 14 -/ ⟨.put_affine, [.r 10, .r 11], 2⟩,
  /- 16 -/ ⟨.put_affine, [.r 12, .r 13], 2⟩],
  [.r 14, .r 15, .r 16, .r 17]⟩

def fourth_root_inverse_in_power_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fourth_root_inverse_in_power, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.put_affine, [.r 2, .r 3], 2⟩],
  [.r 4, .r 5]⟩

def sswu_hash_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_hash, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def sswu_hash_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_hash, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def sswu_hash_serial_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_hash_serial, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def sswu_hash_serial_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_hash_serial, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def sswu_hash_forward_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_hash_forward, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.put_affine, [.r 2, .r 3], 2⟩],
  [.r 4, .r 5]⟩

def sswu_hash_inverse_in_power_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sswu_hash_inverse_in_power, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.put_affine, [.r 2, .r 3], 2⟩],
  [.r 4, .r 5]⟩

def sswu_encode_projective : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.sswu_encode, [.r 0], 3⟩,
  /- 4 -/ ⟨.put_point, [.r 1, .r 2, .r 3], 3⟩],
  [.r 4, .r 5, .r 6]⟩

def sswu_encode_affine : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.sswu_encode, [.r 0], 3⟩,
  /- 4 -/ ⟨.point_to_affine, [.r 1, .r 2, .r 3], 2⟩,
  /- 6 -/ ⟨.put_affine, [.r 4, .r 5], 2⟩],
  [.r 6, .r 7]⟩

def sswu_encode_inverse_in_power_affine : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.sswu_encode_inverse_in_power, [.r 0], 2⟩,
  /- 3 -/ ⟨.put_affine, [.r 1, .r 2], 2⟩],
  [.r 3, .r 4]⟩

def total_branch_projective : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.total_branch, [.r 0], 3⟩,
  /- 4 -/ ⟨.put_point, [.r 1, .r 2, .r 3], 3⟩],
  [.r 4, .r 5, .r 6]⟩

def total_branch_affine : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.total_branch, [.r 0], 3⟩,
  /- 4 -/ ⟨.point_to_affine, [.r 1, .r 2, .r 3], 2⟩,
  /- 6 -/ ⟨.put_affine, [.r 4, .r 5], 2⟩],
  [.r 6, .r 7]⟩

def total_twice_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.total_twice, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def total_twice_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.total_twice, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def total_twice_serial_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.total_twice_serial, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def total_twice_serial_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.total_twice_serial, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def two_symbols_projective : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.two_symbols, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def two_symbols_affine : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.two_symbols, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def common (w : Which) : List (Key × Prog Key Cst) := [
  (.fe_chain_mul, fe_chain_mul),
  (.fe_cneg, fe_cneg),
  (.fe_equal, fe_equal),
  (.chain2_step, chain2_step),
  (.pow2_p1d4, pow2_p1d4),
  (.pow2_m3d4, pow2_m3d4),
  (.pow2_p1d8, pow2_p1d8),
  (.pow2_m7d8, pow2_m7d8),
  (.curve_rhs, curve_rhs),
  (.abscissa, abscissa),
  (.other_numerator, other_numerator),
  (.is_root, is_root),
  (.triple, triple),
  (.nonzero, nonzero),
  (.cross, cross),
  (.point_add, point_add),
  (.scale, scale),
  (.point_to_affine, point_to_affine),
  (.point_to_affine2, point_to_affine2),
  (.mix, mix),
  (.first_try, first_try),
  (.choose_element, choose_element),
  (.signs, signs),
  (.assemble, assemble),
  (.select_root, select_root),
  (.derive_a, derive_a),
  (.derive_a_serial, derive_a_serial),
  (.derive_b, derive_b),
  (.derive_b_x2, derive_b_x2),
  (.assemble_affine, assemble_affine),
  (.scaled_radicand, scaled_radicand),
  (.root_and_inverse, root_and_inverse),
  (.finish_affine, finish_affine),
  (.derive_c, derive_c),
  (.derive_ac, derive_ac),
  (.derive_c_gcd, derive_c_gcd),
  (.derive_d, derive_d),
  (.radicand, radicand),
  (.fourth_root_written, fourth_root_written),
  (.second_radicand, second_radicand),
  (.first_point, first_point),
  (.fourth_root_shared, fourth_root_shared w),
  (.forward_begin, forward_begin),
  (.forward_end, forward_end w),
  (.fourth_root_forward, fourth_root_forward),
  (.fourth_root_forward_x2, fourth_root_forward_x2),
  (.fourth_root_inverse_in_power, fourth_root_inverse_in_power w),
  (.sswu_begin, sswu_begin w),
  (.sswu_root, sswu_root),
  (.sswu_end, sswu_end),
  (.sswu_point, sswu_point),
  (.sswu_encode, sswu_encode),
  (.sswu_affine, sswu_affine),
  (.sswu_encode_inverse_in_power, sswu_encode_inverse_in_power),
  (.sswu_hash, sswu_hash),
  (.sswu_hash_serial, sswu_hash_serial),
  (.sswu_hash_inverse_in_power, sswu_hash_inverse_in_power),
  (.sswu_numerators, sswu_numerators),
  (.sswu_scale, sswu_scale),
  (.sswu_hash_forward, sswu_hash_forward),
  (.total_begin, total_begin),
  (.total_end, total_end),
  (.total_branch, total_branch),
  (.total_twice, total_twice),
  (.total_twice_serial, total_twice_serial),
  (.scaled_rhs, scaled_rhs),
  (.two_symbols, two_symbols),
  (.put_point, put_point),
  (.put_affine, put_affine),
  (.derive_a_projective, derive_a_projective),
  (.derive_a_affine, derive_a_affine),
  (.derive_a_serial_projective, derive_a_serial_projective),
  (.derive_a_serial_affine, derive_a_serial_affine),
  (.derive_b_projective, derive_b_projective),
  (.derive_b_affine, derive_b_affine),
  (.derive_b_x2_projective, derive_b_x2_projective),
  (.derive_b_x2_affine, derive_b_x2_affine),
  (.derive_c_affine, derive_c_affine),
  (.derive_ac_affine, derive_ac_affine),
  (.derive_c_gcd_affine, derive_c_gcd_affine),
  (.derive_d_x_only, derive_d_x_only),
  (.fourth_root_written_projective, fourth_root_written_projective),
  (.fourth_root_written_affine, fourth_root_written_affine),
  (.fourth_root_shared_projective, fourth_root_shared_projective),
  (.fourth_root_shared_affine, fourth_root_shared_affine),
  (.fourth_root_forward_projective, fourth_root_forward_projective),
  (.fourth_root_forward_affine, fourth_root_forward_affine),
  (.fourth_root_forward_x2_projective, fourth_root_forward_x2_projective),
  (.fourth_root_forward_x2_affine, fourth_root_forward_x2_affine),
  (.fourth_root_inverse_in_power_affine, fourth_root_inverse_in_power_affine),
  (.sswu_hash_projective, sswu_hash_projective),
  (.sswu_hash_affine, sswu_hash_affine),
  (.sswu_hash_serial_projective, sswu_hash_serial_projective),
  (.sswu_hash_serial_affine, sswu_hash_serial_affine),
  (.sswu_hash_forward_affine, sswu_hash_forward_affine),
  (.sswu_hash_inverse_in_power_affine, sswu_hash_inverse_in_power_affine),
  (.sswu_encode_projective, sswu_encode_projective),
  (.sswu_encode_affine, sswu_encode_affine),
  (.sswu_encode_inverse_in_power_affine, sswu_encode_inverse_in_power_affine),
  (.total_branch_projective, total_branch_projective),
  (.total_branch_affine, total_branch_affine),
  (.total_twice_projective, total_twice_projective),
  (.total_twice_affine, total_twice_affine),
  (.total_twice_serial_projective, total_twice_serial_projective),
  (.total_twice_serial_affine, total_twice_serial_affine),
  (.two_symbols_projective, two_symbols_projective),
  (.two_symbols_affine, two_symbols_affine)]

def chain2_top_384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_step, [.r 0, .n 1, .r 0], 1⟩,
  /- 2 -/ ⟨.chain2_step, [.r 1, .n 1, .r 0], 1⟩,
  /- 3 -/ ⟨.chain2_step, [.r 2, .n 3, .r 2], 1⟩,
  /- 4 -/ ⟨.chain2_step, [.r 3, .n 6, .r 3], 1⟩,
  /- 5 -/ ⟨.chain2_step, [.r 4, .n 3, .r 2], 1⟩,
  /- 6 -/ ⟨.chain2_step, [.r 5, .n 15, .r 5], 1⟩,
  /- 7 -/ ⟨.chain2_step, [.r 6, .n 30, .r 6], 1⟩,
  /- 8 -/ ⟨.chain2_step, [.r 7, .n 60, .r 7], 1⟩,
  /- 9 -/ ⟨.chain2_step, [.r 8, .n 120, .r 8], 1⟩,
  /- 10 -/ ⟨.chain2_step, [.r 9, .n 15, .r 5], 1⟩,
  /- 11 -/ ⟨.chain2_step, [.r 10, .n 31, .r 6], 1⟩,
  /- 12 -/ ⟨.chain2_step, [.r 11, .n 2, .r 1], 1⟩],
  [.r 12, .r 6]⟩

def chain2_p1d4_384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_top, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain2_step, [.r 1, .n 64, .r 0], 1⟩,
  /- 4 -/ ⟨.fe2_sqrn, [.r 3, .n 30], 1⟩],
  [.r 4]⟩

def chain2_p1d8_384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_top, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain2_step, [.r 1, .n 64, .r 0], 1⟩,
  /- 4 -/ ⟨.fe2_sqrn, [.r 3, .n 29], 1⟩],
  [.r 4]⟩

def chain2_m3d4_384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_top, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain2_step, [.r 1, .n 94, .r 2], 1⟩],
  [.r 3]⟩

def chain2_m7d8_384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_step, [.r 0, .n 1, .r 0], 1⟩,
  /- 2 -/ ⟨.chain2_step, [.r 1, .n 2, .r 1], 1⟩,
  /- 3 -/ ⟨.chain2_step, [.r 2, .n 4, .r 2], 1⟩,
  /- 4 -/ ⟨.chain2_step, [.r 3, .n 8, .r 3], 1⟩,
  /- 5 -/ ⟨.chain2_step, [.r 4, .n 8, .r 3], 1⟩,
  /- 6 -/ ⟨.chain2_step, [.r 5, .n 4, .r 2], 1⟩,
  /- 7 -/ ⟨.chain2_step, [.r 6, .n 1, .r 0], 1⟩,
  /- 8 -/ ⟨.chain2_step, [.r 7, .n 28, .r 6], 1⟩,
  /- 9 -/ ⟨.chain2_step, [.r 8, .n 28, .r 6], 1⟩,
  /- 10 -/ ⟨.chain2_step, [.r 9, .n 85, .r 9], 1⟩,
  /- 11 -/ ⟨.chain2_step, [.r 10, .n 85, .r 9], 1⟩,
  /- 12 -/ ⟨.chain2_step, [.r 11, .n 29, .r 6], 1⟩,
  /- 13 -/ ⟨.chain2_step, [.r 12, .n 4, .r 2], 1⟩,
  /- 14 -/ ⟨.chain2_step, [.r 13, .n 93, .r 7], 1⟩],
  [.r 14]⟩

def chain2_top12_384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_step, [.r 0, .n 2, .r 0], 1⟩,
  /- 2 -/ ⟨.chain2_step, [.r 1, .n 2, .r 0], 1⟩,
  /- 3 -/ ⟨.chain2_step, [.r 2, .n 6, .r 2], 1⟩,
  /- 4 -/ ⟨.chain2_step, [.r 3, .n 12, .r 3], 1⟩,
  /- 5 -/ ⟨.chain2_step, [.r 4, .n 6, .r 2], 1⟩,
  /- 6 -/ ⟨.chain2_step, [.r 5, .n 2, .r 0], 1⟩,
  /- 7 -/ ⟨.chain2_step, [.r 6, .n 32, .r 6], 1⟩,
  /- 8 -/ ⟨.chain2_step, [.r 7, .n 32, .r 6], 1⟩,
  /- 9 -/ ⟨.chain2_step, [.r 8, .n 96, .r 8], 1⟩,
  /- 10 -/ ⟨.chain2_step, [.r 9, .n 32, .r 6], 1⟩,
  /- 11 -/ ⟨.chain2_step, [.r 10, .n 30, .r 5], 1⟩,
  /- 12 -/ ⟨.chain2_step, [.r 11, .n 34, .r 6], 1⟩,
  /- 13 -/ ⟨.chain2_step, [.r 12, .n 63, .r 8], 1⟩],
  [.r 13, .r 5]⟩

def chain2_p1d12_384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_top12, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain2_step, [.r 1, .n 1, .r 0], 1⟩,
  /- 4 -/ ⟨.fe2_sqrn, [.r 3, .n 30], 1⟩],
  [.r 4]⟩

def chain2_m11d12_384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_top12, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain2_step, [.r 1, .n 30, .r 2], 1⟩,
  /- 4 -/ ⟨.chain2_step, [.r 3, .n 1, .r 2], 1⟩],
  [.r 4]⟩

def pow2_p1d12_384 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe2_load, [.r 0, .r 1], 1⟩,
  /- 3 -/ ⟨.chain2_p1d12, [.r 2], 1⟩,
  /- 4 -/ ⟨.fe2_store, [.r 3], 2⟩,
  /- 6 -/ ⟨.fe_carry, [.r 4], 1⟩,
  /- 7 -/ ⟨.fe_carry, [.r 5], 1⟩],
  [.r 6, .r 7]⟩

def pow2_m11d12_384 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe2_load, [.r 0, .r 1], 1⟩,
  /- 3 -/ ⟨.chain2_m11d12, [.r 2], 1⟩,
  /- 4 -/ ⟨.fe2_store, [.r 3], 2⟩,
  /- 6 -/ ⟨.fe_carry, [.r 4], 1⟩,
  /- 7 -/ ⟨.fe_carry, [.r 5], 1⟩],
  [.r 6, .r 7]⟩

def sixth_begin_384 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_from_bytes, [.r 0], 1⟩,
  /- 3 -/ ⟨.nonzero, [.r 2], 1⟩,
  /- 4 -/ ⟨.total_begin, [.r 1], 4⟩,
  /- 8 -/ ⟨.fe_sqr, [.r 3], 1⟩,
  /- 9 -/ ⟨.fe_sqr, [.r 8], 1⟩,
  /- 10 -/ ⟨.fe_sqr, [.r 9], 1⟩,
  /- 11 -/ ⟨.fe_mul_small, [.r 10, .n 27], 1⟩,
  /- 12 -/ ⟨.fe_mul_small, [.r 9, .n 18], 1⟩,
  /- 13 -/ ⟨.fe_sub, [.r 12, .r 11], 1⟩,
  /- 14 -/ ⟨.fe_mul, [.c .B, .r 8], 1⟩,
  /- 15 -/ ⟨.fe_mul_small, [.r 14, .n 4], 1⟩,
  /- 16 -/ ⟨.fe_sub, [.r 13, .r 15], 1⟩,
  /- 17 -/ ⟨.fe_add, [.r 16, .c .ONE], 1⟩],
  [.r 3, .r 8, .r 9, .r 17, .r 4, .r 5, .r 6, .r 7]⟩

def sixth_root_384 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sixth_begin, [.r 0, .r 1], 8⟩,
  /- 10 -/ ⟨.fe_mul, [.r 2, .r 5], 1⟩,
  /- 11 -/ ⟨.fe_add, [.r 10, .r 10], 1⟩,
  /- 12 -/ ⟨.fe_mul, [.r 11, .r 9], 1⟩,
  /- 13 -/ ⟨.fe_mul, [.r 11, .r 12], 1⟩,
  /- 14 -/ ⟨.fe_sqr, [.r 12], 1⟩,
  /- 15 -/ ⟨.fe_mul, [.r 14, .r 13], 1⟩,
  /- 16 -/ ⟨.pow_p1d12, [.r 15], 1⟩,
  /- 17 -/ ⟨.fe_sqr, [.r 16], 1⟩,
  /- 18 -/ ⟨.fe_mul, [.r 17, .r 16], 1⟩,
  /- 19 -/ ⟨.is_root, [.r 18, .r 15], 1⟩,
  /- 20 -/ ⟨.mask_not, [.r 19], 1⟩,
  /- 21 -/ ⟨.fe_cneg, [.r 17, .r 20], 1⟩,
  /- 22 -/ ⟨.fe_mul, [.r 2, .r 12], 1⟩,
  /- 23 -/ ⟨.fe_mul, [.r 3, .r 22], 1⟩,
  /- 24 -/ ⟨.triple, [.r 23], 1⟩,
  /- 25 -/ ⟨.fe_add, [.r 21, .r 24], 1⟩,
  /- 26 -/ ⟨.fe_add, [.r 25, .r 24], 1⟩,
  /- 27 -/ ⟨.fe_mul, [.r 2, .r 25], 1⟩,
  /- 28 -/ ⟨.triple, [.r 27], 1⟩,
  /- 29 -/ ⟨.fe_sub, [.r 28, .r 12], 1⟩,
  /- 30 -/ ⟨.fe_add, [.r 22, .r 22], 1⟩,
  /- 31 -/ ⟨.fe_neg, [.r 6], 1⟩,
  /- 32 -/ ⟨.fe_cmov, [.r 31, .c .ONE, .r 19], 1⟩,
  /- 33 -/ ⟨.fe_mul, [.r 13, .r 32], 1⟩,
  /- 34 -/ ⟨.other_numerator, [.r 7], 1⟩,
  /- 35 -/ ⟨.fe_cmov, [.r 34, .r 8, .r 19], 1⟩,
  /- 36 -/ ⟨.fe_mul, [.r 33, .r 35], 1⟩,
  /- 37 -/ ⟨.fe_is_odd, [.r 6], 1⟩,
  /- 38 -/ ⟨.mask_and, [.r 19, .r 37], 1⟩,
  /- 39 -/ ⟨.fe_cneg, [.r 18, .r 38], 1⟩,
  /- 40 -/ ⟨.fe_cmov, [.r 7, .c .ONE, .r 19], 1⟩,
  /- 41 -/ ⟨.fe_mul, [.r 33, .r 40], 1⟩,
  /- 42 -/ ⟨.point_add, [.r 26, .r 29, .r 30, .r 36, .r 39, .r 41], 3⟩],
  [.r 42, .r 43, .r 44]⟩

def sixth_root_inverse_in_power_384 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sixth_begin, [.r 0, .r 1], 8⟩,
  /- 10 -/ ⟨.nonzero, [.r 6], 1⟩,
  /- 11 -/ ⟨.other_numerator, [.r 7], 1⟩,
  /- 12 -/ ⟨.triple, [.r 3], 1⟩,
  /- 13 -/ ⟨.fe_mul_small, [.r 3, .n 4], 1⟩,
  /- 14 -/ ⟨.fe_sub, [.r 8, .r 12], 1⟩,
  /- 15 -/ ⟨.fe_mul, [.r 12, .r 7], 1⟩,
  /- 16 -/ ⟨.fe_sub, [.r 11, .r 15], 1⟩,
  /- 17 -/ ⟨.fe_sqr, [.r 14], 1⟩,
  /- 18 -/ ⟨.fe_sqr, [.r 16], 1⟩,
  /- 19 -/ ⟨.fe_mul, [.r 17, .r 14], 1⟩,
  /- 20 -/ ⟨.fe_mul, [.r 13, .r 19], 1⟩,
  /- 21 -/ ⟨.fe_carry, [.r 5], 1⟩,
  /- 22 -/ ⟨.fe_sub, [.r 20, .r 21], 1⟩,
  /- 23 -/ ⟨.fe_mul, [.r 18, .r 16], 1⟩,
  /- 24 -/ ⟨.fe_mul, [.r 13, .r 23], 1⟩,
  /- 25 -/ ⟨.fe_sqr, [.r 7], 1⟩,
  /- 26 -/ ⟨.fe_mul, [.r 25, .r 7], 1⟩,
  /- 27 -/ ⟨.fe_mul, [.r 21, .r 26], 1⟩,
  /- 28 -/ ⟨.fe_sub, [.r 24, .r 27], 1⟩,
  /- 29 -/ ⟨.fe_mul, [.r 22, .r 28], 1⟩,
  /- 30 -/ ⟨.fe_mul, [.r 29, .r 10], 1⟩,
  /- 31 -/ ⟨.fe_sqr, [.r 30], 1⟩,
  /- 32 -/ ⟨.fe_mul, [.r 21, .r 31], 1⟩,
  /- 33 -/ ⟨.fe_mul, [.r 2, .r 30], 1⟩,
  /- 34 -/ ⟨.fe_add, [.r 33, .r 33], 1⟩,
  /- 35 -/ ⟨.fe_mul, [.r 32, .r 34], 1⟩,
  /- 36 -/ ⟨.fe_mul, [.r 35, .r 9], 1⟩,
  /- 37 -/ ⟨.fe_mul, [.r 35, .r 36], 1⟩,
  /- 38 -/ ⟨.fe_sqr, [.r 36], 1⟩,
  /- 39 -/ ⟨.fe_mul, [.r 38, .r 37], 1⟩,
  /- 40 -/ ⟨.pow_m11d12, [.r 39], 1⟩,
  /- 41 -/ ⟨.fe_mul, [.r 38, .r 40], 1⟩,
  /- 42 -/ ⟨.fe_mul, [.r 41, .r 37], 1⟩,
  /- 43 -/ ⟨.fe_sqr, [.r 42], 1⟩,
  /- 44 -/ ⟨.fe_mul, [.r 43, .r 41], 1⟩,
  /- 45 -/ ⟨.is_root, [.r 44, .r 9], 1⟩,
  /- 46 -/ ⟨.mask_not, [.r 45], 1⟩,
  /- 47 -/ ⟨.fe_mul, [.r 40, .r 43], 1⟩,
  /- 48 -/ ⟨.fe_sqr, [.r 47], 1⟩,
  /- 49 -/ ⟨.fe_mul, [.r 36, .r 37], 1⟩,
  /- 50 -/ ⟨.fe_mul, [.r 49, .r 48], 1⟩,
  /- 51 -/ ⟨.fe_cneg, [.r 50, .r 46], 1⟩,
  /- 52 -/ ⟨.fe_mul, [.r 9, .r 51], 1⟩,
  /- 53 -/ ⟨.fe_mul, [.r 32, .r 52], 1⟩,
  /- 54 -/ ⟨.fe_mul, [.r 43, .r 50], 1⟩,
  /- 55 -/ ⟨.fe_mul, [.r 54, .r 53], 1⟩,
  /- 56 -/ ⟨.fe_mul, [.r 2, .r 53], 1⟩,
  /- 57 -/ ⟨.fe_add, [.r 56, .r 56], 1⟩,
  /- 58 -/ ⟨.fe_mul, [.r 29, .r 57], 1⟩,
  /- 59 -/ ⟨.fe_sqr, [.r 58], 1⟩,
  /- 60 -/ ⟨.fe_add, [.r 55, .r 12], 1⟩,
  /- 61 -/ ⟨.fe_carry, [.r 60], 1⟩,
  /- 62 -/ ⟨.fe_mul, [.r 2, .r 61], 1⟩,
  /- 63 -/ ⟨.triple, [.r 62], 1⟩,
  /- 64 -/ ⟨.fe_mul_small, [.r 4, .n 9], 1⟩,
  /- 65 -/ ⟨.fe_add, [.r 64, .c .ONE], 1⟩,
  /- 66 -/ ⟨.fe_mul, [.r 30, .r 53], 1⟩,
  /- 67 -/ ⟨.fe_mul, [.r 65, .r 66], 1⟩,
  /- 68 -/ ⟨.fe_sub, [.r 63, .r 67], 1⟩,
  /- 69 -/ ⟨.fe_carry, [.r 68], 1⟩,
  /- 70 -/ ⟨.fe_mul, [.r 11, .r 59], 1⟩,
  /- 71 -/ ⟨.fe_cmov, [.r 70, .r 8, .r 45], 1⟩,
  /- 72 -/ ⟨.fe_carry, [.r 71], 1⟩,
  /- 73 -/ ⟨.fe_is_odd, [.r 6], 1⟩,
  /- 74 -/ ⟨.mask_or, [.r 46, .r 73], 1⟩,
  /- 75 -/ ⟨.fe_mul, [.r 59, .r 58], 1⟩,
  /- 76 -/ ⟨.fe_cmov, [.r 75, .c .ONE, .r 45], 1⟩,
  /- 77 -/ ⟨.fe_mul, [.r 44, .r 76], 1⟩,
  /- 78 -/ ⟨.fe_cneg, [.r 77, .r 74], 1⟩,
  /- 79 -/ ⟨.fe_cmov, [.r 7, .c .ONE, .r 45], 1⟩,
  /- 80 -/ ⟨.fe_mul, [.r 79, .r 55], 1⟩,
  /- 81 -/ ⟨.fe_cmov, [.r 16, .r 14, .r 45], 1⟩,
  /- 82 -/ ⟨.fe_add, [.r 81, .r 80], 1⟩,
  /- 83 -/ ⟨.fe_mul, [.r 80, .r 82], 1⟩,
  /- 84 -/ ⟨.fe_cmov, [.r 18, .r 17, .r 45], 1⟩,
  /- 85 -/ ⟨.fe_add, [.r 84, .r 83], 1⟩,
  /- 86 -/ ⟨.fe_cmov, [.r 22, .r 28, .r 45], 1⟩,
  /- 87 -/ ⟨.fe_mul, [.r 79, .r 86], 1⟩,
  /- 88 -/ ⟨.fe_mul, [.r 85, .r 87], 1⟩,
  /- 89 -/ ⟨.fe_mul, [.r 10, .r 57], 1⟩,
  /- 90 -/ ⟨.fe_mul, [.r 13, .r 89], 1⟩,
  /- 91 -/ ⟨.fe_mul, [.r 88, .r 90], 1⟩,
  /- 92 -/ ⟨.fe_sub, [.r 78, .r 69], 1⟩,
  /- 93 -/ ⟨.fe_mul, [.r 91, .r 92], 1⟩,
  /- 94 -/ ⟨.fe_sqr, [.r 93], 1⟩,
  /- 95 -/ ⟨.fe_sub, [.r 94, .r 61], 1⟩,
  /- 96 -/ ⟨.fe_sub, [.r 95, .r 72], 1⟩,
  /- 97 -/ ⟨.fe_carry, [.r 96], 1⟩,
  /- 98 -/ ⟨.fe_sub, [.r 61, .r 97], 1⟩,
  /- 99 -/ ⟨.fe_mul, [.r 93, .r 98], 1⟩,
  /- 100 -/ ⟨.fe_sub, [.r 99, .r 69], 1⟩,
  /- 101 -/ ⟨.fe_is_zero, [.r 29], 1⟩,
  /- 102 -/ ⟨.fe_cmov, [.r 97, .c .ZERO, .r 101], 1⟩,
  /- 103 -/ ⟨.fe_cmov, [.r 100, .c .ZERO, .r 101], 1⟩],
  [.r 102, .r 103]⟩

def sixth_root_projective_384 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sixth_root, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def sixth_root_affine_384 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sixth_root, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def sixth_root_inverse_in_power_affine_384 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.sixth_root_inverse_in_power, [.r 0, .r 1], 2⟩,
  /- 4 -/ ⟨.put_affine, [.r 2, .r 3], 2⟩],
  [.r 4, .r 5]⟩

def own384 : List (Key × Prog Key Cst) := [
  (.chain2_top, chain2_top_384),
  (.chain2_p1d4, chain2_p1d4_384),
  (.chain2_p1d8, chain2_p1d8_384),
  (.chain2_m3d4, chain2_m3d4_384),
  (.chain2_m7d8, chain2_m7d8_384),
  (.chain2_top12, chain2_top12_384),
  (.chain2_p1d12, chain2_p1d12_384),
  (.chain2_m11d12, chain2_m11d12_384),
  (.pow2_p1d12, pow2_p1d12_384),
  (.pow2_m11d12, pow2_m11d12_384),
  (.sixth_begin, sixth_begin_384),
  (.sixth_root, sixth_root_384),
  (.sixth_root_inverse_in_power, sixth_root_inverse_in_power_384),
  (.sixth_root_projective, sixth_root_projective_384),
  (.sixth_root_affine, sixth_root_affine_384),
  (.sixth_root_inverse_in_power_affine, sixth_root_inverse_in_power_affine_384)]

def chain_step_only384 : Prog Key Cst := ⟨3, [
  /- 3 -/ ⟨.fe_sqrn, [.r 0, .r 1], 1⟩,
  /- 4 -/ ⟨.fe_chain_mul, [.r 3, .r 2], 1⟩],
  [.r 4]⟩

def chain_top_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_step, [.r 0, .n 1, .r 0], 1⟩,
  /- 2 -/ ⟨.chain_step, [.r 1, .n 1, .r 0], 1⟩,
  /- 3 -/ ⟨.chain_step, [.r 2, .n 3, .r 2], 1⟩,
  /- 4 -/ ⟨.chain_step, [.r 3, .n 6, .r 3], 1⟩,
  /- 5 -/ ⟨.chain_step, [.r 4, .n 3, .r 2], 1⟩,
  /- 6 -/ ⟨.chain_step, [.r 5, .n 15, .r 5], 1⟩,
  /- 7 -/ ⟨.chain_step, [.r 6, .n 30, .r 6], 1⟩,
  /- 8 -/ ⟨.chain_step, [.r 7, .n 60, .r 7], 1⟩,
  /- 9 -/ ⟨.chain_step, [.r 8, .n 120, .r 8], 1⟩,
  /- 10 -/ ⟨.chain_step, [.r 9, .n 15, .r 5], 1⟩,
  /- 11 -/ ⟨.chain_step, [.r 10, .n 31, .r 6], 1⟩,
  /- 12 -/ ⟨.chain_step, [.r 11, .n 2, .r 1], 1⟩],
  [.r 12, .r 6]⟩

def chain_p1d4_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_top, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain_step, [.r 1, .n 64, .r 0], 1⟩,
  /- 4 -/ ⟨.fe_sqrn, [.r 3, .n 30], 1⟩],
  [.r 4]⟩

def chain_p1d8_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_top, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain_step, [.r 1, .n 64, .r 0], 1⟩,
  /- 4 -/ ⟨.fe_sqrn, [.r 3, .n 29], 1⟩],
  [.r 4]⟩

def chain_m3d4_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_top, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain_step, [.r 1, .n 94, .r 2], 1⟩],
  [.r 3]⟩

def chain_m7d8_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_step, [.r 0, .n 1, .r 0], 1⟩,
  /- 2 -/ ⟨.chain_step, [.r 1, .n 2, .r 1], 1⟩,
  /- 3 -/ ⟨.chain_step, [.r 2, .n 4, .r 2], 1⟩,
  /- 4 -/ ⟨.chain_step, [.r 3, .n 8, .r 3], 1⟩,
  /- 5 -/ ⟨.chain_step, [.r 4, .n 8, .r 3], 1⟩,
  /- 6 -/ ⟨.chain_step, [.r 5, .n 4, .r 2], 1⟩,
  /- 7 -/ ⟨.chain_step, [.r 6, .n 1, .r 0], 1⟩,
  /- 8 -/ ⟨.chain_step, [.r 7, .n 28, .r 6], 1⟩,
  /- 9 -/ ⟨.chain_step, [.r 8, .n 28, .r 6], 1⟩,
  /- 10 -/ ⟨.chain_step, [.r 9, .n 85, .r 9], 1⟩,
  /- 11 -/ ⟨.chain_step, [.r 10, .n 85, .r 9], 1⟩,
  /- 12 -/ ⟨.chain_step, [.r 11, .n 29, .r 6], 1⟩,
  /- 13 -/ ⟨.chain_step, [.r 12, .n 4, .r 2], 1⟩,
  /- 14 -/ ⟨.chain_step, [.r 13, .n 93, .r 7], 1⟩],
  [.r 14]⟩

def chain_top12_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_step, [.r 0, .n 2, .r 0], 1⟩,
  /- 2 -/ ⟨.chain_step, [.r 1, .n 2, .r 0], 1⟩,
  /- 3 -/ ⟨.chain_step, [.r 2, .n 6, .r 2], 1⟩,
  /- 4 -/ ⟨.chain_step, [.r 3, .n 12, .r 3], 1⟩,
  /- 5 -/ ⟨.chain_step, [.r 4, .n 6, .r 2], 1⟩,
  /- 6 -/ ⟨.chain_step, [.r 5, .n 2, .r 0], 1⟩,
  /- 7 -/ ⟨.chain_step, [.r 6, .n 32, .r 6], 1⟩,
  /- 8 -/ ⟨.chain_step, [.r 7, .n 32, .r 6], 1⟩,
  /- 9 -/ ⟨.chain_step, [.r 8, .n 96, .r 8], 1⟩,
  /- 10 -/ ⟨.chain_step, [.r 9, .n 32, .r 6], 1⟩,
  /- 11 -/ ⟨.chain_step, [.r 10, .n 30, .r 5], 1⟩,
  /- 12 -/ ⟨.chain_step, [.r 11, .n 34, .r 6], 1⟩,
  /- 13 -/ ⟨.chain_step, [.r 12, .n 63, .r 8], 1⟩],
  [.r 13, .r 5]⟩

def chain_p1d12_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_top12, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain_step, [.r 1, .n 1, .r 0], 1⟩,
  /- 4 -/ ⟨.fe_sqrn, [.r 3, .n 30], 1⟩],
  [.r 4]⟩

def chain_m11d12_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_top12, [.r 0], 2⟩,
  /- 3 -/ ⟨.chain_step, [.r 1, .n 30, .r 2], 1⟩,
  /- 4 -/ ⟨.chain_step, [.r 3, .n 1, .r 2], 1⟩],
  [.r 4]⟩

def pow_p1d4_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_p1d4, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def pow_m3d4_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_m3d4, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def pow_p1d8_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_p1d8, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def pow_m7d8_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_m7d8, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def pow_p1d12_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_p1d12, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def pow_m11d12_only384 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_m11d12, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def only384 : List (Key × Prog Key Cst) := [
  (.chain_step, chain_step_only384),
  (.chain_top, chain_top_only384),
  (.chain_p1d4, chain_p1d4_only384),
  (.chain_p1d8, chain_p1d8_only384),
  (.chain_m3d4, chain_m3d4_only384),
  (.chain_m7d8, chain_m7d8_only384),
  (.chain_top12, chain_top12_only384),
  (.chain_p1d12, chain_p1d12_only384),
  (.chain_m11d12, chain_m11d12_only384),
  (.pow_p1d4, pow_p1d4_only384),
  (.pow_m3d4, pow_m3d4_only384),
  (.pow_p1d8, pow_p1d8_only384),
  (.pow_m7d8, pow_m7d8_only384),
  (.pow_p1d12, pow_p1d12_only384),
  (.pow_m11d12, pow_m11d12_only384)]

def entries384 : List (Entry Key Cst) := [
  ⟨25, .fe_chain_mul, [.fe, .fe], [.fe], [3, 1], [1], fe_chain_mul⟩,
  ⟨30, .fe_cneg, [.fe, .mask], [.fe], [1, 0], [2], fe_cneg⟩,
  ⟨34, .fe_equal, [.fe, .fe], [.mask], [2, 1], [0], fe_equal⟩,
  ⟨48, .chain2_step, [.pair, .num, .pair], [.pair], [1, 120, 1], [1], chain2_step⟩,
  ⟨49, .chain2_top, [.pair], [.pair, .pair], [1], [1, 1], chain2_top_384⟩,
  ⟨50, .chain2_p1d4, [.pair], [.pair], [1], [3], chain2_p1d4_384⟩,
  ⟨51, .chain2_p1d8, [.pair], [.pair], [1], [3], chain2_p1d8_384⟩,
  ⟨52, .chain2_m3d4, [.pair], [.pair], [1], [1], chain2_m3d4_384⟩,
  ⟨53, .chain2_m7d8, [.pair], [.pair], [1], [1], chain2_m7d8_384⟩,
  ⟨54, .chain2_top12, [.pair], [.pair, .pair], [1], [1, 1], chain2_top12_384⟩,
  ⟨55, .chain2_p1d12, [.pair], [.pair], [1], [3], chain2_p1d12_384⟩,
  ⟨56, .chain2_m11d12, [.pair], [.pair], [1], [1], chain2_m11d12_384⟩,
  ⟨57, .chain_step, [.fe, .num, .fe], [.fe], [1, 120, 1], [1], chain_step_only384⟩,
  ⟨58, .chain_top, [.fe], [.fe, .fe], [1], [1, 1], chain_top_only384⟩,
  ⟨59, .chain_p1d4, [.fe], [.fe], [1], [3], chain_p1d4_only384⟩,
  ⟨60, .chain_p1d8, [.fe], [.fe], [1], [3], chain_p1d8_only384⟩,
  ⟨61, .chain_m3d4, [.fe], [.fe], [1], [1], chain_m3d4_only384⟩,
  ⟨62, .chain_m7d8, [.fe], [.fe], [1], [1], chain_m7d8_only384⟩,
  ⟨63, .chain_top12, [.fe], [.fe, .fe], [1], [1, 1], chain_top12_only384⟩,
  ⟨64, .chain_p1d12, [.fe], [.fe], [1], [3], chain_p1d12_only384⟩,
  ⟨65, .chain_m11d12, [.fe], [.fe], [1], [1], chain_m11d12_only384⟩,
  ⟨66, .pow2_p1d4, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d4⟩,
  ⟨67, .pow_p1d4, [.fe], [.fe], [8], [1], pow_p1d4_only384⟩,
  ⟨68, .pow2_m3d4, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m3d4⟩,
  ⟨69, .pow_m3d4, [.fe], [.fe], [8], [1], pow_m3d4_only384⟩,
  ⟨70, .pow2_p1d8, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d8⟩,
  ⟨71, .pow_p1d8, [.fe], [.fe], [8], [1], pow_p1d8_only384⟩,
  ⟨72, .pow2_m7d8, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m7d8⟩,
  ⟨73, .pow_m7d8, [.fe], [.fe], [8], [1], pow_m7d8_only384⟩,
  ⟨74, .pow2_p1d12, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d12_384⟩,
  ⟨75, .pow_p1d12, [.fe], [.fe], [8], [1], pow_p1d12_only384⟩,
  ⟨76, .pow2_m11d12, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m11d12_384⟩,
  ⟨77, .pow_m11d12, [.fe], [.fe], [8], [1], pow_m11d12_only384⟩,
  ⟨78, .curve_rhs, [.fe], [.fe], [2], [2], curve_rhs⟩,
  ⟨79, .abscissa, [.fe], [.fe, .fe], [2], [2, 2], abscissa⟩,
  ⟨80, .other_numerator, [.fe], [.fe], [2], [3], other_numerator⟩,
  ⟨81, .is_root, [.fe, .fe], [.mask], [1, 2], [0], is_root⟩,
  ⟨82, .triple, [.fe], [.fe], [7], [1], triple⟩,
  ⟨83, .nonzero, [.fe], [.fe], [3], [3], nonzero⟩,
  ⟨84, .cross, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe], [4, 3, 3, 3, 1, 1], [5], cross⟩,
  ⟨85, .point_add, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [4, 3, 2, 2, 3, 1], [3, 2, 2], point_add⟩,
  ⟨86, .scale, [.fe, .fe, .fe, .fe], [.fe, .fe], [3, 2, 2, 1], [1, 1], scale⟩,
  ⟨87, .point_to_affine, [.fe, .fe, .fe], [.fe, .fe], [3, 2, 2], [1, 1], point_to_affine⟩,
  ⟨88, .point_to_affine2, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe, .fe], [3, 2, 2, 3, 2, 2], [1, 1, 1, 1], point_to_affine2⟩,
  ⟨89, .mix, [.bytes, .bytes], [.fe, .fe], [0, 0], [2, 3], mix⟩,
  ⟨90, .first_try, [.fe], [.fe, .fe, .fe], [2], [2, 2, 2], first_try⟩,
  ⟨91, .choose_element, [.fe, .fe, .fe, .mask], [.fe, .fe, .fe, .fe], [2, 3, 2, 0], [3, 2, 2, 2], choose_element⟩,
  ⟨92, .signs, [.fe, .fe, .fe, .mask, .mask], [.fe, .mask], [1, 2, 3, 0, 0], [2, 0], signs⟩,
  ⟨93, .assemble, [.fe, .fe, .fe, .fe, .mask], [.fe, .fe, .fe], [3, 2, 2, 2, 0], [2, 1, 1], assemble⟩,
  ⟨94, .select_root, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [2, 3, 2, 1, 2, 2, 2, 2, 1, 1], [2, 1, 1], select_root⟩,
  ⟨95, .derive_a, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_a⟩,
  ⟨96, .derive_a_serial, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_a_serial⟩,
  ⟨97, .derive_b, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_b⟩,
  ⟨98, .derive_b_x2, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [2, 1, 1, 2, 1, 1], derive_b_x2⟩,
  ⟨99, .assemble_affine, [.fe, .fe, .fe, .fe, .mask], [.fe, .fe], [2, 2, 2, 1, 0], [3, 2], assemble_affine⟩,
  ⟨100, .scaled_radicand, [.fe, .fe], [.fe, .fe, .fe], [2, 2], [3, 1, 1], scaled_radicand⟩,
  ⟨101, .root_and_inverse, [.fe, .fe, .fe], [.fe, .fe, .mask], [3, 1, 1], [1, 2, 0], root_and_inverse⟩,
  ⟨102, .finish_affine, [.fe, .fe, .fe, .fe, .fe, .fe, .mask, .mask], [.fe, .fe, .fe], [2, 3, 3, 2, 1, 2, 0, 0], [3, 2, 2], finish_affine⟩,
  ⟨103, .derive_c, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_c⟩,
  ⟨104, .derive_ac, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_ac⟩,
  ⟨105, .derive_c_gcd, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_c_gcd⟩,
  ⟨106, .derive_d, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_d⟩,
  ⟨107, .radicand, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe], [0, 0], [1, 3, 1, 2, 1], radicand⟩,
  ⟨108, .fourth_root_written, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_written⟩,
  ⟨109, .second_radicand, [.fe], [.fe, .fe, .fe, .fe, .fe], [1], [3, 2, 1, 1, 2], second_radicand⟩,
  ⟨110, .first_point, [.fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe, .fe], [1, 1, 2, 2, 3, 0], [1, 1, 1], first_point⟩,
  ⟨111, .fourth_root_shared, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_shared .p384⟩,
  ⟨112, .forward_begin, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0, 0], [1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1], forward_begin⟩,
  ⟨113, .forward_end, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1, 1], [3, 2, 2], forward_end .p384⟩,
  ⟨114, .fourth_root_forward, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_forward⟩,
  ⟨115, .fourth_root_forward_x2, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], fourth_root_forward_x2⟩,
  ⟨116, .fourth_root_inverse_in_power, [.bytes, .bytes], [.fe, .fe], [0, 0], [1, 3], fourth_root_inverse_in_power .p384⟩,
  ⟨117, .sswu_begin, [.wide], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0], [1, 2, 1, 1, 1, 2, 1, 1], sswu_begin .p384⟩,
  ⟨118, .sswu_root, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .mask], [1, 2, 1, 1, 1, 2, 1, 1, 1], [1, 0], sswu_root⟩,
  ⟨119, .sswu_end, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 0], [1, 2], sswu_end⟩,
  ⟨120, .sswu_point, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1], [1, 1, 1], sswu_point⟩,
  ⟨121, .sswu_encode, [.wide], [.fe, .fe, .fe], [0], [1, 1, 1], sswu_encode⟩,
  ⟨122, .sswu_affine, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 0], [1, 2], sswu_affine⟩,
  ⟨123, .sswu_encode_inverse_in_power, [.wide], [.fe, .fe], [0], [1, 2], sswu_encode_inverse_in_power⟩,
  ⟨124, .sswu_hash, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash⟩,
  ⟨125, .sswu_hash_serial, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_serial⟩,
  ⟨126, .sswu_hash_inverse_in_power, [.wide, .wide], [.fe, .fe], [0, 0], [1, 3], sswu_hash_inverse_in_power⟩,
  ⟨127, .sswu_numerators, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1], [1, 1], sswu_numerators⟩,
  ⟨128, .sswu_scale, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .mask], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1], [1, 1, 0], sswu_scale⟩,
  ⟨129, .sswu_hash_forward, [.wide, .wide], [.fe, .fe], [0, 0], [1, 3], sswu_hash_forward⟩,
  ⟨130, .total_begin, [.bytes], [.fe, .fe, .fe, .fe], [0], [1, 1, 2, 2], total_begin⟩,
  ⟨131, .total_end, [.fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 1, 2, 2, 1], [2, 1, 1], total_end⟩,
  ⟨132, .total_branch, [.bytes], [.fe, .fe, .fe], [0], [2, 1, 1], total_branch⟩,
  ⟨133, .total_twice, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice⟩,
  ⟨134, .total_twice_serial, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_serial⟩,
  ⟨135, .scaled_rhs, [.fe, .fe, .fe, .fe], [.fe, .fe], [4, 1, 1, 1], [1, 3], scaled_rhs⟩,
  ⟨136, .two_symbols, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [1, 2, 1], two_symbols⟩,
  ⟨137, .sixth_begin, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0, 0], [3, 1, 1, 6, 1, 1, 2, 2], sixth_begin_384⟩,
  ⟨138, .sixth_root, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sixth_root_384⟩,
  ⟨139, .sixth_root_inverse_in_power, [.bytes, .bytes], [.fe, .fe], [0, 0], [1, 3], sixth_root_inverse_in_power_384⟩,
  ⟨141, .put_point, [.fe, .fe, .fe], [.fe, .fe, .fe], [3, 2, 2], [3, 2, 2], put_point⟩,
  ⟨142, .put_affine, [.fe, .fe], [.bytes, .bytes], [3, 3], [0, 0], put_affine⟩,
  ⟨143, .derive_a_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_a_projective⟩,
  ⟨144, .derive_a_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_a_affine⟩,
  ⟨145, .derive_a_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_a_serial_projective⟩,
  ⟨146, .derive_a_serial_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_a_serial_affine⟩,
  ⟨147, .derive_b_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_b_projective⟩,
  ⟨148, .derive_b_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_b_affine⟩,
  ⟨149, .derive_b_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], derive_b_x2_projective⟩,
  ⟨150, .derive_b_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes], [0, 0, 0, 0], [0, 0, 0, 0], derive_b_x2_affine⟩,
  ⟨151, .derive_c_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_c_affine⟩,
  ⟨152, .derive_ac_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_ac_affine⟩,
  ⟨153, .derive_c_gcd_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_c_gcd_affine⟩,
  ⟨154, .derive_d_x_only, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_d_x_only⟩,
  ⟨155, .fourth_root_written_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_written_projective⟩,
  ⟨156, .fourth_root_written_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_written_affine⟩,
  ⟨157, .fourth_root_shared_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_shared_projective⟩,
  ⟨158, .fourth_root_shared_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_shared_affine⟩,
  ⟨159, .fourth_root_forward_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_forward_projective⟩,
  ⟨160, .fourth_root_forward_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_forward_affine⟩,
  ⟨161, .fourth_root_forward_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], fourth_root_forward_x2_projective⟩,
  ⟨162, .fourth_root_forward_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes], [0, 0, 0, 0], [0, 0, 0, 0], fourth_root_forward_x2_affine⟩,
  ⟨163, .fourth_root_inverse_in_power_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_inverse_in_power_affine⟩,
  ⟨164, .sswu_hash_projective, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_projective⟩,
  ⟨165, .sswu_hash_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_affine⟩,
  ⟨166, .sswu_hash_serial_projective, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_serial_projective⟩,
  ⟨167, .sswu_hash_serial_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_serial_affine⟩,
  ⟨168, .sswu_hash_forward_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_forward_affine⟩,
  ⟨169, .sswu_hash_inverse_in_power_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_inverse_in_power_affine⟩,
  ⟨170, .sswu_encode_projective, [.wide], [.fe, .fe, .fe], [0], [3, 2, 2], sswu_encode_projective⟩,
  ⟨171, .sswu_encode_affine, [.wide], [.bytes, .bytes], [0], [0, 0], sswu_encode_affine⟩,
  ⟨172, .sswu_encode_inverse_in_power_affine, [.wide], [.bytes, .bytes], [0], [0, 0], sswu_encode_inverse_in_power_affine⟩,
  ⟨173, .total_branch_projective, [.bytes], [.fe, .fe, .fe], [0], [3, 2, 2], total_branch_projective⟩,
  ⟨174, .total_branch_affine, [.bytes], [.bytes, .bytes], [0], [0, 0], total_branch_affine⟩,
  ⟨175, .total_twice_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_projective⟩,
  ⟨176, .total_twice_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], total_twice_affine⟩,
  ⟨177, .total_twice_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_serial_projective⟩,
  ⟨178, .total_twice_serial_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], total_twice_serial_affine⟩,
  ⟨179, .two_symbols_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], two_symbols_projective⟩,
  ⟨180, .two_symbols_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], two_symbols_affine⟩,
  ⟨181, .sixth_root_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sixth_root_projective_384⟩,
  ⟨182, .sixth_root_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], sixth_root_affine_384⟩,
  ⟨183, .sixth_root_inverse_in_power_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], sixth_root_inverse_in_power_affine_384⟩]

def pow_p1d4_only384Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_p1d4, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def pow_m3d4_only384Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_m3d4, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def pow_p1d8_only384Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_p1d8, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def pow_m7d8_only384Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_m7d8, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def pow_p1d12_only384Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_p1d12, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def pow_m11d12_only384Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_m11d12, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def only384Lanes : List (Key × Prog Key Cst) := [
  (.pow_p1d4, pow_p1d4_only384Lanes),
  (.pow_m3d4, pow_m3d4_only384Lanes),
  (.pow_p1d8, pow_p1d8_only384Lanes),
  (.pow_m7d8, pow_m7d8_only384Lanes),
  (.pow_p1d12, pow_p1d12_only384Lanes),
  (.pow_m11d12, pow_m11d12_only384Lanes)]

def entries384Lanes : List (Entry Key Cst) := [
  ⟨25, .fe_chain_mul, [.fe, .fe], [.fe], [1, 1], [1], fe_chain_mul⟩,
  ⟨30, .fe_cneg, [.fe, .mask], [.fe], [1, 0], [2], fe_cneg⟩,
  ⟨34, .fe_equal, [.fe, .fe], [.mask], [2, 1], [0], fe_equal⟩,
  ⟨48, .chain2_step, [.pair, .num, .pair], [.pair], [1, 120, 1], [1], chain2_step⟩,
  ⟨49, .chain2_top, [.pair], [.pair, .pair], [1], [1, 1], chain2_top_384⟩,
  ⟨50, .chain2_p1d4, [.pair], [.pair], [1], [3], chain2_p1d4_384⟩,
  ⟨51, .chain2_p1d8, [.pair], [.pair], [1], [3], chain2_p1d8_384⟩,
  ⟨52, .chain2_m3d4, [.pair], [.pair], [1], [1], chain2_m3d4_384⟩,
  ⟨53, .chain2_m7d8, [.pair], [.pair], [1], [1], chain2_m7d8_384⟩,
  ⟨54, .chain2_top12, [.pair], [.pair, .pair], [1], [1, 1], chain2_top12_384⟩,
  ⟨55, .chain2_p1d12, [.pair], [.pair], [1], [3], chain2_p1d12_384⟩,
  ⟨56, .chain2_m11d12, [.pair], [.pair], [1], [1], chain2_m11d12_384⟩,
  ⟨57, .pow2_p1d4, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d4⟩,
  ⟨58, .pow_p1d4, [.fe], [.fe], [8], [1], pow_p1d4_only384Lanes⟩,
  ⟨59, .pow2_m3d4, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m3d4⟩,
  ⟨60, .pow_m3d4, [.fe], [.fe], [8], [1], pow_m3d4_only384Lanes⟩,
  ⟨61, .pow2_p1d8, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d8⟩,
  ⟨62, .pow_p1d8, [.fe], [.fe], [8], [1], pow_p1d8_only384Lanes⟩,
  ⟨63, .pow2_m7d8, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m7d8⟩,
  ⟨64, .pow_m7d8, [.fe], [.fe], [8], [1], pow_m7d8_only384Lanes⟩,
  ⟨65, .pow2_p1d12, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d12_384⟩,
  ⟨66, .pow_p1d12, [.fe], [.fe], [8], [1], pow_p1d12_only384Lanes⟩,
  ⟨67, .pow2_m11d12, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m11d12_384⟩,
  ⟨68, .pow_m11d12, [.fe], [.fe], [8], [1], pow_m11d12_only384Lanes⟩,
  ⟨69, .curve_rhs, [.fe], [.fe], [2], [2], curve_rhs⟩,
  ⟨70, .abscissa, [.fe], [.fe, .fe], [2], [2, 2], abscissa⟩,
  ⟨71, .other_numerator, [.fe], [.fe], [2], [3], other_numerator⟩,
  ⟨72, .is_root, [.fe, .fe], [.mask], [1, 2], [0], is_root⟩,
  ⟨73, .triple, [.fe], [.fe], [7], [1], triple⟩,
  ⟨74, .nonzero, [.fe], [.fe], [3], [3], nonzero⟩,
  ⟨75, .cross, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe], [4, 3, 3, 3, 1, 1], [5], cross⟩,
  ⟨76, .point_add, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [4, 3, 2, 2, 3, 1], [3, 2, 2], point_add⟩,
  ⟨77, .scale, [.fe, .fe, .fe, .fe], [.fe, .fe], [3, 2, 2, 1], [1, 1], scale⟩,
  ⟨78, .point_to_affine, [.fe, .fe, .fe], [.fe, .fe], [3, 2, 2], [1, 1], point_to_affine⟩,
  ⟨79, .point_to_affine2, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe, .fe], [3, 2, 2, 3, 2, 2], [1, 1, 1, 1], point_to_affine2⟩,
  ⟨80, .mix, [.bytes, .bytes], [.fe, .fe], [0, 0], [2, 3], mix⟩,
  ⟨81, .first_try, [.fe], [.fe, .fe, .fe], [2], [2, 2, 2], first_try⟩,
  ⟨82, .choose_element, [.fe, .fe, .fe, .mask], [.fe, .fe, .fe, .fe], [2, 3, 2, 0], [3, 2, 2, 2], choose_element⟩,
  ⟨83, .signs, [.fe, .fe, .fe, .mask, .mask], [.fe, .mask], [1, 2, 3, 0, 0], [2, 0], signs⟩,
  ⟨84, .assemble, [.fe, .fe, .fe, .fe, .mask], [.fe, .fe, .fe], [3, 2, 2, 2, 0], [2, 1, 1], assemble⟩,
  ⟨85, .select_root, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [2, 3, 2, 1, 2, 2, 2, 2, 1, 1], [2, 1, 1], select_root⟩,
  ⟨86, .derive_a, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_a⟩,
  ⟨87, .derive_a_serial, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_a_serial⟩,
  ⟨88, .derive_b, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_b⟩,
  ⟨89, .derive_b_x2, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [2, 1, 1, 2, 1, 1], derive_b_x2⟩,
  ⟨90, .assemble_affine, [.fe, .fe, .fe, .fe, .mask], [.fe, .fe], [2, 2, 2, 1, 0], [3, 2], assemble_affine⟩,
  ⟨91, .scaled_radicand, [.fe, .fe], [.fe, .fe, .fe], [2, 2], [3, 1, 1], scaled_radicand⟩,
  ⟨92, .root_and_inverse, [.fe, .fe, .fe], [.fe, .fe, .mask], [3, 1, 1], [1, 2, 0], root_and_inverse⟩,
  ⟨93, .finish_affine, [.fe, .fe, .fe, .fe, .fe, .fe, .mask, .mask], [.fe, .fe, .fe], [2, 3, 3, 2, 1, 2, 0, 0], [3, 2, 2], finish_affine⟩,
  ⟨94, .derive_c, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_c⟩,
  ⟨95, .derive_ac, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_ac⟩,
  ⟨96, .derive_c_gcd, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_c_gcd⟩,
  ⟨97, .derive_d, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_d⟩,
  ⟨98, .radicand, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe], [0, 0], [1, 3, 1, 2, 1], radicand⟩,
  ⟨99, .fourth_root_written, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_written⟩,
  ⟨100, .second_radicand, [.fe], [.fe, .fe, .fe, .fe, .fe], [1], [3, 2, 1, 1, 2], second_radicand⟩,
  ⟨101, .first_point, [.fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe, .fe], [1, 1, 2, 2, 3, 0], [1, 1, 1], first_point⟩,
  ⟨102, .fourth_root_shared, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_shared .p384⟩,
  ⟨103, .forward_begin, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0, 0], [1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1], forward_begin⟩,
  ⟨104, .forward_end, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1, 1], [3, 2, 2], forward_end .p384⟩,
  ⟨105, .fourth_root_forward, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_forward⟩,
  ⟨106, .fourth_root_forward_x2, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], fourth_root_forward_x2⟩,
  ⟨107, .fourth_root_inverse_in_power, [.bytes, .bytes], [.fe, .fe], [0, 0], [1, 3], fourth_root_inverse_in_power .p384⟩,
  ⟨108, .sswu_begin, [.wide], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0], [1, 2, 1, 1, 1, 2, 1, 1], sswu_begin .p384⟩,
  ⟨109, .sswu_root, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .mask], [1, 2, 1, 1, 1, 2, 1, 1, 1], [1, 0], sswu_root⟩,
  ⟨110, .sswu_end, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 0], [1, 2], sswu_end⟩,
  ⟨111, .sswu_point, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1], [1, 1, 1], sswu_point⟩,
  ⟨112, .sswu_encode, [.wide], [.fe, .fe, .fe], [0], [1, 1, 1], sswu_encode⟩,
  ⟨113, .sswu_affine, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 0], [1, 2], sswu_affine⟩,
  ⟨114, .sswu_encode_inverse_in_power, [.wide], [.fe, .fe], [0], [1, 2], sswu_encode_inverse_in_power⟩,
  ⟨115, .sswu_hash, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash⟩,
  ⟨116, .sswu_hash_serial, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_serial⟩,
  ⟨117, .sswu_hash_inverse_in_power, [.wide, .wide], [.fe, .fe], [0, 0], [1, 3], sswu_hash_inverse_in_power⟩,
  ⟨118, .sswu_numerators, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1], [1, 1], sswu_numerators⟩,
  ⟨119, .sswu_scale, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .mask], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1], [1, 1, 0], sswu_scale⟩,
  ⟨120, .sswu_hash_forward, [.wide, .wide], [.fe, .fe], [0, 0], [1, 3], sswu_hash_forward⟩,
  ⟨121, .total_begin, [.bytes], [.fe, .fe, .fe, .fe], [0], [1, 1, 2, 2], total_begin⟩,
  ⟨122, .total_end, [.fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 1, 2, 2, 1], [2, 1, 1], total_end⟩,
  ⟨123, .total_branch, [.bytes], [.fe, .fe, .fe], [0], [2, 1, 1], total_branch⟩,
  ⟨124, .total_twice, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice⟩,
  ⟨125, .total_twice_serial, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_serial⟩,
  ⟨126, .scaled_rhs, [.fe, .fe, .fe, .fe], [.fe, .fe], [4, 1, 1, 1], [1, 3], scaled_rhs⟩,
  ⟨127, .two_symbols, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [1, 2, 1], two_symbols⟩,
  ⟨128, .sixth_begin, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0, 0], [3, 1, 1, 6, 1, 1, 2, 2], sixth_begin_384⟩,
  ⟨129, .sixth_root, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sixth_root_384⟩,
  ⟨130, .sixth_root_inverse_in_power, [.bytes, .bytes], [.fe, .fe], [0, 0], [1, 3], sixth_root_inverse_in_power_384⟩,
  ⟨132, .put_point, [.fe, .fe, .fe], [.fe, .fe, .fe], [3, 2, 2], [3, 2, 2], put_point⟩,
  ⟨133, .put_affine, [.fe, .fe], [.bytes, .bytes], [3, 3], [0, 0], put_affine⟩,
  ⟨134, .derive_a_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_a_projective⟩,
  ⟨135, .derive_a_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_a_affine⟩,
  ⟨136, .derive_a_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_a_serial_projective⟩,
  ⟨137, .derive_a_serial_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_a_serial_affine⟩,
  ⟨138, .derive_b_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_b_projective⟩,
  ⟨139, .derive_b_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_b_affine⟩,
  ⟨140, .derive_b_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], derive_b_x2_projective⟩,
  ⟨141, .derive_b_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes], [0, 0, 0, 0], [0, 0, 0, 0], derive_b_x2_affine⟩,
  ⟨142, .derive_c_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_c_affine⟩,
  ⟨143, .derive_ac_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_ac_affine⟩,
  ⟨144, .derive_c_gcd_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_c_gcd_affine⟩,
  ⟨145, .derive_d_x_only, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_d_x_only⟩,
  ⟨146, .fourth_root_written_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_written_projective⟩,
  ⟨147, .fourth_root_written_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_written_affine⟩,
  ⟨148, .fourth_root_shared_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_shared_projective⟩,
  ⟨149, .fourth_root_shared_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_shared_affine⟩,
  ⟨150, .fourth_root_forward_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_forward_projective⟩,
  ⟨151, .fourth_root_forward_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_forward_affine⟩,
  ⟨152, .fourth_root_forward_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], fourth_root_forward_x2_projective⟩,
  ⟨153, .fourth_root_forward_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes], [0, 0, 0, 0], [0, 0, 0, 0], fourth_root_forward_x2_affine⟩,
  ⟨154, .fourth_root_inverse_in_power_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_inverse_in_power_affine⟩,
  ⟨155, .sswu_hash_projective, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_projective⟩,
  ⟨156, .sswu_hash_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_affine⟩,
  ⟨157, .sswu_hash_serial_projective, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_serial_projective⟩,
  ⟨158, .sswu_hash_serial_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_serial_affine⟩,
  ⟨159, .sswu_hash_forward_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_forward_affine⟩,
  ⟨160, .sswu_hash_inverse_in_power_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_inverse_in_power_affine⟩,
  ⟨161, .sswu_encode_projective, [.wide], [.fe, .fe, .fe], [0], [3, 2, 2], sswu_encode_projective⟩,
  ⟨162, .sswu_encode_affine, [.wide], [.bytes, .bytes], [0], [0, 0], sswu_encode_affine⟩,
  ⟨163, .sswu_encode_inverse_in_power_affine, [.wide], [.bytes, .bytes], [0], [0, 0], sswu_encode_inverse_in_power_affine⟩,
  ⟨164, .total_branch_projective, [.bytes], [.fe, .fe, .fe], [0], [3, 2, 2], total_branch_projective⟩,
  ⟨165, .total_branch_affine, [.bytes], [.bytes, .bytes], [0], [0, 0], total_branch_affine⟩,
  ⟨166, .total_twice_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_projective⟩,
  ⟨167, .total_twice_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], total_twice_affine⟩,
  ⟨168, .total_twice_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_serial_projective⟩,
  ⟨169, .total_twice_serial_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], total_twice_serial_affine⟩,
  ⟨170, .two_symbols_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], two_symbols_projective⟩,
  ⟨171, .two_symbols_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], two_symbols_affine⟩,
  ⟨172, .sixth_root_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sixth_root_projective_384⟩,
  ⟨173, .sixth_root_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], sixth_root_affine_384⟩,
  ⟨174, .sixth_root_inverse_in_power_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], sixth_root_inverse_in_power_affine_384⟩]

def chain2_p1d4_521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe2_sqrn, [.r 0, .n 519], 1⟩],
  [.r 1]⟩

def chain2_p1d8_521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe2_sqrn, [.r 0, .n 518], 1⟩],
  [.r 1]⟩

def chain2_ones512_521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_step, [.r 0, .n 8, .r 0], 1⟩,
  /- 2 -/ ⟨.chain2_step, [.r 1, .n 16, .r 1], 1⟩,
  /- 3 -/ ⟨.chain2_step, [.r 2, .n 32, .r 2], 1⟩,
  /- 4 -/ ⟨.chain2_step, [.r 3, .n 64, .r 3], 1⟩,
  /- 5 -/ ⟨.chain2_step, [.r 4, .n 128, .r 4], 1⟩,
  /- 6 -/ ⟨.chain2_step, [.r 5, .n 256, .r 5], 1⟩],
  [.r 6]⟩

def chain2_m3d4_521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_step, [.r 0, .n 1, .r 0], 1⟩,
  /- 2 -/ ⟨.chain2_step, [.r 1, .n 1, .r 0], 1⟩,
  /- 3 -/ ⟨.chain2_step, [.r 2, .n 3, .r 2], 1⟩,
  /- 4 -/ ⟨.chain2_step, [.r 3, .n 1, .r 0], 1⟩,
  /- 5 -/ ⟨.chain2_step, [.r 4, .n 1, .r 0], 1⟩,
  /- 6 -/ ⟨.chain2_ones512, [.r 5], 1⟩,
  /- 7 -/ ⟨.chain2_step, [.r 6, .n 7, .r 4], 1⟩],
  [.r 7]⟩

def chain2_m7d8_521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain2_step, [.r 0, .n 1, .r 0], 1⟩,
  /- 2 -/ ⟨.chain2_step, [.r 1, .n 2, .r 1], 1⟩,
  /- 3 -/ ⟨.chain2_step, [.r 2, .n 2, .r 1], 1⟩,
  /- 4 -/ ⟨.chain2_step, [.r 3, .n 2, .r 1], 1⟩,
  /- 5 -/ ⟨.chain2_ones512, [.r 4], 1⟩,
  /- 6 -/ ⟨.chain2_step, [.r 5, .n 6, .r 3], 1⟩],
  [.r 6]⟩

def swift_rhs_521 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_sqr, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_sqr, [.r 0], 1⟩,
  /- 4 -/ ⟨.fe_mul, [.c .SW_A, .r 2], 1⟩,
  /- 5 -/ ⟨.fe_add, [.r 3, .r 4], 1⟩,
  /- 6 -/ ⟨.fe_mul, [.r 5, .r 0], 1⟩,
  /- 7 -/ ⟨.fe_mul, [.r 2, .r 1], 1⟩,
  /- 8 -/ ⟨.fe_mul, [.c .SW_B, .r 7], 1⟩,
  /- 9 -/ ⟨.fe_add, [.r 6, .r 8], 1⟩,
  /- 10 -/ ⟨.fe_mul, [.r 9, .r 1], 1⟩],
  [.r 10]⟩

def linear_521 : Prog Key Cst := ⟨4, [
  /- 4 -/ ⟨.fe_mul, [.r 0, .r 1], 1⟩,
  /- 5 -/ ⟨.fe_mul, [.r 2, .r 3], 1⟩,
  /- 6 -/ ⟨.fe_add, [.r 4, .r 5], 1⟩],
  [.r 6]⟩

def swiftec_521 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.fe_from_bytes, [.r 0], 1⟩,
  /- 3 -/ ⟨.fe_from_bytes, [.r 1], 1⟩,
  /- 4 -/ ⟨.fe_sqr, [.r 2], 1⟩,
  /- 5 -/ ⟨.triple, [.r 4], 1⟩,
  /- 6 -/ ⟨.fe_add, [.r 5, .c .SW_A4], 1⟩,
  /- 7 -/ ⟨.linear, [.c .SW_X2, .r 4, .c .SW_X1, .r 2], 1⟩,
  /- 8 -/ ⟨.fe_add, [.r 7, .c .SW_X0], 1⟩,
  /- 9 -/ ⟨.fe_mul, [.c .SW_Y1, .r 2], 1⟩,
  /- 10 -/ ⟨.fe_add, [.r 9, .c .SW_Y0], 1⟩,
  /- 11 -/ ⟨.fe_sqr, [.r 3], 1⟩,
  /- 12 -/ ⟨.fe_sub, [.r 6, .r 11], 1⟩,
  /- 13 -/ ⟨.fe_add, [.r 6, .r 11], 1⟩,
  /- 14 -/ ⟨.fe_add, [.r 3, .r 3], 1⟩,
  /- 15 -/ ⟨.fe_mul, [.r 14, .r 6], 1⟩,
  /- 16 -/ ⟨.fe_mul, [.r 15, .r 10], 1⟩,
  /- 17 -/ ⟨.fe_mul, [.r 8, .r 12], 1⟩,
  /- 18 -/ ⟨.fe_sub, [.r 17, .r 16], 1⟩,
  /- 19 -/ ⟨.linear, [.r 10, .r 12, .r 8, .r 14], 1⟩,
  /- 20 -/ ⟨.fe_carry, [.r 19], 1⟩,
  /- 21 -/ ⟨.fe_neg, [.r 20], 1⟩,
  /- 22 -/ ⟨.fe_is_zero, [.r 21], 1⟩,
  /- 23 -/ ⟨.fe_is_zero, [.r 13], 1⟩,
  /- 24 -/ ⟨.mask_or, [.r 22, .r 23], 1⟩,
  /- 25 -/ ⟨.fe_cmov, [.r 21, .c .ONE, .r 22], 1⟩,
  /- 26 -/ ⟨.fe_cmov, [.r 13, .c .ONE, .r 23], 1⟩,
  /- 27 -/ ⟨.fe_mul, [.r 2, .r 25], 1⟩,
  /- 28 -/ ⟨.fe_sqr, [.r 26], 1⟩,
  /- 29 -/ ⟨.fe_add, [.r 25, .r 25], 1⟩,
  /- 30 -/ ⟨.fe_mul, [.r 2, .r 28], 1⟩,
  /- 31 -/ ⟨.fe_sqr, [.r 29], 1⟩,
  /- 32 -/ ⟨.fe_add, [.r 30, .r 31], 1⟩,
  /- 33 -/ ⟨.fe_sub, [.r 18, .r 27], 1⟩,
  /- 34 -/ ⟨.fe_add, [.r 18, .r 27], 1⟩,
  /- 35 -/ ⟨.fe_carry, [.r 34], 1⟩,
  /- 36 -/ ⟨.fe_neg, [.r 35], 1⟩,
  /- 37 -/ ⟨.swift_rhs, [.r 32, .r 28], 1⟩,
  /- 38 -/ ⟨.swift_rhs, [.r 36, .r 29], 1⟩,
  /- 39 -/ ⟨.fe_is_square2, [.r 37, .r 38], 2⟩,
  /- 41 -/ ⟨.fe_cmov, [.r 33, .r 36, .r 40], 1⟩,
  /- 42 -/ ⟨.fe_cmov, [.r 41, .r 32, .r 39], 1⟩,
  /- 43 -/ ⟨.fe_cmov, [.r 29, .r 28, .r 39], 1⟩,
  /- 44 -/ ⟨.swift_rhs, [.r 42, .r 43], 1⟩,
  /- 45 -/ ⟨.pow_p1d4, [.r 44], 1⟩,
  /- 46 -/ ⟨.top_bit, [.r 0], 1⟩,
  /- 47 -/ ⟨.fe_cneg, [.r 45, .r 46], 1⟩,
  /- 48 -/ ⟨.fe_sqr, [.r 43], 1⟩,
  /- 49 -/ ⟨.fe_sqr, [.r 48], 1⟩,
  /- 50 -/ ⟨.fe_mul, [.c .SW_K1, .r 43], 1⟩,
  /- 51 -/ ⟨.fe_add, [.r 42, .r 50], 1⟩,
  /- 52 -/ ⟨.linear, [.r 51, .r 42, .c .SW_K0, .r 48], 1⟩,
  /- 53 -/ ⟨.fe_add, [.r 51, .r 42], 1⟩,
  /- 54 -/ ⟨.fe_carry, [.r 53], 1⟩,
  /- 55 -/ ⟨.linear, [.c .SW_M1, .r 42, .c .SW_M0, .r 43], 1⟩,
  /- 56 -/ ⟨.linear, [.c .SW_N1, .r 42, .c .SW_N0, .r 43], 1⟩,
  /- 57 -/ ⟨.fe_mul, [.r 56, .r 49], 1⟩,
  /- 58 -/ ⟨.fe_sqr, [.r 52], 1⟩,
  /- 59 -/ ⟨.fe_mul, [.r 48, .r 52], 1⟩,
  /- 60 -/ ⟨.fe_mul, [.r 55, .r 59], 1⟩,
  /- 61 -/ ⟨.fe_mul, [.r 42, .r 58], 1⟩,
  /- 62 -/ ⟨.fe_add, [.r 61, .r 60], 1⟩,
  /- 63 -/ ⟨.fe_add, [.r 62, .r 57], 1⟩,
  /- 64 -/ ⟨.fe_mul, [.r 43, .r 52], 1⟩,
  /- 65 -/ ⟨.fe_mul, [.r 63, .r 64], 1⟩,
  /- 66 -/ ⟨.fe_mul_small, [.r 65, .n 5], 1⟩,
  /- 67 -/ ⟨.fe_add, [.r 60, .r 57], 1⟩,
  /- 68 -/ ⟨.fe_add, [.r 67, .r 57], 1⟩,
  /- 69 -/ ⟨.fe_mul, [.r 54, .r 68], 1⟩,
  /- 70 -/ ⟨.linear, [.c .SW_M1, .r 52, .c .SW_N1, .r 48], 1⟩,
  /- 71 -/ ⟨.linear, [.r 58, .r 52, .r 59, .r 70], 1⟩,
  /- 72 -/ ⟨.fe_sub, [.r 71, .r 69], 1⟩,
  /- 73 -/ ⟨.fe_mul, [.r 47, .r 72], 1⟩,
  /- 74 -/ ⟨.fe_mul, [.r 59, .r 58], 1⟩,
  /- 75 -/ ⟨.fe_mul_small, [.r 74, .n 125], 1⟩,
  /- 76 -/ ⟨.fe_cmov, [.r 66, .c .ZERO, .r 24], 1⟩,
  /- 77 -/ ⟨.fe_cmov, [.r 73, .c .ONE, .r 24], 1⟩,
  /- 78 -/ ⟨.fe_cmov, [.r 75, .c .ZERO, .r 24], 1⟩],
  [.r 76, .r 77, .r 78]⟩

def swiftec_projective_521 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.swiftec, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.put_point, [.r 2, .r 3, .r 4], 3⟩],
  [.r 5, .r 6, .r 7]⟩

def swiftec_affine_521 : Prog Key Cst := ⟨2, [
  /- 2 -/ ⟨.swiftec, [.r 0, .r 1], 3⟩,
  /- 5 -/ ⟨.point_to_affine, [.r 2, .r 3, .r 4], 2⟩,
  /- 7 -/ ⟨.put_affine, [.r 5, .r 6], 2⟩],
  [.r 7, .r 8]⟩

def own521 : List (Key × Prog Key Cst) := [
  (.chain2_p1d4, chain2_p1d4_521),
  (.chain2_p1d8, chain2_p1d8_521),
  (.chain2_ones512, chain2_ones512_521),
  (.chain2_m3d4, chain2_m3d4_521),
  (.chain2_m7d8, chain2_m7d8_521),
  (.swift_rhs, swift_rhs_521),
  (.linear, linear_521),
  (.swiftec, swiftec_521),
  (.swiftec_projective, swiftec_projective_521),
  (.swiftec_affine, swiftec_affine_521)]

def chain_step_only521 : Prog Key Cst := ⟨3, [
  /- 3 -/ ⟨.fe_sqrn, [.r 0, .r 1], 1⟩,
  /- 4 -/ ⟨.fe_chain_mul, [.r 3, .r 2], 1⟩],
  [.r 4]⟩

def chain_p1d4_only521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_sqrn, [.r 0, .n 519], 1⟩],
  [.r 1]⟩

def chain_p1d8_only521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_sqrn, [.r 0, .n 518], 1⟩],
  [.r 1]⟩

def chain_ones512_only521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_step, [.r 0, .n 8, .r 0], 1⟩,
  /- 2 -/ ⟨.chain_step, [.r 1, .n 16, .r 1], 1⟩,
  /- 3 -/ ⟨.chain_step, [.r 2, .n 32, .r 2], 1⟩,
  /- 4 -/ ⟨.chain_step, [.r 3, .n 64, .r 3], 1⟩,
  /- 5 -/ ⟨.chain_step, [.r 4, .n 128, .r 4], 1⟩,
  /- 6 -/ ⟨.chain_step, [.r 5, .n 256, .r 5], 1⟩],
  [.r 6]⟩

def chain_m3d4_only521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_step, [.r 0, .n 1, .r 0], 1⟩,
  /- 2 -/ ⟨.chain_step, [.r 1, .n 1, .r 0], 1⟩,
  /- 3 -/ ⟨.chain_step, [.r 2, .n 3, .r 2], 1⟩,
  /- 4 -/ ⟨.chain_step, [.r 3, .n 1, .r 0], 1⟩,
  /- 5 -/ ⟨.chain_step, [.r 4, .n 1, .r 0], 1⟩,
  /- 6 -/ ⟨.chain_ones512, [.r 5], 1⟩,
  /- 7 -/ ⟨.chain_step, [.r 6, .n 7, .r 4], 1⟩],
  [.r 7]⟩

def chain_m7d8_only521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.chain_step, [.r 0, .n 1, .r 0], 1⟩,
  /- 2 -/ ⟨.chain_step, [.r 1, .n 2, .r 1], 1⟩,
  /- 3 -/ ⟨.chain_step, [.r 2, .n 2, .r 1], 1⟩,
  /- 4 -/ ⟨.chain_step, [.r 3, .n 2, .r 1], 1⟩,
  /- 5 -/ ⟨.chain_ones512, [.r 4], 1⟩,
  /- 6 -/ ⟨.chain_step, [.r 5, .n 6, .r 3], 1⟩],
  [.r 6]⟩

def pow_p1d4_only521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_p1d4, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def pow_m3d4_only521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_m3d4, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def pow_p1d8_only521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_p1d8, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def pow_m7d8_only521 : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.fe_carry, [.r 0], 1⟩,
  /- 2 -/ ⟨.chain_m7d8, [.r 1], 1⟩,
  /- 3 -/ ⟨.fe_carry, [.r 2], 1⟩],
  [.r 3]⟩

def only521 : List (Key × Prog Key Cst) := [
  (.chain_step, chain_step_only521),
  (.chain_p1d4, chain_p1d4_only521),
  (.chain_p1d8, chain_p1d8_only521),
  (.chain_ones512, chain_ones512_only521),
  (.chain_m3d4, chain_m3d4_only521),
  (.chain_m7d8, chain_m7d8_only521),
  (.pow_p1d4, pow_p1d4_only521),
  (.pow_m3d4, pow_m3d4_only521),
  (.pow_p1d8, pow_p1d8_only521),
  (.pow_m7d8, pow_m7d8_only521)]

def entries521 : List (Entry Key Cst) := [
  ⟨25, .fe_chain_mul, [.fe, .fe], [.fe], [3, 1], [1], fe_chain_mul⟩,
  ⟨30, .fe_cneg, [.fe, .mask], [.fe], [1, 0], [2], fe_cneg⟩,
  ⟨34, .fe_equal, [.fe, .fe], [.mask], [2, 1], [0], fe_equal⟩,
  ⟨48, .chain2_step, [.pair, .num, .pair], [.pair], [1, 256, 1], [1], chain2_step⟩,
  ⟨49, .chain2_p1d4, [.pair], [.pair], [1], [3], chain2_p1d4_521⟩,
  ⟨50, .chain2_p1d8, [.pair], [.pair], [1], [3], chain2_p1d8_521⟩,
  ⟨51, .chain2_ones512, [.pair], [.pair], [1], [1], chain2_ones512_521⟩,
  ⟨52, .chain2_m3d4, [.pair], [.pair], [1], [1], chain2_m3d4_521⟩,
  ⟨53, .chain2_m7d8, [.pair], [.pair], [1], [1], chain2_m7d8_521⟩,
  ⟨54, .chain_step, [.fe, .num, .fe], [.fe], [1, 256, 1], [1], chain_step_only521⟩,
  ⟨55, .chain_p1d4, [.fe], [.fe], [1], [3], chain_p1d4_only521⟩,
  ⟨56, .chain_p1d8, [.fe], [.fe], [1], [3], chain_p1d8_only521⟩,
  ⟨57, .chain_ones512, [.fe], [.fe], [1], [1], chain_ones512_only521⟩,
  ⟨58, .chain_m3d4, [.fe], [.fe], [1], [1], chain_m3d4_only521⟩,
  ⟨59, .chain_m7d8, [.fe], [.fe], [1], [1], chain_m7d8_only521⟩,
  ⟨60, .pow2_p1d4, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d4⟩,
  ⟨61, .pow_p1d4, [.fe], [.fe], [8], [1], pow_p1d4_only521⟩,
  ⟨62, .pow2_m3d4, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m3d4⟩,
  ⟨63, .pow_m3d4, [.fe], [.fe], [8], [1], pow_m3d4_only521⟩,
  ⟨64, .pow2_p1d8, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d8⟩,
  ⟨65, .pow_p1d8, [.fe], [.fe], [8], [1], pow_p1d8_only521⟩,
  ⟨66, .pow2_m7d8, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m7d8⟩,
  ⟨67, .pow_m7d8, [.fe], [.fe], [8], [1], pow_m7d8_only521⟩,
  ⟨68, .curve_rhs, [.fe], [.fe], [2], [2], curve_rhs⟩,
  ⟨69, .abscissa, [.fe], [.fe, .fe], [2], [2, 2], abscissa⟩,
  ⟨70, .other_numerator, [.fe], [.fe], [2], [3], other_numerator⟩,
  ⟨71, .is_root, [.fe, .fe], [.mask], [1, 2], [0], is_root⟩,
  ⟨72, .triple, [.fe], [.fe], [7], [1], triple⟩,
  ⟨73, .nonzero, [.fe], [.fe], [3], [3], nonzero⟩,
  ⟨74, .cross, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe], [2, 1, 3, 3, 1, 1], [5], cross⟩,
  ⟨75, .point_add, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [2, 1, 1, 2, 3, 1], [3, 2, 2], point_add⟩,
  ⟨76, .scale, [.fe, .fe, .fe, .fe], [.fe, .fe], [3, 2, 2, 1], [1, 1], scale⟩,
  ⟨77, .point_to_affine, [.fe, .fe, .fe], [.fe, .fe], [3, 2, 2], [1, 1], point_to_affine⟩,
  ⟨78, .point_to_affine2, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe, .fe], [3, 2, 2, 3, 2, 2], [1, 1, 1, 1], point_to_affine2⟩,
  ⟨79, .mix, [.bytes, .bytes], [.fe, .fe], [0, 0], [2, 3], mix⟩,
  ⟨80, .first_try, [.fe], [.fe, .fe, .fe], [2], [2, 2, 2], first_try⟩,
  ⟨81, .choose_element, [.fe, .fe, .fe, .mask], [.fe, .fe, .fe, .fe], [2, 3, 2, 0], [3, 2, 2, 2], choose_element⟩,
  ⟨82, .signs, [.fe, .fe, .fe, .mask, .mask], [.fe, .mask], [1, 2, 3, 0, 0], [2, 0], signs⟩,
  ⟨83, .assemble, [.fe, .fe, .fe, .fe, .mask], [.fe, .fe, .fe], [3, 2, 2, 2, 0], [2, 1, 1], assemble⟩,
  ⟨84, .select_root, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [2, 3, 2, 1, 2, 2, 2, 2, 1, 1], [2, 1, 1], select_root⟩,
  ⟨85, .derive_a, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_a⟩,
  ⟨86, .derive_a_serial, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_a_serial⟩,
  ⟨87, .derive_b, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_b⟩,
  ⟨88, .derive_b_x2, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [2, 1, 1, 2, 1, 1], derive_b_x2⟩,
  ⟨89, .assemble_affine, [.fe, .fe, .fe, .fe, .mask], [.fe, .fe], [2, 2, 2, 1, 0], [3, 2], assemble_affine⟩,
  ⟨90, .scaled_radicand, [.fe, .fe], [.fe, .fe, .fe], [2, 2], [3, 1, 1], scaled_radicand⟩,
  ⟨91, .root_and_inverse, [.fe, .fe, .fe], [.fe, .fe, .mask], [3, 1, 1], [1, 2, 0], root_and_inverse⟩,
  ⟨92, .finish_affine, [.fe, .fe, .fe, .fe, .fe, .fe, .mask, .mask], [.fe, .fe, .fe], [2, 3, 3, 2, 1, 2, 0, 0], [3, 2, 2], finish_affine⟩,
  ⟨93, .derive_c, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_c⟩,
  ⟨94, .derive_ac, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_ac⟩,
  ⟨95, .derive_c_gcd, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_c_gcd⟩,
  ⟨96, .derive_d, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_d⟩,
  ⟨97, .radicand, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe], [0, 0], [1, 3, 1, 2, 1], radicand⟩,
  ⟨98, .fourth_root_written, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_written⟩,
  ⟨99, .second_radicand, [.fe], [.fe, .fe, .fe, .fe, .fe], [1], [3, 2, 1, 1, 2], second_radicand⟩,
  ⟨100, .first_point, [.fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe, .fe], [1, 1, 2, 2, 3, 0], [1, 1, 1], first_point⟩,
  ⟨101, .fourth_root_shared, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_shared .p521⟩,
  ⟨102, .forward_begin, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0, 0], [1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1], forward_begin⟩,
  ⟨103, .forward_end, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1, 1], [3, 2, 2], forward_end .p521⟩,
  ⟨104, .fourth_root_forward, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_forward⟩,
  ⟨105, .fourth_root_forward_x2, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], fourth_root_forward_x2⟩,
  ⟨106, .fourth_root_inverse_in_power, [.bytes, .bytes], [.fe, .fe], [0, 0], [1, 3], fourth_root_inverse_in_power .p521⟩,
  ⟨107, .sswu_begin, [.wide], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0], [1, 2, 1, 1, 1, 2, 1, 1], sswu_begin .p521⟩,
  ⟨108, .sswu_root, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .mask], [1, 2, 1, 1, 1, 2, 1, 1, 1], [1, 0], sswu_root⟩,
  ⟨109, .sswu_end, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 0], [1, 2], sswu_end⟩,
  ⟨110, .sswu_point, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1], [1, 1, 1], sswu_point⟩,
  ⟨111, .sswu_encode, [.wide], [.fe, .fe, .fe], [0], [1, 1, 1], sswu_encode⟩,
  ⟨112, .sswu_affine, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 0], [1, 2], sswu_affine⟩,
  ⟨113, .sswu_encode_inverse_in_power, [.wide], [.fe, .fe], [0], [1, 2], sswu_encode_inverse_in_power⟩,
  ⟨114, .sswu_hash, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash⟩,
  ⟨115, .sswu_hash_serial, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_serial⟩,
  ⟨116, .sswu_hash_inverse_in_power, [.wide, .wide], [.fe, .fe], [0, 0], [1, 3], sswu_hash_inverse_in_power⟩,
  ⟨117, .sswu_numerators, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1], [1, 1], sswu_numerators⟩,
  ⟨118, .sswu_scale, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .mask], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1], [1, 1, 0], sswu_scale⟩,
  ⟨119, .sswu_hash_forward, [.wide, .wide], [.fe, .fe], [0, 0], [1, 3], sswu_hash_forward⟩,
  ⟨120, .total_begin, [.bytes], [.fe, .fe, .fe, .fe], [0], [1, 1, 2, 2], total_begin⟩,
  ⟨121, .total_end, [.fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 1, 2, 2, 1], [2, 1, 1], total_end⟩,
  ⟨122, .total_branch, [.bytes], [.fe, .fe, .fe], [0], [2, 1, 1], total_branch⟩,
  ⟨123, .total_twice, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice⟩,
  ⟨124, .total_twice_serial, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_serial⟩,
  ⟨125, .scaled_rhs, [.fe, .fe, .fe, .fe], [.fe, .fe], [4, 1, 1, 1], [1, 3], scaled_rhs⟩,
  ⟨126, .two_symbols, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [1, 2, 1], two_symbols⟩,
  ⟨127, .swift_rhs, [.fe, .fe], [.fe], [5, 4], [1], swift_rhs_521⟩,
  ⟨128, .linear, [.fe, .fe, .fe, .fe], [.fe], [6, 5, 3, 4], [2], linear_521⟩,
  ⟨129, .swiftec, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [1, 1, 1], swiftec_521⟩,
  ⟨131, .put_point, [.fe, .fe, .fe], [.fe, .fe, .fe], [3, 2, 2], [3, 2, 2], put_point⟩,
  ⟨132, .put_affine, [.fe, .fe], [.bytes, .bytes], [3, 3], [0, 0], put_affine⟩,
  ⟨133, .derive_a_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_a_projective⟩,
  ⟨134, .derive_a_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_a_affine⟩,
  ⟨135, .derive_a_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_a_serial_projective⟩,
  ⟨136, .derive_a_serial_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_a_serial_affine⟩,
  ⟨137, .derive_b_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_b_projective⟩,
  ⟨138, .derive_b_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_b_affine⟩,
  ⟨139, .derive_b_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], derive_b_x2_projective⟩,
  ⟨140, .derive_b_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes], [0, 0, 0, 0], [0, 0, 0, 0], derive_b_x2_affine⟩,
  ⟨141, .derive_c_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_c_affine⟩,
  ⟨142, .derive_ac_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_ac_affine⟩,
  ⟨143, .derive_c_gcd_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_c_gcd_affine⟩,
  ⟨144, .derive_d_x_only, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_d_x_only⟩,
  ⟨145, .fourth_root_written_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_written_projective⟩,
  ⟨146, .fourth_root_written_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_written_affine⟩,
  ⟨147, .fourth_root_shared_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_shared_projective⟩,
  ⟨148, .fourth_root_shared_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_shared_affine⟩,
  ⟨149, .fourth_root_forward_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_forward_projective⟩,
  ⟨150, .fourth_root_forward_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_forward_affine⟩,
  ⟨151, .fourth_root_forward_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], fourth_root_forward_x2_projective⟩,
  ⟨152, .fourth_root_forward_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes], [0, 0, 0, 0], [0, 0, 0, 0], fourth_root_forward_x2_affine⟩,
  ⟨153, .fourth_root_inverse_in_power_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_inverse_in_power_affine⟩,
  ⟨154, .sswu_hash_projective, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_projective⟩,
  ⟨155, .sswu_hash_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_affine⟩,
  ⟨156, .sswu_hash_serial_projective, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_serial_projective⟩,
  ⟨157, .sswu_hash_serial_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_serial_affine⟩,
  ⟨158, .sswu_hash_forward_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_forward_affine⟩,
  ⟨159, .sswu_hash_inverse_in_power_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_inverse_in_power_affine⟩,
  ⟨160, .sswu_encode_projective, [.wide], [.fe, .fe, .fe], [0], [3, 2, 2], sswu_encode_projective⟩,
  ⟨161, .sswu_encode_affine, [.wide], [.bytes, .bytes], [0], [0, 0], sswu_encode_affine⟩,
  ⟨162, .sswu_encode_inverse_in_power_affine, [.wide], [.bytes, .bytes], [0], [0, 0], sswu_encode_inverse_in_power_affine⟩,
  ⟨163, .total_branch_projective, [.bytes], [.fe, .fe, .fe], [0], [3, 2, 2], total_branch_projective⟩,
  ⟨164, .total_branch_affine, [.bytes], [.bytes, .bytes], [0], [0, 0], total_branch_affine⟩,
  ⟨165, .total_twice_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_projective⟩,
  ⟨166, .total_twice_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], total_twice_affine⟩,
  ⟨167, .total_twice_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_serial_projective⟩,
  ⟨168, .total_twice_serial_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], total_twice_serial_affine⟩,
  ⟨169, .two_symbols_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], two_symbols_projective⟩,
  ⟨170, .two_symbols_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], two_symbols_affine⟩,
  ⟨171, .swiftec_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], swiftec_projective_521⟩,
  ⟨172, .swiftec_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], swiftec_affine_521⟩]

def pow_p1d4_only521Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_p1d4, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def pow_m3d4_only521Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_m3d4, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def pow_p1d8_only521Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_p1d8, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def pow_m7d8_only521Lanes : Prog Key Cst := ⟨1, [
  /- 1 -/ ⟨.pow2_m7d8, [.r 0, .r 0], 2⟩],
  [.r 1]⟩

def only521Lanes : List (Key × Prog Key Cst) := [
  (.pow_p1d4, pow_p1d4_only521Lanes),
  (.pow_m3d4, pow_m3d4_only521Lanes),
  (.pow_p1d8, pow_p1d8_only521Lanes),
  (.pow_m7d8, pow_m7d8_only521Lanes)]

def entries521Lanes : List (Entry Key Cst) := [
  ⟨25, .fe_chain_mul, [.fe, .fe], [.fe], [1, 1], [1], fe_chain_mul⟩,
  ⟨30, .fe_cneg, [.fe, .mask], [.fe], [1, 0], [2], fe_cneg⟩,
  ⟨34, .fe_equal, [.fe, .fe], [.mask], [2, 1], [0], fe_equal⟩,
  ⟨48, .chain2_step, [.pair, .num, .pair], [.pair], [1, 256, 1], [1], chain2_step⟩,
  ⟨49, .chain2_p1d4, [.pair], [.pair], [1], [3], chain2_p1d4_521⟩,
  ⟨50, .chain2_p1d8, [.pair], [.pair], [1], [3], chain2_p1d8_521⟩,
  ⟨51, .chain2_ones512, [.pair], [.pair], [1], [1], chain2_ones512_521⟩,
  ⟨52, .chain2_m3d4, [.pair], [.pair], [1], [1], chain2_m3d4_521⟩,
  ⟨53, .chain2_m7d8, [.pair], [.pair], [1], [1], chain2_m7d8_521⟩,
  ⟨54, .pow2_p1d4, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d4⟩,
  ⟨55, .pow_p1d4, [.fe], [.fe], [8], [1], pow_p1d4_only521Lanes⟩,
  ⟨56, .pow2_m3d4, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m3d4⟩,
  ⟨57, .pow_m3d4, [.fe], [.fe], [8], [1], pow_m3d4_only521Lanes⟩,
  ⟨58, .pow2_p1d8, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_p1d8⟩,
  ⟨59, .pow_p1d8, [.fe], [.fe], [8], [1], pow_p1d8_only521Lanes⟩,
  ⟨60, .pow2_m7d8, [.fe, .fe], [.fe, .fe], [8, 8], [1, 1], pow2_m7d8⟩,
  ⟨61, .pow_m7d8, [.fe], [.fe], [8], [1], pow_m7d8_only521Lanes⟩,
  ⟨62, .curve_rhs, [.fe], [.fe], [2], [2], curve_rhs⟩,
  ⟨63, .abscissa, [.fe], [.fe, .fe], [2], [2, 2], abscissa⟩,
  ⟨64, .other_numerator, [.fe], [.fe], [2], [3], other_numerator⟩,
  ⟨65, .is_root, [.fe, .fe], [.mask], [1, 2], [0], is_root⟩,
  ⟨66, .triple, [.fe], [.fe], [7], [1], triple⟩,
  ⟨67, .nonzero, [.fe], [.fe], [3], [3], nonzero⟩,
  ⟨68, .cross, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe], [2, 1, 3, 3, 1, 1], [5], cross⟩,
  ⟨69, .point_add, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [2, 1, 1, 2, 3, 1], [3, 2, 2], point_add⟩,
  ⟨70, .scale, [.fe, .fe, .fe, .fe], [.fe, .fe], [3, 2, 2, 1], [1, 1], scale⟩,
  ⟨71, .point_to_affine, [.fe, .fe, .fe], [.fe, .fe], [3, 2, 2], [1, 1], point_to_affine⟩,
  ⟨72, .point_to_affine2, [.fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe, .fe], [3, 2, 2, 3, 2, 2], [1, 1, 1, 1], point_to_affine2⟩,
  ⟨73, .mix, [.bytes, .bytes], [.fe, .fe], [0, 0], [2, 3], mix⟩,
  ⟨74, .first_try, [.fe], [.fe, .fe, .fe], [2], [2, 2, 2], first_try⟩,
  ⟨75, .choose_element, [.fe, .fe, .fe, .mask], [.fe, .fe, .fe, .fe], [2, 3, 2, 0], [3, 2, 2, 2], choose_element⟩,
  ⟨76, .signs, [.fe, .fe, .fe, .mask, .mask], [.fe, .mask], [1, 2, 3, 0, 0], [2, 0], signs⟩,
  ⟨77, .assemble, [.fe, .fe, .fe, .fe, .mask], [.fe, .fe, .fe], [3, 2, 2, 2, 0], [2, 1, 1], assemble⟩,
  ⟨78, .select_root, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [2, 3, 2, 1, 2, 2, 2, 2, 1, 1], [2, 1, 1], select_root⟩,
  ⟨79, .derive_a, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_a⟩,
  ⟨80, .derive_a_serial, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_a_serial⟩,
  ⟨81, .derive_b, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [2, 1, 1], derive_b⟩,
  ⟨82, .derive_b_x2, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [2, 1, 1, 2, 1, 1], derive_b_x2⟩,
  ⟨83, .assemble_affine, [.fe, .fe, .fe, .fe, .mask], [.fe, .fe], [2, 2, 2, 1, 0], [3, 2], assemble_affine⟩,
  ⟨84, .scaled_radicand, [.fe, .fe], [.fe, .fe, .fe], [2, 2], [3, 1, 1], scaled_radicand⟩,
  ⟨85, .root_and_inverse, [.fe, .fe, .fe], [.fe, .fe, .mask], [3, 1, 1], [1, 2, 0], root_and_inverse⟩,
  ⟨86, .finish_affine, [.fe, .fe, .fe, .fe, .fe, .fe, .mask, .mask], [.fe, .fe, .fe], [2, 3, 3, 2, 1, 2, 0, 0], [3, 2, 2], finish_affine⟩,
  ⟨87, .derive_c, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_c⟩,
  ⟨88, .derive_ac, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_ac⟩,
  ⟨89, .derive_c_gcd, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_c_gcd⟩,
  ⟨90, .derive_d, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_d⟩,
  ⟨91, .radicand, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe], [0, 0], [1, 3, 1, 2, 1], radicand⟩,
  ⟨92, .fourth_root_written, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_written⟩,
  ⟨93, .second_radicand, [.fe], [.fe, .fe, .fe, .fe, .fe], [1], [3, 2, 1, 1, 2], second_radicand⟩,
  ⟨94, .first_point, [.fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe, .fe], [1, 1, 2, 2, 3, 0], [1, 1, 1], first_point⟩,
  ⟨95, .fourth_root_shared, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_shared .p521⟩,
  ⟨96, .forward_begin, [.bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0, 0], [1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1], forward_begin⟩,
  ⟨97, .forward_end, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1, 1], [3, 2, 2], forward_end .p521⟩,
  ⟨98, .fourth_root_forward, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_forward⟩,
  ⟨99, .fourth_root_forward_x2, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], fourth_root_forward_x2⟩,
  ⟨100, .fourth_root_inverse_in_power, [.bytes, .bytes], [.fe, .fe], [0, 0], [1, 3], fourth_root_inverse_in_power .p521⟩,
  ⟨101, .sswu_begin, [.wide], [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [0], [1, 2, 1, 1, 1, 2, 1, 1], sswu_begin .p521⟩,
  ⟨102, .sswu_root, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .mask], [1, 2, 1, 1, 1, 2, 1, 1, 1], [1, 0], sswu_root⟩,
  ⟨103, .sswu_end, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 0], [1, 2], sswu_end⟩,
  ⟨104, .sswu_point, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1], [1, 1, 1], sswu_point⟩,
  ⟨105, .sswu_encode, [.wide], [.fe, .fe, .fe], [0], [1, 1, 1], sswu_encode⟩,
  ⟨106, .sswu_affine, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .mask], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 0], [1, 2], sswu_affine⟩,
  ⟨107, .sswu_encode_inverse_in_power, [.wide], [.fe, .fe], [0], [1, 2], sswu_encode_inverse_in_power⟩,
  ⟨108, .sswu_hash, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash⟩,
  ⟨109, .sswu_hash_serial, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_serial⟩,
  ⟨110, .sswu_hash_inverse_in_power, [.wide, .wide], [.fe, .fe], [0, 0], [1, 3], sswu_hash_inverse_in_power⟩,
  ⟨111, .sswu_numerators, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1], [1, 1], sswu_numerators⟩,
  ⟨112, .sswu_scale, [.fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe, .fe], [.fe, .fe, .mask], [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1], [1, 1, 0], sswu_scale⟩,
  ⟨113, .sswu_hash_forward, [.wide, .wide], [.fe, .fe], [0, 0], [1, 3], sswu_hash_forward⟩,
  ⟨114, .total_begin, [.bytes], [.fe, .fe, .fe, .fe], [0], [1, 1, 2, 2], total_begin⟩,
  ⟨115, .total_end, [.fe, .fe, .fe, .fe, .fe], [.fe, .fe, .fe], [1, 1, 2, 2, 1], [2, 1, 1], total_end⟩,
  ⟨116, .total_branch, [.bytes], [.fe, .fe, .fe], [0], [2, 1, 1], total_branch⟩,
  ⟨117, .total_twice, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice⟩,
  ⟨118, .total_twice_serial, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_serial⟩,
  ⟨119, .scaled_rhs, [.fe, .fe, .fe, .fe], [.fe, .fe], [4, 1, 1, 1], [1, 3], scaled_rhs⟩,
  ⟨120, .two_symbols, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [1, 2, 1], two_symbols⟩,
  ⟨121, .swift_rhs, [.fe, .fe], [.fe], [5, 4], [1], swift_rhs_521⟩,
  ⟨122, .linear, [.fe, .fe, .fe, .fe], [.fe], [6, 5, 3, 4], [2], linear_521⟩,
  ⟨123, .swiftec, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [1, 1, 1], swiftec_521⟩,
  ⟨125, .put_point, [.fe, .fe, .fe], [.fe, .fe, .fe], [3, 2, 2], [3, 2, 2], put_point⟩,
  ⟨126, .put_affine, [.fe, .fe], [.bytes, .bytes], [3, 3], [0, 0], put_affine⟩,
  ⟨127, .derive_a_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_a_projective⟩,
  ⟨128, .derive_a_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_a_affine⟩,
  ⟨129, .derive_a_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_a_serial_projective⟩,
  ⟨130, .derive_a_serial_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_a_serial_affine⟩,
  ⟨131, .derive_b_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], derive_b_projective⟩,
  ⟨132, .derive_b_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_b_affine⟩,
  ⟨133, .derive_b_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], derive_b_x2_projective⟩,
  ⟨134, .derive_b_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes], [0, 0, 0, 0], [0, 0, 0, 0], derive_b_x2_affine⟩,
  ⟨135, .derive_c_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_c_affine⟩,
  ⟨136, .derive_ac_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_ac_affine⟩,
  ⟨137, .derive_c_gcd_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], derive_c_gcd_affine⟩,
  ⟨138, .derive_d_x_only, [.bytes, .bytes], [.fe, .fe], [0, 0], [3, 2], derive_d_x_only⟩,
  ⟨139, .fourth_root_written_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_written_projective⟩,
  ⟨140, .fourth_root_written_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_written_affine⟩,
  ⟨141, .fourth_root_shared_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_shared_projective⟩,
  ⟨142, .fourth_root_shared_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_shared_affine⟩,
  ⟨143, .fourth_root_forward_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], fourth_root_forward_projective⟩,
  ⟨144, .fourth_root_forward_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_forward_affine⟩,
  ⟨145, .fourth_root_forward_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe], [0, 0, 0, 0], [3, 2, 2, 3, 2, 2], fourth_root_forward_x2_projective⟩,
  ⟨146, .fourth_root_forward_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes], [0, 0, 0, 0], [0, 0, 0, 0], fourth_root_forward_x2_affine⟩,
  ⟨147, .fourth_root_inverse_in_power_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], fourth_root_inverse_in_power_affine⟩,
  ⟨148, .sswu_hash_projective, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_projective⟩,
  ⟨149, .sswu_hash_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_affine⟩,
  ⟨150, .sswu_hash_serial_projective, [.wide, .wide], [.fe, .fe, .fe], [0, 0], [3, 2, 2], sswu_hash_serial_projective⟩,
  ⟨151, .sswu_hash_serial_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_serial_affine⟩,
  ⟨152, .sswu_hash_forward_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_forward_affine⟩,
  ⟨153, .sswu_hash_inverse_in_power_affine, [.wide, .wide], [.bytes, .bytes], [0, 0], [0, 0], sswu_hash_inverse_in_power_affine⟩,
  ⟨154, .sswu_encode_projective, [.wide], [.fe, .fe, .fe], [0], [3, 2, 2], sswu_encode_projective⟩,
  ⟨155, .sswu_encode_affine, [.wide], [.bytes, .bytes], [0], [0, 0], sswu_encode_affine⟩,
  ⟨156, .sswu_encode_inverse_in_power_affine, [.wide], [.bytes, .bytes], [0], [0, 0], sswu_encode_inverse_in_power_affine⟩,
  ⟨157, .total_branch_projective, [.bytes], [.fe, .fe, .fe], [0], [3, 2, 2], total_branch_projective⟩,
  ⟨158, .total_branch_affine, [.bytes], [.bytes, .bytes], [0], [0, 0], total_branch_affine⟩,
  ⟨159, .total_twice_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_projective⟩,
  ⟨160, .total_twice_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], total_twice_affine⟩,
  ⟨161, .total_twice_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], total_twice_serial_projective⟩,
  ⟨162, .total_twice_serial_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], total_twice_serial_affine⟩,
  ⟨163, .two_symbols_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], two_symbols_projective⟩,
  ⟨164, .two_symbols_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], two_symbols_affine⟩,
  ⟨165, .swiftec_projective, [.bytes, .bytes], [.fe, .fe, .fe], [0, 0], [3, 2, 2], swiftec_projective_521⟩,
  ⟨166, .swiftec_affine, [.bytes, .bytes], [.bytes, .bytes], [0, 0], [0, 0], swiftec_affine_521⟩]

end HashToGroup.Program.Gen
