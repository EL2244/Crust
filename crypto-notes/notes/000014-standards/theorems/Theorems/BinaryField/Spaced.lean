import Theorems.BinaryField
import Theorems.Curve.Jacobian

/-!
Products in a binary field that the kernel evaluates quickly. The coefficient of `z^i` is held in bit `11 i` of a number.
The product of two such numbers then holds the product of the polynomials over ℕ, one coefficient in each group of
eleven bits, and the lowest bit of a group is the coefficient modulo 2.
-/
namespace Standards
open Polynomial

namespace Spaced

/-- The polynomial that a number holds. The bits between the multiples of 11 do not count. -/
noncomputable def poly (x : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (x.log2 + 1), monomial i (bit (x.testBit (11 * i)))

theorem coeff_poly (x i : ℕ) : (poly x).coeff i = bit (x.testBit (11 * i)) := by
  simp only [poly, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; rfl

theorem poly_xor (x y : ℕ) : poly (x ^^^ y) = poly x + poly y := by ext i; simp [coeff_poly, bit_xor]

/-- The lowest `n` bits of `x`, moved apart. -/
def spread (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (Nat.shiftLeft (spread (x / 2) n) 11) (x % 2)

/-- The polynomial over ℕ with the coefficients `f 0, …, f (n - 1)`. -/
private noncomputable def digits (f : ℕ → Bool) (n : ℕ) : ℕ[X] := ∑ i ∈ Finset.range n, monomial i (f i).toNat

private theorem coeff_digits (f : ℕ → Bool) (n i : ℕ) : (digits f n).coeff i = if i < n then (f i).toNat else 0 := by
  simp [digits, coeff_monomial]

private theorem testBit_eval (P : ℕ[X]) (h : ∀ i, P.coeff i < 2 ^ 11) (t s : ℕ) (hs : s < 11) :
    (P.eval (2 ^ 11)).testBit (11 * t + s) = (P.coeff t).testBit s := by
  induction t generalizing P with
  | zero => rw [← P.X_mul_divX_add]; simp [-X_mul_divX_add, Nat.testBit_two_pow_mul_add _ (h 0), hs, -Nat.reducePow]
  | succ t ih =>
    rw [← coeff_divX, ← ih _ fun i => coeff_divX (p := P) ▸ h _]
    conv_lhs => rw [← P.X_mul_divX_add, eval_add, eval_mul, eval_X, eval_C, Nat.testBit_two_pow_mul_add _ (h 0)]
    rw [if_no (by omega)]; congr 1; omega

theorem testBit_spread (x n t s : ℕ) (hs : s < 11) :
    (spread x n).testBit (11 * t + s) = (decide (t < n ∧ s = 0) && x.testBit t) := by
  induction n generalizing x t with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, mul_comm, Nat.testBit_two_pow_mul_add _ (by omega)]
    rcases t with _ | t
    · rcases s with _ | s
      · simp
      · simp [hs, Nat.testBit_lt_two_pow (show x % 2 < 2 ^ (s + 1) by
          have := Nat.pow_le_pow_right two_pos (show 1 ≤ s + 1 by omega); omega)]
    · rw [if_no (by omega), show 11 * (t + 1) + s - 11 = 11 * t + s by omega, ih, Nat.testBit_succ]; simp

private theorem ext {x y : ℕ} (h : ∀ t s, s < 11 → x.testBit (11 * t + s) = y.testBit (11 * t + s)) : x = y :=
  Nat.eq_of_testBit_eq fun i => Nat.div_add_mod i 11 ▸ h _ _ (Nat.mod_lt _ (by omega))

theorem spread_lt {x e : ℕ} (h : x < 2 ^ e) (n : ℕ) : spread x n < 2 ^ (11 * e) :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [← Nat.div_add_mod i 11, testBit_spread _ _ _ _ (Nat.mod_lt _ (by omega)),
      Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by omega))), Bool.and_false]

theorem poly_spread {m : ℕ} (a : BitVec m) : poly (spread a.toNat m) = polynomial a := by
  ext i
  have := testBit_spread a.toNat m i 0 (by omega)
  rw [coeff_poly, coeff_polynomial, ← add_zero (11 * i), this, BitVec.testBit_toNat]
  by_cases h : i < m <;> simp [h]
  rw [a.getLsbD_of_ge i (by omega)]

/-- The positions of the coefficients of an element. -/
def mask (m : ℕ) : ℕ := spread (2 ^ m - 1) m

private theorem and_mask (x m : ℕ) : x &&& mask m = (digits (fun i => x.testBit (11 * i)) m).eval (2 ^ 11) :=
  ext fun t s hs => by
    rw [testBit_eval _ (fun i => by rw [coeff_digits]; split <;> grind [Bool.toNat_le]) _ _ hs, coeff_digits,
      Nat.testBit_and, mask, testBit_spread _ _ _ _ hs, Nat.testBit_two_pow_sub_one]
    by_cases h : t < m <;> rcases s with _ | s <;> simp [h]
    · cases x.testBit _ <;> rfl
    · cases x.testBit _ <;> simp [Nat.testBit_succ]

theorem coeff_poly_and_mask (x m i : ℕ) : (poly (x &&& mask m)).coeff i = if i < m then (poly x).coeff i else 0 := by
  have := testBit_spread (2 ^ m - 1) m i 0 (by omega)
  rw [add_zero] at this
  rw [coeff_poly, coeff_poly, Nat.testBit_and, mask, this]
  split <;> simp [*, bit]

theorem poly_and_mask {x m : ℕ} (h : x < 2 ^ (11 * m)) : poly (x &&& mask m) = poly x := by
  ext i
  rw [coeff_poly_and_mask]; split
  · rfl
  · rw [coeff_poly, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; rfl

theorem poly_mul {m : ℕ} (hm : m < 1024) (x y : ℕ) :
    poly ((x &&& mask m) * (y &&& mask m)) = poly (x &&& mask m) * poly (y &&& mask m) := by
  have map (x) : (digits (fun i => Nat.testBit x (11 * i)) m).map (Nat.castRingHom _) = poly (x &&& mask m) := by
    ext i; rw [coeff_map, coeff_digits, coeff_poly_and_mask, coeff_poly]; split <;> [cases Nat.testBit ..; skip] <;> rfl
  rw [← map, ← map, ← Polynomial.map_mul, and_mask, and_mask, ← eval_mul]
  ext t
  rw [coeff_poly, ← add_zero (11 * t), testBit_eval _ _ _ _ (by omega), coeff_map]
  · generalize coeff (R := ℕ) _ t = c
    rw [Nat.testBit_zero, eq_natCast, ← ZMod.natCast_mod]
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> rfl
  · intro i
    rw [coeff_mul]
    by_cases hi : i < 2 * m
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans_lt (by simp; omega)
      rw [coeff_digits, coeff_digits]; split <;> split <;> simp [mul_le_one', Bool.toNat_le]
    · rw [Finset.sum_eq_zero fun j hj => ?_]; · omega
      rw [Finset.mem_antidiagonal] at hj
      rw [coeff_digits, coeff_digits]; split <;> split <;> omega

theorem poly_split (c m : ℕ) : poly c = poly (c % 2 ^ (11 * m)) + X ^ m * poly (c >>> (11 * m)) := by
  ext i
  simp only [coeff_add, coeff_X_pow_mul', coeff_poly, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i < m
  · simp [h, h.not_ge]
  · rw [if_yes (by omega), decide_eq_false (by omega), show 11 * m + 11 * (i - m) = 11 * i by omega]; simp [bit]

/-- The terms from `z^m` on are replaced, with `z^m = r`. The arguments are `mask m`, `11 m` and `r` moved apart. -/
@[inline] def fold (M w r c : ℕ) : ℕ :=
  Nat.xor (Nat.land c (Nat.sub (Nat.pow 2 w) 1)) (Nat.mul (Nat.land (Nat.shiftRight c w) M) (Nat.land r M))

/-- The kernel hashes a number by its lowest 64 bits. This fills those that do not count, so that the hashes differ. -/
@[inline] def salt (w c : ℕ) : ℕ := Nat.xor c (Nat.land (Nat.shiftRight c (Nat.div w 2)) 0xff7feffdffbff7fe)

private theorem salt_spec (w : ℕ) {c n : ℕ} (h : c < 2 ^ n) : salt w c < 2 ^ n ∧ poly (salt w c) = poly c := by
  refine ⟨Nat.xor_lt_two_pow h (Nat.and_le_left.trans_lt ((Nat.shiftRight_le ..).trans_lt h)), ?_⟩
  ext i
  have : Nat.testBit 0xff7feffdffbff7fe (11 * i) = false := by
    by_cases hi : i < 6
    · revert i; decide
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos (show 64 ≤ _ by omega)))
  simp [salt, coeff_poly, this]

def mul (M w r x y : ℕ) : ℕ :=
  seq (salt w (Nat.mul (Nat.land x M) (Nat.land y M))) fun c =>
    seq (fold M w r c) fun c => seq (fold M w r c) (fold M w r)

/-- The moduli for which three replacements are enough. -/
def Fits {m : ℕ} (r : BitVec m) : Prop := m < 1024 ∧ r.toNat < 2 ^ (2 * m / 3)

instance {m : ℕ} (r : BitVec m) : Decidable (Fits r) := inferInstanceAs (Decidable (_ ∧ _))

variable {m : ℕ} {r : BitVec m}

/-- `x` holds the class `a`. -/
structure Holds (r : BitVec m) (x : ℕ) (a : AdjoinRoot (modulus r)) : Prop where
  lt : x < 2 ^ (11 * m)
  eq : .mk _ (poly x) = a

theorem Holds.spread (a : GF2 m r) : Holds r (spread a.val m) a.residue :=
  ⟨spread_lt (BitVec.isLt a) m, congrArg _ (poly_spread a)⟩

theorem Holds.xor {x y a b} (h : Holds r x a) (h' : Holds r y b) : Holds r (Nat.xor x y) (a + b) :=
  ⟨Nat.xor_lt_two_pow h.lt h'.lt, by rw [Nat.xor_eq, poly_xor, map_add, h.eq, h'.eq]⟩

private theorem fold_spec (fits : Fits r) {c d : ℕ} (hd : d ≤ m) (h : c < 2 ^ (11 * (m + d))) :
    fold (mask m) (11 * m) (spread r.toNat m) c < 2 ^ (11 * (m + (d + 2 * m / 3 - m))) ∧
      AdjoinRoot.mk (modulus r) (poly (fold (mask m) (11 * m) (spread r.toNat m) c)) = .mk _ (poly c) := by
  have hi : c >>> (11 * m) < 2 ^ (11 * d) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; convert h using 2; omega
  simp only [fold, Nat.xor_eq, Nat.land_eq, Nat.mul_eq, Nat.shiftRight_eq, Nat.sub_eq, Nat.pow_eq,
    Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · refine Nat.xor_lt_two_pow ((Nat.mod_lt _ (by positivity)).trans_le ?_)
      ((Nat.mul_lt_mul'' (Nat.and_le_left.trans_lt hi) (Nat.and_le_left.trans_lt (spread_lt fits.2 m))).trans_le ?_)
    · exact Nat.pow_le_pow_right two_pos (by omega)
    · rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  · rw [poly_xor, poly_mul fits.1, poly_and_mask (hi.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      poly_and_mask (spread_lt r.isLt m), poly_spread, poly_split c m, AdjoinRoot.mk_eq_mk, modulus]
    exact ⟨-poly (c >>> (11 * m)), by grind⟩

theorem Holds.mul (fits : Fits r) {x y a b} (h : Holds r x a) (h' : Holds r y b) :
    Holds r (mul (mask m) (11 * m) (Spaced.spread r.toNat m) x y) (a * b) := by
  have h₀ : (x &&& mask m) * (y &&& mask m) < 2 ^ (11 * (m + m)) := by
    rw [mul_add, pow_add]; exact Nat.mul_lt_mul'' (Nat.and_le_left.trans_lt h.lt) (Nat.and_le_left.trans_lt h'.lt)
  have hs := salt_spec (11 * m) h₀
  have h₁ := fold_spec fits le_rfl hs.1
  have h₂ := fold_spec fits (by omega) h₁.1
  have h₃ := fold_spec fits (by omega) h₂.1
  simp only [Spaced.mul, seq_eq, Nat.land_eq, Nat.mul_eq]
  refine ⟨h₃.1.trans_le (Nat.pow_le_pow_right two_pos (by omega)), ?_⟩
  rw [h₃.2, h₂.2, h₁.2, hs.2, poly_mul fits.1, poly_and_mask h.lt, poly_and_mask h'.lt, map_mul, h.eq, h'.eq]

/-- The test of equality. -/
theorem Holds.eq_iff {x y a b} (h : Holds r x a) (h' : Holds r y b) :
    Nat.beq (Nat.land x (mask m)) (Nat.land y (mask m)) ↔ a = b := by
  rw [Nat.beq_eq, Nat.land_eq, Nat.land_eq, ← h.eq, ← h'.eq, ← poly_and_mask h.lt, ← poly_and_mask h'.lt]
  refine ⟨fun e => by rw [e], fun e => ?_⟩
  have deg (x) : (poly (x &&& mask m)).degree < m :=
    (degree_lt_iff_coeff_zero ..).2 fun i hi => by rw [coeff_poly_and_mask, if_no (by omega)]
  have := sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_mk.1 e)
    (degree_modulus r ▸ (degree_sub_le ..).trans_lt (max_lt (deg x) (deg y))))
  rw [and_mask, and_mask]; congr 1; ext i
  have := congrArg (coeff · i) this
  simp only [coeff_poly_and_mask] at this
  simp only [coeff_digits]
  split at this <;> simp only [*, ite_true, ite_false]
  rw [coeff_poly, coeff_poly] at this
  revert this; cases x.testBit _ <;> cases y.testBit _ <;> decide

/-- `x` holds the element `a`. -/
def Has (x : ℕ) (a : GF2 m r) : Prop := Holds r x a.residue

theorem Has.spread (a : GF2 m r) : Has (spread a.val m) a := Holds.spread a

theorem Has.zero : Has 0 (0 : GF2 m r) :=
  ⟨by positivity, by rw [GF2.residue_zero, show poly 0 = 0 by ext; simp [coeff_poly, bit], map_zero]⟩

theorem Has.one (hm : 0 < m) : Has 1 (1 : GF2 m r) := by
  refine ⟨Nat.one_lt_two_pow (by omega), (congrArg _ ?_).trans (GF2.residue_eq _).symm⟩
  rw [show (1 : GF2 m r).val = 1 from BitVec.toNat_one hm, polynomialOfNat_one]
  ext i; by_cases h : i = 0 <;> simp [coeff_poly, coeff_one, bit, h, Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem Has.xor {u v} {u' v' : GF2 m r} (hu : Has u u') (hv : Has v v') : Has (Nat.xor u v) (u' + v') := by
  rw [Has, GF2.residue_add]; exact Holds.xor hu hv

theorem Has.mul (fits : Fits r) {u v} {u' v' : GF2 m r} (hu : Has u u') (hv : Has v v') :
    Has (Spaced.mul (mask m) (11 * m) (Spaced.spread r.toNat m) u v) (u' * v') := by
  rw [Has, GF2.residue_mul]; exact Holds.mul fits hu hv

theorem Has.eq_iff {u v} {u' v' : GF2 m r} (hu : Has u u') (hv : Has v v') :
    Nat.beq (Nat.land u (mask m)) (Nat.land v (mask m)) ↔ u' = v' :=
  (Holds.eq_iff hu hv).trans GF2.residue_bijective.1.eq_iff

/-- `x^(2^i)`. -/
def squares (M w r x : ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => seq (mul M w r x x) fun x => squares M w r x i

theorem Holds.squares (fits : Fits r) {x a} (h : Holds r x a) (i : ℕ) :
    Holds r (squares (mask m) (11 * m) (Spaced.spread r.toNat m) x i) (a ^ 2 ^ i) := by
  induction i generalizing x a with
  | zero => simpa [Spaced.squares] using h
  | succ i ih => rw [Spaced.squares, seq_eq, pow_succ', pow_mul, sq]; exact ih (h.mul fits h)

/-- Whether `z^(2^m) = z`. -/
def fixesZ (r : BitVec m) : Bool :=
  seq (mask m) fun M => seq (11 * m) fun w => seq r.toNat fun r => seq (spread r m) fun r =>
    Nat.beq (Nat.land (squares M w r 2048 m) M) (Nat.land 2048 M)

theorem fixesZ_iff (fits : Fits r) (hm : 1 < m) : fixesZ r ↔ AdjoinRoot.root (modulus r) ^ 2 ^ m = .root _ := by
  have : Holds r 2048 (.root _) := by
    refine ⟨Nat.pow_lt_pow_right (a := 2) (m := 11) (by omega) (by omega), congrArg _ ?_⟩
    ext i; rw [coeff_poly, show 2048 = 2 ^ 11 from rfl, Nat.testBit_two_pow, coeff_X]
    by_cases h : 1 = i <;> [subst h; (rw [if_no h, decide_eq_false (by omega)])] <;> rfl
  simp only [fixesZ, seq_eq]
  exact (this.squares fits m).eq_iff this

end Spaced

variable {m : ℕ} {r : BitVec m}

/-- The element `z`. -/
def GF2.z (r : BitVec m) : GF2 m r := BitVec.twoPow m 1

theorem GF2.residue_z (hm : 1 < m) : (z r).residue = .root _ := by
  exact (congrArg (AdjoinRoot.mk _) (polynomial_twoPow hm)).trans (by rw [pow_one, AdjoinRoot.mk_X])

/-- Rabin's test for a prime degree. -/
theorem irreducible_of_fixesZ (hm : m.Prime) (fits : Spaced.Fits r) (h : Spaced.fixesZ r)
    (unit : let z := GF2.z r; (z * z + z)⁻¹ * (z * z + z) = 1) : Irreducible (modulus r) := by
  have deg : (modulus r).natDegree = m := natDegree_eq_of_degree_eq_some (degree_modulus r)
  obtain ⟨g, monic, irr, dvd⟩ := exists_monic_irreducible_factor (modulus r)
    (not_isUnit_of_natDegree_pos _ (deg.symm ▸ hm.pos))
  rw [Spaced.fixesZ_iff fits hm.one_lt, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_mk] at h
  have d := irr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (n := m) (by rw [Nat.card_zmod]; exact dvd.trans h)
  rcases (Nat.dvd_prime hm).1 d with e | e
  · obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq irr.ne_zero).2 e)
    have := congrArg GF2.residue unit
    rw [GF2.residue_mul, GF2.residue_add, GF2.residue_mul, GF2.residue_z hm.one_lt, GF2.residue_eq,
      show (1 : GF2 m r).residue = 1 from residue_one r hm.pos, ← AdjoinRoot.mk_X, ← map_mul, ← map_add,
      ← map_mul, ← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk] at this
    have := (hx.dvd dvd).dvd this
    have xx : ∀ x : ZMod 2, x * x + x = 0 := by decide
    simp [xx] at this
  · rwa [eq_of_monic_of_dvd_of_natDegree_le monic (monic_modulus r) dvd (by omega)]

theorem fixesZ_of_irreducible (hm : 1 < m) (fits : Spaced.Fits r) (h : Irreducible (modulus r)) : Spaced.fixesZ r := by
  have := Fact.mk h
  rw [Spaced.fixesZ_iff fits hm, ← GF2.residue_z hm, ← GF2.residue_pow (by omega), GF2.pow_card]

end Standards
