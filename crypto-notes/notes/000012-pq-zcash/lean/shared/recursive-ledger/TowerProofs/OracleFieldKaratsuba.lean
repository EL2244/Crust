import TowerProofs.OracleFieldWords
/-! The product of the field by integer products of words with holes, and Karatsuba. -/
set_option maxRecDepth 20000
namespace TowerProofs.GSeal.ImagePinning.W
open Q
/-- the low 32 bits of u, v, multiplied without carries -/
@[inline] def c32 (u v : UInt64) : UInt64 := let m : UInt64 := 0x11111111; let M : UInt64 := 0x0111111111111111
  let a := u &&& m; let b := u >>> 1 &&& m; let c := u >>> 2 &&& m; let d := u >>> 3 &&& m; let e := v &&& m; let f := v >>> 1 &&& m; let g := v >>> 2 &&& m; let h := v >>> 3 &&& m
  (a * e &&& M) ^^^ ((a * f ^^^ b * e) &&& M) <<< 1 ^^^ ((a * g ^^^ b * f ^^^ c * e) &&& M) <<< 2 ^^^ ((a * h ^^^ b * g ^^^ c * f ^^^ d * e) &&& M) <<< 3 ^^^ ((b * h ^^^ c * g ^^^ d * f) &&& M) <<< 4 ^^^ ((c * h ^^^ d * g) &&& M) <<< 5 ^^^ (d * h &&& M) <<< 6
@[inline] def c64 (u v : UInt64) : W := let p := c32 u v; let r := c32 (u >>> 32) (v >>> 32); let q := c32 (u ^^^ u >>> 32) (v ^^^ v >>> 32) ^^^ p ^^^ r; ⟨r ^^^ q >>> 32, p ^^^ q <<< 32⟩
/-- x X^128 -/
@[inline] def red (x : UInt64) : W := ⟨x >>> 63 ^^^ x >>> 62 ^^^ x >>> 57, x ^^^ x <<< 1 ^^^ x <<< 2 ^^^ x <<< 7⟩
@[inline] def mulK (a b : W) : W := let p := c64 a.l b.l; let r := c64 a.h b.h; let q := c64 (a.l ^^^ a.h) (b.l ^^^ b.h) + p + r; let s := red r.h; let t := red (r.l ^^^ q.h ^^^ s.h); ⟨p.h ^^^ q.l ^^^ s.l ^^^ t.h, p.l ^^^ t.l⟩
/-- s + (h, l) b -/
def mac (h l : UInt64) (b : @& W) (s : W) : W := if h = 0 ∧ l = 0 ∨ b.h = 0 ∧ b.l = 0 then s else if h = 0 ∧ l = 1 then s + b else s + mulK ⟨h, l⟩ b
@[inline] def mulF (a b : W) : W := mac a.h a.l b 0
def E (n : ℕ) : Q := BitVec.ofNat 128 n
theorem E_xor (a b) : E (a ^^^ b) = E a + E b := BitVec.ofNat_xor
theorem mulX (q : Q) : E 2 * q = xt q := by
  have z : ∀ n a i, 2 ≤ i → go 2#128 n a i = 0#128 := fun n => by
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih => intro a i u; rw [go, ih _ _ (by omega), if_neg, BitVec.xor_zero]; rw [show 2#128 = BitVec.twoPow 128 1 from rfl, BitVec.getLsbD_twoPow]; simp; omega
  rw [mul_comm]; refine (iK_inj ((i_mul ..).trans (iK_mul ..).symm)).trans (show kmul q 2#128 = _ from ?_); unfold kmul
  generalize (q : BitVec 128) = y; rw [show go 2#128 128 y 0 = _ ^^^ (_ ^^^ go 2#128 126 _ 2) from rfl, z _ _ _ le_rfl]; simp
theorem E_sh (n) : ∀ k, n * 2 ^ k < 2 ^ 128 → E 2 ^ k * E n = E (n <<< k)
  | 0, _ => by simp
  | k + 1, h => by
    rw [pow_succ, ← mul_assoc] at h; rw [pow_succ', mul_assoc, E_sh n k (by omega), mulX, Nat.shiftLeft_succ, Nat.shiftLeft_eq]
    refine (congrArg (_ ^^^ ·) (if_neg ?_)).trans (BitVec.xor_zero.trans ?_); swap
    · apply BitVec.eq_of_toNat_eq; simp [E, Nat.shiftLeft_eq, mul_comm]
    · rw [E, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (show n * 2 ^ k < 2 ^ 127 by omega)]; simp
theorem X128 : E 2 ^ 128 = E 2 ^ 7 + E 2 ^ 2 + E 2 + 1 := by
  have := fun k h => (mul_one _).symm.trans (E_sh 1 k h)
  rw [pow_succ', this 127 (by norm_num), this 7 (by norm_num), this 2 (by norm_num), mulX]; exact BitVec.eq_of_toNat_eq (by decide)
def e (u : UInt64) : Q := E u.toNat
theorem e_xor (a b) : e (a ^^^ b) = e a + e b := by rw [e, UInt64.toNat_xor, E_xor]; rfl
theorem cut (k n) (h : n < 2 ^ 128) : E n = E 2 ^ k * E (n >>> k) + E (n % 2 ^ k) := by
  rw [E_sh _ _ (by rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_mul_le_self ..).trans_lt h), ← E_xor]; congr 1
  exact Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases c : i < k; simp [c, c.not_ge]; simp [c, Nat.le_of_not_lt c]
theorem φ_e (a : W) : φ a = E 2 ^ 64 * e a.h + e a.l := by
  have h := a.h.toNat_lt; have l := a.l.toNat_lt
  have : φ a = E (a.h.toNat * 2 ^ 64 + a.l.toNat) := BitVec.eq_of_toNat_eq (by
    show (a.h.toBitVec ++ a.l.toBitVec).toNat = _
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.l.toBitVec.isLt, E, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]; rfl)
  rw [this, cut 64 _ (by omega), Nat.shiftRight_eq_div_pow, show _ / 2 ^ 64 = a.h.toNat by omega, show _ % 2 ^ 64 = a.l.toNat by omega]; rfl
theorem sh (u k j : UInt64) (h : k.toNat + j.toNat = 64 ∧ 0 < k.toNat ∧ 0 < j.toNat) : e (u <<< k) = E 2 ^ k.toNat * e u + E 2 ^ 64 * e (u >>> j) := by
  have := u.toNat_lt; have p : u.toNat * 2 ^ k.toNat < 2 ^ 128 := (Nat.mul_lt_mul'' this (Nat.pow_lt_pow_right (by omega) (show k.toNat < 64 by omega))).trans_eq (by norm_num)
  rw [e, e, e, E_sh _ _ p, cut 64 (_ <<< _) (by rwa [Nat.shiftLeft_eq]), UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (show k.toNat < 64 by omega), Nat.mod_eq_of_lt (show j.toNat < 64 by omega), ← h.1, Nat.shiftRight_add, Nat.shiftLeft_shiftRight, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
def gen : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => (gen n).flatMap fun z => [16 * z, 16 * z + 1]
theorem mem_gen : ∀ n a, a &&& (16 ^ n / 15) ∈ gen n
  | 0, a => by simp [gen]
  | n + 1, a => by
    have m : 16 ^ n % 15 = 1 := by simp [Nat.pow_mod]
    have u := @Nat.and_div_two_pow a (16 ^ (n + 1) / 15) 4; have v := @Nat.and_mod_two_pow a (16 ^ (n + 1) / 15) 4
    rw [show 16 ^ (n + 1) / 15 / 2 ^ 4 = 16 ^ n / 15 by omega] at u; rw [show 16 ^ (n + 1) / 15 % 2 ^ 4 = 1 by omega, Nat.and_one_is_mod] at v
    exact List.mem_flatMap.2 ⟨_, mem_gen n (a / 2 ^ 4), by simp only [List.mem_cons, List.not_mem_nil]; omega⟩
theorem holes : ∀ n ≤ 8, ∀ s ∈ gen n, ∀ t ∈ gen 8, E (s * t &&& 0x0111111111111111) = E s * E t
  | 0, _, s, m, t, _ => by cases List.mem_singleton.1 m; simp; exact (zero_mul _).symm
  | n + 1, u, s, m, t, o => by
    have D : ((List.range 8).all fun n => (gen n).all fun z => (gen 8).all fun t => let y := (z * t &&& 0x0111111111111111) <<< 4
      z < 2 ^ 28 && 16 * z + 1 == z <<< 4 ^^^ 1 && 16 * z * t &&& 0x0111111111111111 == y && (16 * z + 1) * t &&& 0x0111111111111111 == y ^^^ t) = true := by decide +kernel
    obtain ⟨z, a, b⟩ := List.mem_flatMap.1 m
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at D
    obtain ⟨⟨⟨d0, d1⟩, d2⟩, d3⟩ := D n u z a t o
    have y := E_sh (z * t &&& 0x0111111111111111) 4 (by have := @Nat.and_le_right (z * t) 0x0111111111111111; omega); have x := E_sh z 4 (by omega)
    rw [holes n (by omega) z a t o] at y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at b
    obtain rfl | rfl := b
    · rw [d2, ← y, show 16 * z = z <<< 4 by rw [Nat.shiftLeft_eq]; omega, ← x, mul_assoc]
    · rw [d3, d1, E_xor, E_xor, ← y, ← x, show E 1 = 1 from rfl]; ring
theorem hole (a b : UInt64) : e ((a &&& 0x11111111) * (b &&& 0x11111111) &&& 0x0111111111111111) = e (a &&& 0x11111111) * e (b &&& 0x11111111) := by
  have l : ∀ a : UInt64, (a &&& 0x11111111).toNat < 2 ^ 32 := fun a => by rw [UInt64.toNat_and]; exact Nat.and_le_right.trans_lt (by decide)
  rw [e, UInt64.toNat_and, UInt64.toNat_mul, Nat.mod_eq_of_lt ((Nat.mul_lt_mul'' (l a) (l b)).trans_eq (by norm_num))]
  exact holes 8 le_rfl _ (by rw [UInt64.toNat_and]; exact mem_gen 8 _) _ (by rw [UInt64.toNat_and]; exact mem_gen 8 _)
def L (u : UInt64) : Q := E (u.toNat % 2 ^ 32)
theorem sm_sh (u m k : UInt64) (h : m.toNat < 2 ^ 57 ∧ k.toNat < 7) : e ((u &&& m) <<< k) = E 2 ^ k.toNat * e (u &&& m) := by
  have : (u &&& m).toNat * 2 ^ k.toNat < 2 ^ 64 := (Nat.mul_lt_mul'' (show _ < 2 ^ 57 by rw [UInt64.toNat_and]; exact Nat.and_le_right.trans_lt h.1) (Nat.pow_lt_pow_right (by omega) h.2)).trans_eq (by norm_num)
  rw [e, e, E_sh _ _ (by omega), UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show k.toNat < 64 by omega), Nat.mod_eq_of_lt (by rwa [Nat.shiftLeft_eq])]
theorem split_four_slices (u : UInt64) : L u = e (u &&& 0x11111111) + E 2 * e (u >>> 1 &&& 0x11111111) + E 2 ^ 2 * e (u >>> 2 &&& 0x11111111) + E 2 ^ 3 * e (u >>> 3 &&& 0x11111111) := by
  have s := fun a k (h : k < 4) => E_sh (a &&& 0x11111111) k ((Nat.mul_lt_mul'' (show _ < 2 ^ 32 from Nat.and_le_right.trans_lt (by decide)) (Nat.pow_lt_pow_right (by omega) h)).trans (by norm_num))
  have t : ∀ i, 32 ≤ i + 3 → Nat.testBit 0x11111111 i = false := fun i h => Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by omega) (show 29 ≤ i by omega)))
  show E _ = E (_ &&& 0x11111111) + _ * E (u.toNat >>> 1 &&& 0x11111111) + _ * E (u.toNat >>> 2 &&& 0x11111111) + _ * E (u.toNat >>> 3 &&& 0x11111111)
  rw [s _ 2 (by omega), s _ 3 (by omega), ← pow_one (E 2), s _ 1 (by omega), ← E_xor, ← E_xor, ← E_xor]; congr 1
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  change _ = (((u.toNat.testBit i && _) ^^ _) ^^ _ ^^ _); generalize u.toNat.testBit = f
  by_cases c : i < 32
  · interval_cases i <;> simp [Nat.testBit]
  · simp [c, t i (by omega), t (i - 1) (by omega), t (i - 2) (by omega), t (i - 3) (by omega)]
theorem e_c32 (u v) : e (c32 u v) = L u * L v := by
  have d : ∀ a b c : UInt64, (a ^^^ b) &&& c = a &&& c ^^^ b &&& c := fun a b c => UInt64.toNat_inj.1 (by simp [Nat.and_xor_distrib_right])
  simp only [c32, e_xor]
  rw [sm_sh _ _ 1 (by decide), sm_sh _ _ 2 (by decide), sm_sh _ _ 3 (by decide), sm_sh _ _ 4 (by decide), sm_sh _ _ 5 (by decide), sm_sh _ _ 6 (by decide)]
  simp only [d, e_xor, hole, split_four_slices, UInt64.reduceToNat]; ring
theorem φ_c64 (u v) : φ (c64 u v) = e u * e v := by
  have x : ∀ a b, L (a ^^^ b) = L a + L b := fun a b => by rw [L, UInt64.toNat_xor, Nat.xor_mod_two_pow, E_xor]; rfl
  have c : ∀ u, e u = E 2 ^ 32 * L (u >>> 32) + L u := fun u => by
    have := u.toNat_lt; rw [e, cut 32 _ (by omega), L, L, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (a := _ >>> _) (by show _ >>> 32 < _; omega)]; rfl
  have := two0 (K := Q)
  rw [φ_e, c u, c v]; simp only [c64, e_xor, sh _ 32 32 (by decide), e_c32, x, UInt64.reduceToNat]; generalize e (_ >>> (32 : UInt64)) = Z
  linear_combination (E 2 ^ 64 * Z + E 2 ^ 32 * (L u * L v + L (u >>> 32) * L (v >>> 32))) * this
theorem φ_red (x) : φ (red x) = E 2 ^ 128 * e x := by
  have := two0 (K := Q)
  rw [φ_e, X128]; simp only [red, e_xor, sh _ 1 63 (by decide), sh _ 2 62 (by decide), sh _ 7 57 (by decide), UInt64.reduceToNat]
  linear_combination E 2 ^ 64 * (e (x >>> 63) + e (x >>> 62) + e (x >>> 57)) * this
theorem φ_mulK (a b) : φ (mulK a b) = φ a * φ b := by
  have := two0 (K := Q)
  have p := φ_c64 a.l b.l; have r := φ_c64 a.h b.h; have q := φ_c64 (a.l ^^^ a.h) (b.l ^^^ b.h)
  unfold mulK; generalize c64 a.l b.l = P, c64 a.h b.h = R, c64 (a.l ^^^ a.h) _ = S at *
  have s := φ_red R.h; have y := φ_add (S + P) R; rw [φ_add S] at y; dsimp only; generalize S + P + R = U, red R.h = V at *
  have t := φ_red (R.l ^^^ U.h ^^^ V.h); generalize red _ = Z at *
  simp only [φ_e, e_xor, show E 2 ^ 128 = E 2 ^ 64 * E 2 ^ 64 by ring] at *; generalize E 2 ^ 64 = T at *
  linear_combination (1 + T) * p + t + T * y + T * s + (T ^ 2 + T) * r + T * q + T * (e a.l * e b.l + e a.h * e b.h) * this
theorem φ_inj {a b : W} (h : φ a = φ b) : a = b := by cases a; cases b; exact congrArg₂ _ ((hi_jn ..).symm.trans ((congrArg hi h).trans (hi_jn ..))) ((lo_jn ..).symm.trans ((congrArg lo h).trans (lo_jn ..)))
theorem mac_eq (h l b s) : mac h l b s = s + ⟨h, l⟩ * b := φ_inj (by
  obtain ⟨u, v⟩ := b; unfold mac; rw [φ_add, φ_mul]; split_ifs with x y
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := x <;> simp [show φ ⟨0, 0⟩ = 0 from φ0]
  · obtain ⟨rfl, rfl⟩ := y; rw [φ_add, show φ ⟨0, 1⟩ = 1 by decide, one_mul]
  · rw [φ_add, φ_mulK])
theorem mulF_eq (a b) : mulF a b = a * b := (mac_eq ..).trans (φ_inj (by simp))
#print axioms mulF_eq
end TowerProofs.GSeal.ImagePinning.W
