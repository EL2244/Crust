import Mathlib
import Validator.ValidatorParts.Base
/-! F is a field of 2^128 elements; add, mul, neg, inv are the executable ones. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 20000
set_option linter.style.haveILetI false
namespace ByteValidator
abbrev F2 := ZMod 2
theorem ubit_xor (a b : UInt64) (i) : ubit (a ^^^ b) i = (ubit a i ^^ ubit b i) := by simp [ubit]
theorem ubit_and (a b : UInt64) (i) : ubit (a &&& b) i = (ubit a i && ubit b i) := by simp [ubit]
theorem ubit_or (a b : UInt64) (i) : ubit (a ||| b) i = (ubit a i || ubit b i) := by simp [ubit]
theorem ubit_ge (a : UInt64) {i} (h : 64 ≤ i) : ubit a i = false :=
  Nat.testBit_lt_two_pow (a.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) h))
theorem ubit_ext {a b : UInt64} (h : ∀ i < 64, ubit a i = ubit b i) : a = b :=
  UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => (lt_or_ge i 64).elim (h i) fun g => (ubit_ge a g).trans (ubit_ge b g).symm)
@[simp] theorem ubit_zero (i) : ubit 0 i = false := by simp [ubit]
theorem ubit_ofNat (n i) : ubit (.ofNat n) i = (decide (i < 64) && n.testBit i) := by
  rw [ubit, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow]
namespace F
theorem bit_ge (a : F) {i} (h : 128 ≤ i) : a.bit i = false := by rw [bit, if_neg (by omega), ubit_ge _ (by omega)]
theorem ext_bit {a b : F} (h : ∀ i < 128, a.bit i = b.bit i) : a = b := by
  cases a; cases b; congr 1 <;> refine ubit_ext fun i l => ?_
  · simpa [bit, l] using h i (by omega)
  · simpa [bit] using h (64 + i) (by omega)
theorem bit_add (a b : F) (i) : (a + b).bit i = (a.bit i ^^ b.bit i) := by unfold bit; split <;> exact ubit_xor _ _ _
@[simp] theorem bit_zero (i) : (0 : F).bit i = false := by unfold bit; split <;> exact ubit_zero _
theorem bit_toNat (a : F) (i) : a.toNat.testBit i = a.bit i := by
  rw [toNat, add_comm, Nat.testBit_two_pow_mul_add _ a.lo.toNat_lt]; rfl
theorem bit_ofNat (n i) : (ofNat n).bit i = (decide (i < 128) && n.testBit i) := by
  unfold bit ofNat; split <;> simp only [ubit_ofNat, Nat.testBit_shiftRight]
  · congr 1; simp; omega
  · congr 2; exacts [by simp; omega, by omega]
theorem bit_xb {i} (j) (h : i < 128) : (xb i).bit j = decide (i = j) := by
  rw [xb, bit_ofNat, Nat.testBit_two_pow]; by_cases e : i = j
  · subst e; simp [h]
  · simp [e]
theorem toNat_lt (a : F) : a.toNat < 2 ^ 128 := Nat.lt_pow_two_of_testBit _ fun i h => (bit_toNat a i).trans (bit_ge a h)
@[simp] theorem ofNat_toNat (a : F) : ofNat a.toNat = a := ext_bit fun i h => by simp [bit_ofNat, h, bit_toNat]
theorem toNat_ofNat (n) : (ofNat n).toNat = n % 2 ^ 128 := Nat.eq_of_testBit_eq fun i => by
  rw [bit_toNat, bit_ofNat, Nat.testBit_mod_two_pow]
theorem toNat_inj : Function.Injective toNat := fun a b e => by rw [← ofNat_toNat a, e, ofNat_toNat]
theorem bit_mulX (a : F) {i} (h : i < 128) : a.mulX.bit i = ((decide (0 < i) && a.bit (i - 1)) ^^ (a.bit 127 && Nat.testBit 0x87 i)) := by
  have s : ∀ (w : UInt64) j, j < 64 → ubit (w <<< 1) j = (decide (0 < j) && ubit w (j - 1)) := fun w j l => by
    cases j with
    | zero => simp [ubit, Nat.shiftLeft_eq]
    | succ j => simpa using ubit_shl w (by omega)
  by_cases l : i < 64
  · rw [bit, if_pos l, mulX, ubit_xor, s _ _ l, show a.bit (i - 1) = _ from if_pos (by omega : i - 1 < 64)]
    congr 1; cases a.bit 127 <;> simp [ubit]
  · rw [bit, if_neg l, mulX, ubit_xor, s _ _ (by omega), top, Nat.testBit_lt_two_pow (x := 0x87) ((by decide : 0x87 < 2 ^ 64).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false, Bool.xor_false]
    by_cases e : i = 64
    · subst e; simp only [bit]; cases ubit a.lo 63 <;> simp [ubit]
    · have : ubit (if ubit a.lo 63 then 1 else 0) (i - 64) = false := by
        split; exacts [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega)), ubit_zero _]
      rw [this, bit, if_neg (by omega), show i - 1 - 64 = i - 64 - 1 by omega]
      simp [show 0 < i - 64 by omega, show 0 < i by omega]
section ev
variable {R : Type} [CommRing R] [CharP R 2] (α : R)
/-- The polynomial of a, at α. -/
def ev (a : F) : R := ∑ i ∈ range 128, if a.bit i then α ^ i else 0
theorem ite_xor (x y : Bool) (c : R) : (if (x ^^ y) then c else 0) = (if x then c else 0) + if y then c else 0 := by
  cases x <;> cases y <;> simp [CharTwo.add_self_eq_zero]
theorem ev_add (a b : F) : ev α (a + b) = ev α a + ev α b := by simp only [ev, bit_add, ite_xor, sum_add_distrib]
omit [CharP R 2] in
theorem ev_zero : ev α 0 = 0 := by simp [ev]
omit [CharP R 2] in
theorem ev_xb {i} (h : i < 128) : ev α (xb i) = α ^ i := by simp [ev, bit_xb _ h, h]
variable {α} (hα : α ^ 128 = α ^ 7 + α ^ 2 + α + 1)
include hα
theorem ev_mulX (a : F) : ev α a.mulX = α * ev α a := by
  rw [ev, sum_congr rfl fun i m => by rw [bit_mulX a (mem_range.mp m), ite_xor], sum_add_distrib, sum_range_succ', ev, sum_range_succ (fun i => if a.bit i then α ^ i else 0) 127,
    mul_add, mul_sum]
  congr 1
  · simp [pow_succ']
  · cases a.bit 127
    · simp
    · rw [if_pos rfl, ← pow_succ', hα, ← sum_subset (s₁ := range 8) (by simp) fun i _ m => if_neg (by
        rw [Nat.testBit_lt_two_pow ((by decide : 0x87 < 2 ^ 8).trans_le (Nat.pow_le_pow_right (by decide) (by simpa using m)))]; simp)]
      simp +decide [sum_range_succ]; ring
theorem ev_mul (a b : F) : ev α (a * b) = ev α a * ev α b := by
  have : ∀ n s, ev α ((List.range' s n).foldr (fun i r => r.mulX + if b.bit i then a else 0) 0) =
      ev α a * ∑ i ∈ range n, if b.bit (s + i) then α ^ i else 0 := fun n => by
    induction n with
    | zero => simp [ev_zero]
    | succ n ih =>
      intro s
      rw [List.range'_succ, List.foldr_cons, ev_add, ev_mulX hα, ih, sum_range_succ', mul_add, mul_left_comm, mul_sum]
      congr 1
      · congr 1; exact sum_congr rfl fun i _ => by rw [show s + 1 + i = s + (i + 1) by omega]; split <;> simp [pow_succ']
      · split <;> simp [*, ev_zero]
  have := this 128 0
  simp only [← List.range_eq_range', Nat.zero_add] at this
  rw [show a * b = mul a b from rfl, mul, this, ← ev]
end ev
noncomputable def fpol : F2[X] := X ^ 128 + (X ^ 7 + X ^ 2 + X + 1)
theorem fpol_monic : fpol.Monic ∧ fpol.natDegree = 128 := by unfold fpol; constructor; monicity!; compute_degree!
instance : CharP (AdjoinRoot fpol) 2 :=
  haveI := AdjoinRoot.nontrivial fpol (by rw [degree_eq_natDegree fpol_monic.1.ne_zero, fpol_monic.2]; decide)
  charP_of_injective_algebraMap (algebraMap F2 _).injective 2
theorem root_eq : AdjoinRoot.root fpol ^ 128 = .root fpol ^ 7 + .root fpol ^ 2 + .root fpol + 1 := by
  have := AdjoinRoot.eval₂_root fpol
  generalize AdjoinRoot.root fpol = α at *
  generalize AdjoinRoot.of fpol = g at *
  have e : eval₂ g α fpol = α ^ 128 + (α ^ 7 + α ^ 2 + α + 1) := by
    rw [show eval₂ g α fpol = eval₂ g α (X ^ 128 + (X ^ 7 + X ^ 2 + X + 1)) from rfl]
    simp only [eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one]
  exact CharTwo.add_eq_zero.mp (e ▸ this)
theorem ev_inj' {R : Type} [CommRing R] [CharP R 2] [Algebra F2 R] (P : PowerBasis F2 R) (d : P.dim = 128) :
    Function.Injective (ev P.gen) := fun a b e => by
  have z : ev P.gen (a + b) = 0 := by rw [ev_add, e, CharTwo.add_self_eq_zero]
  refine ext_bit fun i h => ?_
  have := Fintype.linearIndependent_iff.mp P.basis.linearIndependent (fun j => if (a + b).bit j then 1 else 0) (by
    rw [ev, ← d, sum_range] at z
    simpa using z) ⟨i, d ▸ h⟩
  simp only [bit_add] at this
  revert this; cases a.bit i <;> cases b.bit i <;> simp
theorem ev_inj : Function.Injective (ev (AdjoinRoot.root fpol)) := ev_inj' (AdjoinRoot.powerBasis' fpol_monic.1) fpol_monic.2
theorem ev_one {R : Type} [CommRing R] (α : R) : ev α 1 = 1 := (ev_xb α (i := 0) (by decide)).trans (pow_zero _)
@[reducible] def ring : CommRing F := CommRing.ofMinimalAxioms (fun _ _ _ => ev_inj (by simp only [ev_add, add_assoc]))
  (fun _ => ev_inj (by rw [ev_add, ev_zero, zero_add])) (fun a => ev_inj (by rw [ev_add, ev_zero]; exact CharTwo.add_self_eq_zero _))
  (fun _ _ _ => ev_inj (by simp only [ev_mul root_eq, mul_assoc])) (fun _ _ => ev_inj (by simp only [ev_mul root_eq, mul_comm]))
  (fun _ => ev_inj (by rw [ev_mul root_eq, ev_one, one_mul])) fun _ _ _ => ev_inj (by simp only [ev_mul root_eq, ev_add, mul_add])
def finEquiv : F ≃ Fin (2 ^ 128) := ⟨fun a => ⟨_, a.toNat_lt⟩, fun n => ofNat n, ofNat_toNat, fun n => Fin.ext ((toNat_ofNat _).trans (Nat.mod_eq_of_lt n.2))⟩
instance : Finite F := .of_equiv _ finEquiv.symm
noncomputable instance : Fintype F := .ofFinite F
theorem card : Fintype.card F = 2 ^ 128 := (Fintype.card_congr finEquiv).trans (Fintype.card_fin _)
/-! The product on numbers, for the kernel. -/
def xN (a : ℕ) : ℕ := a <<< 1 ^^^ (a >>> 127) * 0x100000000000000000000000000000087
def mulN (a b : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i r => xN r ^^^ (b >>> (127 - i)) % 2 * a) 128
theorem toNat_add (a b : F) : (a + b).toNat = a.toNat ^^^ b.toNat := Nat.eq_of_testBit_eq fun i => by simp [bit_toNat, bit_add]
theorem ite_bit (b i a : ℕ) : (b >>> i) % 2 * a = if b.testBit i then a else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with e | e <;> simp [e]
theorem toNat_mulX (a : F) : a.mulX.toNat = xN a.toNat := Nat.eq_of_testBit_eq fun i => by
  have := a.toNat_lt
  rw [xN, show a.toNat >>> 127 = (a.toNat >>> 127) % 2 by rw [Nat.shiftRight_eq_div_pow]; omega, ite_bit, Nat.testBit_xor, Nat.testBit_shiftLeft,
    bit_toNat, bit_toNat, bit_toNat, show 0x100000000000000000000000000000087 = 2 ^ 128 * 1 + 0x87 from rfl]
  rcases lt_trichotomy i 128 with h | rfl | h
  · rw [bit_mulX a h]; congr 1; cases a.bit 127
    · simp
    · rw [if_pos rfl, Nat.testBit_two_pow_mul_add _ (by decide), if_pos h, Bool.true_and]
  · rw [bit_ge _ le_rfl]; cases a.bit 127 <;> rfl
  · rw [bit_ge _ h.le, bit_ge _ (by omega : 128 ≤ i - 1), Nat.testBit_lt_two_pow (lt_of_lt_of_le (by split <;> decide)
      (Nat.pow_le_pow_right (by decide) (h : 129 ≤ i)))]; simp
theorem toNat_mul (a b : F) : (a * b).toNat = mulN a.toNat b.toNat := by
  have : ∀ n ≤ 128, ((List.range' (128 - n) n).foldr (fun i r => r.mulX + if b.bit i then a else 0) 0).toNat =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i r => xN r ^^^ (b.toNat >>> (127 - i)) % 2 * a.toNat) n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      rw [List.range'_succ, List.foldr_cons, toNat_add, toNat_mulX, show 128 - (n + 1) + 1 = 128 - n by omega, ih (by omega)]
      show _ = _ ^^^ _
      rw [ite_bit, bit_toNat, show 128 - (n + 1) = 127 - n by omega]; split <;> rfl
  have := this 128 le_rfl
  rw [Nat.sub_self, ← List.range_eq_range'] at this
  rw [show a * b = mul a b from rfl, mul, this, mulN]
def frobN (a n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) a (fun _ r => mulN r r) n
section
attribute [local instance] ring
theorem toNat_pow2 (a : F) (n) : (a ^ 2 ^ n).toNat = frobN a.toNat n := by
  induction n with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ n ih => rw [pow_succ, pow_mul, pow_two, toNat_mul, ih]; rfl
theorem dom : IsField F := by
  haveI : Nontrivial F := ⟨0, 1, by decide⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal F
  letI := Ideal.Quotient.field m
  letI := Fintype.ofFinite (F ⧸ m)
  haveI : CharP (F ⧸ m) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    rw [← one_add_one_eq_two, ← map_one (Ideal.Quotient.mk m), ← map_add, show (1 + 1 : F) = 0 by decide, map_zero])
  obtain ⟨d, -, hd⟩ := FiniteField.card (F ⧸ m) 2
  have p : ∀ n (y : F ⧸ m), Function.IsPeriodicPt (· ^ 2) n y ↔ y ^ 2 ^ n = y := fun n y => by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]
  have e1 : xb 1 ^ 2 ^ 128 = xb 1 := toNat_inj ((toNat_pow2 _ _).trans (by decide +kernel))
  have e2 : (xb 1 ^ 2 ^ 64 + xb 1) * ofNat 210407306859290181404817842025723703320 = 1 := toNat_inj (by rw [toNat_mul, toNat_add, toNat_pow2]; decide +kernel)
  have big : 128 ≤ (d : ℕ) := not_lt.mp fun l => by
    have a := ((p d _).mpr (hd ▸ FiniteField.pow_card (Ideal.Quotient.mk m (xb 1)))).gcd ((p 128 _).mpr (by rw [← map_pow, e1]))
    have b := (p 64 _).mp (a.trans_dvd (by have := d.pos; revert this l; generalize (d : ℕ) = n; intro l g; interval_cases n <;> decide))
    have c := congrArg (Ideal.Quotient.mk m) e2
    rw [map_mul, map_add, map_pow, b, CharTwo.add_self_eq_zero, zero_mul, map_one] at c
    exact zero_ne_one c
  have bij := (Fintype.bijective_iff_surjective_and_card (Ideal.Quotient.mk m)).mpr ⟨Ideal.Quotient.mk_surjective, le_antisymm
    (by rw [card, hd]; exact Nat.pow_le_pow_right (by decide) big) (Fintype.card_le_of_surjective _ Ideal.Quotient.mk_surjective)⟩
  exact (RingEquiv.ofBijective _ bij).toMulEquiv.isField (Field.toIsField _)
theorem invGo_eq : ∀ n (s r : F), invGo n s r = r * s ^ (2 ^ (n + 1) - 2)
  | 0, _, _ => by simp [invGo]
  | n + 1, s, r => by
    have : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by omega) 2
    rw [invGo, invGo_eq, mul_assoc, ← pow_succ', ← pow_two, ← pow_mul]; congr 2; rw [pow_succ 2 (n + 1)]; omega
theorem mul_inv' (a : F) (h : a ≠ 0) : a * a⁻¹ = 1 := by
  letI := dom.toField
  have := FiniteField.pow_card_sub_one_eq_one a h
  rw [card] at this
  exact (congrArg _ (invGo_eq 127 a 1)).trans (by rw [one_mul, ← pow_succ']; exact this)
end
instance field : Field F := letI := ring
  Field.ofMinimalAxioms F add_assoc zero_add neg_add_cancel mul_assoc mul_comm one_mul mul_inv' (by decide +kernel) mul_add ⟨0, 1, by decide⟩
instance : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by rw [← one_add_one_eq_two]; decide)
instance : Algebra F2 F := ZMod.algebra F 2
example (a b : F) : field.mul a b = F.mul a b ∧ field.add a b = ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩ := ⟨rfl, rfl⟩
theorem mul_def (a b : F) : a * b = F.mul a b := rfl
end F
set_option allowUnsafeReducibility true in
attribute [irreducible] F.mul F.invGo
end ByteValidator
