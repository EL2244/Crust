import RigidMatrices.Checking.Rules.Loops
import RigidMatrices.BitVec

/-! # Integers, bit strings and digits -/

noncomputable section

namespace RigidMatrices

open Pairing Data Finset

variable {Γ : Type} [Context Γ] {m : Slack} {T a b n : Γ → ℕ} {y z : Γ → ℤ}

/-! ## Integers -/

@[checkable] theorem Reads.toNat (hz : Reads m T z) : Reads m T fun γ => (z γ).toNat :=
  .wordwise (fun a _ => left a) (fun h _ => h.left) hz hz fun _ _ => (left_pair _ _).symm

@[checkable] theorem Reads.int_neg (hz : Reads m T z) : Reads m T fun γ => -z γ :=
  .wordwise (fun a _ => pair (right a) (left a)) (fun h _ => h.right.pair h.left) hz hz fun γ _ => by
    show pair (-z γ).toNat (- -z γ).toNat =
      pair (right (pair (z γ).toNat (-z γ).toNat)) (left (pair (z γ).toNat (-z γ).toNat))
    rw [left_pair, right_pair, neg_neg]

/-- An integer is computed as the difference of two natural numbers. -/
theorem Reads.difference (a b : Γ → ℕ) (same : ∀ γ, z γ = a γ - b γ) (ha : Reads m T a) (hb : Reads m T b) :
    Reads m T z :=
  ((ha.sub hb).prod (hb.sub ha)).of_read fun γ => funext fun _ =>
    show pair (z γ).toNat (-z γ).toNat = pair (a γ - b γ) (b γ - a γ) by have := same γ; rw [Nat.pair_eq_pair]; omega

@[checkable] theorem Reads.natCast (ha : Reads m T a) : Reads m T fun γ => (a γ : ℤ) :=
  .difference a (fun _ => 0) (by simp) ha .const

@[checkable] theorem Reads.int_add (hy : Reads m T y) (hz : Reads m T z) : Reads m T fun γ => y γ + z γ :=
  .difference (fun γ => (y γ).toNat + (z γ).toNat) (fun γ => (-y γ).toNat + (-z γ).toNat) (fun _ => by omega)
    (by checkable) (by checkable)

@[checkable] theorem Reads.int_mul (hy : Reads m T y) (hz : Reads m T z) : Reads m T fun γ => y γ * z γ := by
  refine .difference (fun γ => (y γ).toNat * (z γ).toNat + (-y γ).toNat * (-z γ).toNat)
    (fun γ => (y γ).toNat * (-z γ).toNat + (-y γ).toNat * (z γ).toNat) (fun γ => ?_) (by checkable) (by checkable)
  conv_lhs => rw [← (y γ).toNat_sub_toNat_neg, ← (z γ).toNat_sub_toNat_neg]
  simp only [Int.natCast_add, Int.natCast_mul]
  ring

instance : Summed ℤ where
  sum {_ _ _ T _ f} hn hf := .difference (fun γ => ∑ i, (f γ i).toNat) (fun γ => ∑ i, (-f γ i).toNat)
    (fun γ => by simp only [Nat.cast_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by omega)
    (.sum_nat (T := T) hn hf.toNat) (.sum_nat (T := T) hn hf.int_neg.toNat)

namespace Rewrite

variable {y z : ℤ}

@[checkable] theorem int_smul : y • z = y * z := rfl
@[checkable] theorem nat_smul {a b : ℕ} : a • b = a * b := rfl
@[checkable] theorem int_le : y ≤ z ↔ (y - z).toNat = 0 := by omega
@[checkable] theorem natAbs : z.natAbs = z.toNat + (-z).toNat := by omega

@[checkable] theorem int_div : y / z = (if z = 0 then 0 else if 0 ≤ z then 1 else -1) *
    if 0 ≤ y then ((y.natAbs / z.natAbs : ℕ) : ℤ) else -(((y.natAbs - 1) / z.natAbs + 1 : ℕ) : ℤ) := by
  have positive (k : ℕ) (pos : 0 < k) :
      y / k = if 0 ≤ y then ((y.natAbs / k : ℕ) : ℤ) else -(((y.natAbs - 1) / k + 1 : ℕ) : ℤ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    cases y <;> rfl
  by_cases zero : z = 0
  · simp [zero]
  rw [ite_eq_right zero, ← positive _ (by omega)]
  split_ifs with sign
  · rw [Int.natAbs_of_nonneg sign, Int.one_mul]
  · rw [show (z.natAbs : ℤ) = -z by omega, Int.ediv_neg, Int.neg_mul_neg, Int.one_mul]

@[checkable] theorem int_pow {n : ℕ} :
    z ^ n = if 0 ≤ z ∨ n % 2 = 0 then ((z.natAbs ^ n : ℕ) : ℤ) else -(z.natAbs ^ n : ℕ) := by
  rw [Int.natCast_pow]
  by_cases sign : 0 ≤ z
  · rw [ite_eq_left (.inl sign), Int.natAbs_of_nonneg sign]
  · rw [show (z.natAbs : ℤ) = -z by omega]
    split_ifs with even
    · rw [(Nat.even_iff.2 (by omega)).neg_pow]
    · rw [(Nat.odd_iff.2 (by omega)).neg_pow, neg_neg]

@[checkable] theorem fin_ofNat {n k : ℕ} [NeZero n] :
    (OfNat.ofNat k : Fin n) = ⟨k % n, Nat.mod_lt _ (Nat.pos_of_neZero n)⟩ := rfl

@[checkable] theorem fin_xor {n : ℕ} {i j : Fin n} : i ^^^ j = ⟨(i.1 ^^^ j.1) % n, Nat.mod_lt _ i.pos⟩ := rfl

end Rewrite

/-- A number is brought into a fixed finite ring by way of its residue. -/
@[checkable] theorem Reads.natCast_finite {R : Type} [Ring R] [Data R] [Word R] [Finite R] (ha : Reads m T a) :
    Reads m T fun γ => (a γ : R) :=
  have positive := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite R)
  (Reads.cases (fun (i : Fin (ringChar R)) _ => (i.1 : R)) (fun γ => ⟨a γ % ringChar R, Nat.mod_lt _ positive⟩)
    (by checkable) fun _ => .const).congr fun γ => CharP.cast_eq_mod R (ringChar R) (a γ)

attribute [checkable] Int.emod_def Int.dvd_iff_emod_eq_zero Nat.dvd_iff_mod_eq_zero Nat.testBit_eq_decide_div_mod_eq
  Nat.shiftRight_eq_div_pow Nat.shiftLeft_eq Nat.ModEq Int.ModEq Fin.divNat Fin.modNat Fin.ofNat Fin.rev
  Int.sub_eq_add_neg Fin.add_def Fin.sub_def Fin.neg_def

/-! ## Bit strings -/

section
variable {x : ∀ γ, BitVec (n γ)}

@[checkable] theorem Reads.bitVec_toNat (hx : Reads m T x) : Reads m T fun γ => (x γ).toNat := hx.of_read fun _ => rfl

theorem Reads.of_toNat (hx : Reads m T fun γ => (x γ).toNat) : Reads m T x := hx.of_read fun _ => rfl

@[checkable] theorem Reads.bitVec_ofNat (small : Polylog n) (hn : Reads m (fun _ => 0) n) (ha : Reads m T a) :
    Reads m T fun γ => BitVec.ofNat (n γ) (a γ) := .of_toNat (by simp only [BitVec.toNat_ofNat]; checkable)

@[checkable] theorem Guessable.bitVec (small : Polylog n) (hn : Reads m (fun _ => 0) n) :
    Guessable m fun γ => BitVec (n γ) :=
  Guessable.comap (S := fun γ => BitVec (n γ)) (fun _ => BitVec.toFin) (fun _ i => ⟨⟨i⟩, rfl⟩) (by checkable)

@[checkable] theorem Enumerated.bitVec (small : Polylog n) (hn : Reads m (fun _ => 0) n) :
    Enumerated m (fun γ => 2 ^ n γ) fun γ => BitVec (n γ) :=
  ⟨by checkable, fun _ => .ofFin, fun _ => ⟨fun _ _ => BitVec.ofFin.inj, fun x => ⟨x.toFin, rfl⟩⟩,
    (Reads.id (Γ := Σ γ, Fin (2 ^ n γ))).sigma_snd.of_read fun _ => rfl⟩

theorem mod_two_pow_eq_sum (x n : ℕ) : x % 2 ^ n = ∑ i ∈ range n, 2 ^ i * (x.testBit i).toNat := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ← ih, Nat.mod_pow_succ, Nat.toNat_testBit]

@[checkable] theorem Rewrite.xor_mod {a b n : ℕ} :
    (a ^^^ b) % 2 ^ n = ∑ i ∈ range n, 2 ^ i * (a.testBit i ^^ b.testBit i).toNat := by
  simp only [mod_two_pow_eq_sum, Nat.testBit_xor]

@[checkable] theorem Reads.xor_mod (small : Polylog n) (hn : Reads m (fun _ => 0) n) (ha : Reads m T a)
    (hb : Reads m T b) :
    Reads m T fun γ => (a γ ^^^ b γ) % 2 ^ n γ := by simp only [Rewrite.xor_mod]; checkable

end

namespace Rewrite

variable {n k : ℕ} {x y : BitVec n}

@[checkable] theorem bitVec_xor :
    x ^^^ y = .ofNatLT ((x.toNat ^^^ y.toNat) % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n)) :=
  BitVec.eq_of_toNat_eq ((BitVec.toNat_xor x y).trans (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)).symm)

@[checkable] theorem bitVec_append {y : BitVec k} : x ++ y = .ofNat (n + k) (x.toNat * 2 ^ k + y.toNat) := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt y.isLt, ← BitVec.toNat_append, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

@[checkable] theorem bitVec_literal : (OfNat.ofNat k : BitVec n) = .ofNat n k := rfl

end Rewrite

attribute [checkable] BitVec.extractLsb' BitVec.getLsbD BitVec.cast

@[checkable] theorem Reads.bitVec_ofNatLT {lt : ∀ γ, a γ < 2 ^ n γ} (ha : Reads m T a) :
    Reads m T fun γ => BitVec.ofNatLT (a γ) (lt γ) := .of_toNat ha

/-! ## Short arrays are run through as the digits of a number -/

@[checkable] theorem Enumerated.pi {κ : Γ → Type} [∀ γ, Data (κ γ)] (small : Polylog n) (hn : Reads m (fun _ => 0) n)
    (hκ : Enumerated m a κ) : Enumerated m (fun γ => a γ ^ n γ) fun γ => Fin (n γ) → κ γ := by
  obtain ⟨ha, nth, onto, hnth⟩ := hκ
  have digits : Reads m (fun _ => 0) fun x : Σ γ, Fin (a γ ^ n γ) × Fin (n γ) =>
      finFunctionFinEquiv.symm x.2.1 x.2.2 := .of_val (by simp only [finFunctionFinEquiv_symm_apply_val]; checkable)
  exact ⟨by checkable, fun γ x i => nth γ (finFunctionFinEquiv.symm x i),
    fun γ => (onto γ).comp_left.comp finFunctionFinEquiv.symm.bijective, by checkable⟩

end RigidMatrices
