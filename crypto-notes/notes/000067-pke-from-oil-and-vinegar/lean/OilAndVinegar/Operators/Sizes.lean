import OilAndVinegar.Background.Samples
import OilAndVinegar.Operators.Tiles

/-!
# Operators of other sizes

An operator may ignore a part of its input and return a corner of its output. So the sides can be any finite types of
suitable sizes.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter Matrix
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] [Coded F] {S T S' T' : ℕ → Type}
  [∀ n, Fintype (S n)] [∀ n, Coded (S n)] [∀ n, Fintype (T n)] [∀ n, Coded (T n)]
  [∀ n, Fintype (S' n)] [∀ n, Coded (S' n)] [∀ n, Fintype (T' n)] [∀ n, Coded (T' n)] {k k' s : ℕ → ℕ}

/-- There is a 0/1 matrix `P` such that `P X Pᵀ` is a corner of `X`, and `Pᵀ Y P` puts `Y` in that corner. -/
theorem exists_corner (hS : Listed enc S) (hS' : Listed enc S') :
    ∃ P : ∀ n, Matrix (S n) (S' n) F, PTime enc P ∧
      ∀ n, card (S n) ≤ card (S' n) → ∀ Y : Matrix (S n) (S n) F, P n * ((P n)ᵀ * Y * P n) * (P n)ᵀ = Y := by
  classical
  obtain ⟨number, _, -⟩ := hS.exists_equivFin
  obtain ⟨number', _, -⟩ := hS'.exists_equivFin
  let P (n : ℕ) : Matrix (S n) (S' n) F := of fun i j => if (number' n j).val = (number n i).val then 1 else 0
  refine ⟨P, by polytime, fun n le Y => ?_⟩
  have place (i : S n) (j : S' n) :
      (number' n j).val = (number n i).val ↔ j = (number' n).symm ((number n i).castLE le) := by
    rw [Equiv.eq_symm_apply, Fin.ext_iff, Fin.val_castLE]
  have inverse : P n * (P n)ᵀ = 1 := by
    ext i i'
    simp [P, Matrix.mul_apply, place, Matrix.one_apply, eq_comm (a := i')]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, inverse, Matrix.mul_one, ← Matrix.mul_assoc, inverse, Matrix.one_mul]

variable [Bits F]

variable (F) in
/-- There are operators from side `S n` to side `T n` that can be drawn in polynomial time and look random on `k n`
random inputs. -/
def HasOperators (S T : ℕ → Type) [∀ n, Fintype (S n)] [∀ n, Coded (S n)] [∀ n, Fintype (T n)] [∀ n, Coded (T n)]
    (k : ℕ → ℕ) : Prop :=
  ∃ keys : ∀ n, Law (Operator F (S n) (T n)),
    PDraw enc keys F ∧ LooksRandom fun n => (keys n).bind fun f => samples (Fin (k n)) f.apply

/-- An operator of side `s n ≥ n` is secure against circuits of size polynomial in `n`. -/
theorem Operators.Suitable.looksRandom_at {ops : Operators F} {γ c₀ : ℝ} (h : ops.Suitable γ c₀)
    (large : ∀ᶠ n in atTop, n ≤ s n) (L : ℕ → Type) [∀ n, Finite (L n)]
    (few : ∀ᶠ n in atTop, Nat.card (L n) ≤ (s n : ℝ) ^ γ) :
    LooksRandom fun n => (ops.keys (s n)).bind fun f => samples (L n) f.apply :=
  LooksRandom.fewer_samples (L := fun n => Fin ⌊(s n : ℝ) ^ γ⌋₊)
    (Indistinguishable.comp h.look_random s (c := 1) (by simpa only [pow_one] using large)) L
    (few.mono fun n few => by simpa using Nat.le_floor few)

theorem Operators.Suitable.hasOperators {ops : Operators F} {γ c₀ : ℝ} (h : ops.Suitable γ c₀) (hs : PTime enc s)
    (large : ∀ᶠ n in atTop, n ≤ s n) (few : ∀ᶠ n in atTop, k n ≤ (s n : ℝ) ^ γ) :
    HasOperators F (fun n => Fin (s n)) (fun n => Fin (ops.t (s n))) k :=
  ⟨fun n => ops.keys (s n), (samplableOver_iff.1 h.samplable).pull s hs,
    h.looksRandom_at large _ (by simpa only [Nat.card_fin] using few)⟩

/-- Operators give operators with larger inputs and smaller outputs. -/
theorem HasOperators.resize [Faithful F] (h : HasOperators F S T k)
    (larger : ∀ᶠ n in atTop, card (S n) ≤ card (S' n)) (smaller : ∀ᶠ n in atTop, card (T' n) ≤ card (T n))
    (hk : PTime enc k := by polytime) (hS : Listed enc S := by polytime) (hT : Listed enc T := by polytime)
    (hS' : Listed enc S' := by polytime) (hT' : Listed enc T' := by polytime) : HasOperators F S' T' k := by
  obtain ⟨keys, drawn, random⟩ := h
  obtain ⟨P, hP, corner_in⟩ := exists_corner (F := F) hS hS'
  obtain ⟨Q, hQ, corner_out⟩ := exists_corner (F := F) hT' hT
  let resized (n : ℕ) (f : Operator F (S n) (T n)) : Operator F (S' n) (T' n) :=
    fun i => (Q n * (f i).1 * P n, (P n)ᵀ * (f i).2 * (Q n)ᵀ)
  have resized_apply (n f) : (resized n f).apply = fun X => Q n * f.apply (P n * X * (P n)ᵀ) * (Q n)ᵀ := by
    ext1 X
    simp only [resized, Operator.apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  refine ⟨fun n => (keys n).map (resized n), by polytime, ?_⟩
  simp only [Law.map_bind, resized_apply]
  exact random.larger_inputs (.fin hk) (fun n X => P n * X * (P n)ᵀ) (fun n Y => (P n)ᵀ * Y * P n)
    (fun n Y => Q n * Y * (Q n)ᵀ) (by simp [Matrix.mul_add, Matrix.add_mul]) (larger.mono corner_in)
    (smaller.mono fun n le => law_eq_unif_of_additive (by simp [Matrix.mul_add, Matrix.add_mul])
      fun Y => ⟨_, corner_out n le Y⟩)

end OilAndVinegar
