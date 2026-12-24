import OneHardCode.Pads.Basic
import OneHardCode.Pads.Anticommuting
import Shared.LinearAlgebra.Blocks

/-!
# Separating a secret from its list

On `2 ^ ω` copies, any affine matrix function `Γ(ψ)` is a product `P(Γ) · Θ(ψ) · P'(Γ)`. The outer factors do not depend on
the secret. The middle factor does not depend on `Γ`, and acts only on the copies and on a few more index bits. This is part
(a) of Corollary 10.2. The file `Shorten` gets every constant degree from it by induction, in place of part (b).
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

/-- `Θ` can serve as the middle factor for every `Γ`. -/
def Selector {S : Type} [AddCommGroup S] {a : ℕ} (Θ : S → Square a) (ω : ℕ) : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n],
    ∃ (P : (S → Matrix m n F2) → Matrix (m × Fin (2 ^ ω)) (m × Fin (2 ^ a) ⊕ n × Fin (2 ^ a)) F2)
      (P' : (S → Matrix m n F2) → Matrix (m × Fin (2 ^ a) ⊕ n × Fin (2 ^ a)) (n × Fin (2 ^ ω)) F2), Affine P ∧ Affine P' ∧
      ∀ Γ, Affine Γ → ∀ ψ,
        Γ ψ ⊗ₖ (1 : Square ω) = P Γ * fromBlocks ((1 : Matrix m m F2) ⊗ₖ Θ ψ) 0 0 ((1 : Matrix n n F2) ⊗ₖ Θ ψ) * P' Γ

/-- For secrets of length `2 ^ s` and `2 ^ ω` copies, the middle factor needs only `f` more index bits. -/
def Selects (s ω f : ℕ) : Prop := ∀ S : Space, dim S ≤ 2 ^ s → ∃ Θ : S → Square (ω + f), Affine Θ ∧ Selector Θ ω

theorem Selects.mono {s s' ω f : ℕ} (h : Selects s ω f) (le : s' ≤ s) : Selects s' ω f :=
  fun S short => h S (short.trans (two_pow_le le))

variable {ι : Type} [Fintype ι] {ω a n : ℕ}

/-- Each bit of a string can be read off one matrix `Θ` that is linear in the string. -/
theorem Anticommute.exists_reader [DecidableEq ι] (h : Anticommute ι (Fin (2 ^ ω)) n) (room : 2 ^ ω + n ≤ 2 ^ a) :
    ∃ (Θ : (ι → F2) → Square a) (E : Matrix (Fin (2 ^ ω)) (Fin (2 ^ a)) F2) (E' : Matrix (Fin (2 ^ a)) (Fin (2 ^ ω)) F2)
      (A : ι → Matrix (Fin (2 ^ a)) (Fin (2 ^ ω)) F2) (A' : ι → Matrix (Fin (2 ^ ω)) (Fin (2 ^ a)) F2),
      Affine Θ ∧ ∀ c v, E * Θ c * A v + A' v * Θ c * E' = c v • 1 := by
  obtain ⟨Z, Z', _, _, B, A, A', B', small, small', h⟩ := h
  obtain ⟨L, R, store, affine, stored⟩ := exists_extension (m := Fin (2 ^ ω) ⊕ Z') (n := Z ⊕ Fin (2 ^ ω))
    (m' := Fin (2 ^ a)) (n' := Fin (2 ^ a)) (by simp; omega) (by simp; omega)
  obtain ⟨L₁, R₁, first⟩ := submatrix_eq_mul (m := Fin (2 ^ ω) ⊕ Z') (n := Z ⊕ Fin (2 ^ ω)) .inl .inl
  obtain ⟨L₂, R₂, second⟩ := submatrix_eq_mul (m := Fin (2 ^ ω) ⊕ Z') (n := Z ⊕ Fin (2 ^ ω)) .inr .inr
  let both (v) := fromBlocks (B v) 0 0 (B' v)
  refine ⟨fun c => store (codeword both c), L₁ * L, R * R₂, fun v => R * R₁ * A v, fun v => A' v * L₂ * L,
    ((AffineIn.refl _).additive _ (codeword_add both)).map affine, fun c w => ?_⟩
  have sum := codeword_comp (fun Y => L₁ * Y * R₁ * A w + A' w * (L₂ * Y * R₂))
    (fun _ _ => by simp only [Matrix.mul_add, Matrix.add_mul]; abel) both c
  have term (v) : L₁ * both v * R₁ * A w + A' w * (L₂ * both v * R₂) = if v = w then 1 else 0 := by
    rw [← first, ← second]; exact h v w
  rw [funext term, stored (codeword both c)] at sum
  simp only [Matrix.mul_assoc] at sum ⊢
  exact sum.symm.trans (by simp [codeword_def])

theorem Anticommute.selects {s f : ℕ} (h : ∀ d ≤ 2 ^ s, Anticommute (Option (Fin d)) (Fin (2 ^ ω)) n)
    (room : 2 ^ ω + n ≤ 2 ^ (ω + f)) : Selects s ω f := fun S short => by
  obtain ⟨Θ, E, E', A, A', affine, reads⟩ := (h _ short).exists_reader room
  let bits (ψ : S) (v : Option (Fin (dim S))) : F2 := v.elim 1 (coords S ψ)
  have linear : Affine bits := .pi fun v => by cases v <;> simp only [bits, Option.elim] <;> affine
  refine ⟨fun ψ => Θ (bits ψ), linear.map affine, fun m n _ _ _ _ => ?_⟩
  obtain ⟨list, each, expand⟩ : ∃ list : (S → Matrix m n F2) → Option (Fin (dim S)) → Matrix m n F2,
      (∀ v, Affine fun Γ => list Γ v) ∧ ∀ Γ, Affine Γ → ∀ ψ, Γ ψ = codeword (list Γ) (bits ψ) :=
    ⟨fun Γ v => v.elim (Γ 0) fun i => Γ ((coords S).symm (Pi.single i 1)) - Γ 0,
      fun v => by cases v <;> simp only [Option.elim] <;> affine,
      fun Γ h ψ => (h.expand ψ).trans (by simp [codeword_def, bits])⟩
  refine ⟨fun Γ => fromCols ((1 : Matrix m m F2) ⊗ₖ E) (∑ v, list Γ v ⊗ₖ A' v),
    fun Γ => fromRows (∑ v, list Γ v ⊗ₖ A v) ((1 : Matrix n n F2) ⊗ₖ E'), by affine, by affine, fun Γ h ψ => ?_⟩
  rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows, expand Γ h ψ,
    ← codeword_comp (fun G : Matrix m n F2 => G ⊗ₖ (1 : Square ω)) fun _ _ => add_kronecker _ _ _]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  simp only [Matrix.mul_sum, Matrix.sum_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Finset.sum_add_distrib,
    ← kronecker_add, reads, kronecker_smul, codeword_def]

/-- **The selector** (Corollary 10.2(a)). About `64 s² / ω` more index bits are enough. The constant term of `Γ` needs a label
too, so the labels have `d > s` bits. -/
theorem selects {s q ω : ℕ} (d : ℕ) (short : s < d) (pos : 0 < q) (le : q ≤ d) (room : 64 * d ^ 2 ≤ ω * q) :
    Selects s ω (q + 2) := by
  refine Anticommute.selects (fun k _ => (anticommute pos le room).mono ?_ le_rfl le_rfl) ?_
  · have := Nat.pow_lt_pow_right one_lt_two short
    rw [card_option, card_fun, card_fin, card_fin, ZMod.card]
    omega
  · have := two_pow_le (show ω ≤ ω + q + 1 by omega)
    rw [show ω + (q + 2) = ω + q + 1 + 1 from rfl, Nat.pow_succ 2 (ω + q + 1)]
    omega

end OneHardCode.Pads
