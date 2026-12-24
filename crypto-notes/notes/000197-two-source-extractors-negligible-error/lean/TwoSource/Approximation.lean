import TwoSource.Basic

/-!
# Approximating by a family of events (Section 7.1)

Anything that is uncorrelated with every member of a family of events is uncorrelated with their signed sums.
-/

noncomputable section

namespace TwoSource

variable {Ω : Type} {μ : Law Ω} {𝓕 𝓕' : Set (Ω → Prop)} {f Γ φ : Ω → ℝ} {N N' : ℕ} {δ δ' θ : ℝ}

/-- The indicator function of an event. -/
def indicator (E : Ω → Prop) : Ω → ℝ := {ω | E ω}.indicator 1

theorem ex_indicator (μ : Law Ω) (E : Ω → Prop) : μ.ex (indicator E) = μ.pr E := rfl

/-- `SignedSum 𝓕 N Γ`: the function `Γ` is a sum of at most `N` indicators of members of `𝓕`, with signs. -/
inductive SignedSum (𝓕 : Set (Ω → Prop)) : ℕ → (Ω → ℝ) → Prop
  | zero (N : ℕ) : SignedSum 𝓕 N fun _ => 0
  | member {F : Ω → Prop} : F ∈ 𝓕 → SignedSum 𝓕 1 (indicator F)
  | neg {N : ℕ} {Γ : Ω → ℝ} : SignedSum 𝓕 N Γ → SignedSum 𝓕 N fun ω => -Γ ω
  | add {N N' : ℕ} {Γ Γ' : Ω → ℝ} : SignedSum 𝓕 N Γ → SignedSum 𝓕 N' Γ' → SignedSum 𝓕 (N + N') fun ω => Γ ω + Γ' ω

/-- **Definition 7.2.** The function `f` is `(N, δ)`-approximated by `𝓕`. -/
def Approximated (μ : Law Ω) (𝓕 : Set (Ω → Prop)) (f : Ω → ℝ) (N : ℕ) (δ : ℝ) : Prop :=
  ∃ Γ, SignedSum 𝓕 N Γ ∧ (μ.ex fun ω => |f ω - Γ ω|) ≤ δ

theorem SignedSum.mono (h : SignedSum 𝓕 N Γ) (sub : 𝓕 ⊆ 𝓕') (le : N ≤ N') : SignedSum 𝓕' N' Γ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le le
  suffices SignedSum 𝓕' N Γ by simpa using this.add (.zero a)
  clear le
  induction h with
  | zero N => exact .zero N
  | member h => exact .member (sub h)
  | neg _ ih => exact ih.neg
  | add _ _ ih ih' => exact ih.add ih'

theorem Approximated.mono (h : Approximated μ 𝓕 f N δ) (sub : 𝓕 ⊆ 𝓕') (hN : N ≤ N') (hδ : δ ≤ δ') :
    Approximated μ 𝓕' f N' δ' :=
  let ⟨Γ, sum, close⟩ := h
  ⟨Γ, sum.mono sub hN, close.trans hδ⟩

theorem SignedSum.correlation_le (h : SignedSum 𝓕 N Γ) (nonneg : 0 ≤ θ)
    (small : ∀ F ∈ 𝓕, |μ.ex fun ω => indicator F ω * φ ω| ≤ θ) : |μ.ex fun ω => Γ ω * φ ω| ≤ N * θ := by
  induction h with
  | zero N => simpa [Law.ex_const] using mul_nonneg N.cast_nonneg nonneg
  | member h => simpa using small _ h
  | neg _ ih => simpa only [neg_mul, Law.ex_neg, abs_neg] using ih
  | add _ _ ih ih' =>
    simp only [add_mul, Law.ex_add, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ih ih')

/-- **Lemma 7.3.** -/
theorem Approximated.correlation_le (h : Approximated μ 𝓕 f N δ) (nonneg : 0 ≤ θ) (bounded : ∀ ω, |φ ω| ≤ 1)
    (small : ∀ F ∈ 𝓕, |μ.ex fun ω => indicator F ω * φ ω| ≤ θ) : |μ.ex fun ω => f ω * φ ω| ≤ δ + N * θ := by
  obtain ⟨Γ, sum, close⟩ := h
  have near : |(μ.ex fun ω => f ω * φ ω) - μ.ex fun ω => Γ ω * φ ω| ≤ δ :=
    (μ.abs_ex_sub_le fun ω => by
      rw [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bounded ω)).trans close
  have := sum.correlation_le nonneg small
  rw [abs_le] at *
  constructor <;> linarith [near.1, near.2, this.1, this.2]

end TwoSource
