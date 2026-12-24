import QuantumEvenMansour.Basic.Computable
import QuantumEvenMansour.Reductions.Segments

/-! # Cutting the cipher in two

This is Lemma 8.2 for an attacker that holds the table of the cipher. Fix that table and the surplus rounds, apply the bound
for two segments, and average with Minkowski's inequality. -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Equiv Finset Matrix
open Fintype (card)
open scoped BigOperators
variable {ρ X Key : Type}

/-- `p K P` is the acceptance probability of some computation with `t` queries to `P`, which then learns `K`. -/
def Accepts (t : ℕ) (p : Key → (ρ → Perm X) → ℝ) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (ψ : (ρ → Perm X) → ι → ℝ) (M : Key → Matrix κ ι ℝ),
    Computable t ψ ∧ (∀ K, IsContraction (M K)) ∧ ∀ K P, p K P = sqLen (M K *ᵥ ψ P)

/-- Minkowski's inequality: a bound on a difference of square roots survives averaging. -/
theorem sqrt_expect_le {α : Type} [Fintype α] [Nonempty α] {a b : α → ℝ} {δ : ℝ} (hb : ∀ x, 0 ≤ b x) (hδ : 0 ≤ δ)
    (h : ∀ x, √(a x) ≤ √(b x) + δ) : √(𝔼 x, a x) ≤ √(𝔼 x, b x) + δ := by
  refine (Real.sqrt_le_sqrt (expect_le_expect fun x _ => (Real.sqrt_le_iff.1 (h x)).2)).trans ?_
  simpa [sqLen, hb, hδ] using sqrt_expect_sqLen_add_le (fun x (_ : Unit) => √(b x)) fun _ _ => δ

variable [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] [Nonempty Key] {m R t : ℕ} {δ : ℝ}

/-- The attacker accepts with probability `p K P E`, and the cipher consists of `R` rounds followed by `last K`. -/
theorem cut {k : Key → ℕ → X} {halves : Key → Bool → ℕ → X} (secure : TwoSegmentsSecure halves (m + 1) t δ) (hδ : 0 ≤ δ)
    (keys : ∀ K, AreHalves m (k K) (halves K)) (long : m + (m + 1) ≤ R) (last : Key → Perm X)
    (p : Key → (Fin R → Perm X) → Perm X → ℝ) (nonneg : ∀ K P E, 0 ≤ p K P E)
    (simulated : ∀ (rest : Fin R → Perm X) E,
      Accepts t fun K (ω : Bool × Fin (m + 1) → Perm X) => p K (fun i => glue rest ω i) E) :
    √(𝔼 K : Key, 𝔼 P : Fin R → Perm X, p K P (last K * segment (k K) P)) ≤
      √(𝔼 K : Key, 𝔼 P : Fin R → Perm X, 𝔼 E : Perm X, p K P E) + δ := by
  have reorder (f : Key → (Fin R → Perm X) → Perm X → ℝ) :
      𝔼 K : Key, 𝔼 P : Fin R → Perm X, 𝔼 E : Perm X, f K P E =
        𝔼 E : Perm X, 𝔼 rest : Fin R → Perm X, 𝔼 K : Key, 𝔼 ω : Bool × Fin (m + 1) → Perm X,
          f K (fun i => glue rest ω i) E := by
    rw [expect_congr rfl fun K _ => expect_comm _ _ (f K), expect_comm]
    refine expect_congr rfl fun E _ => Eq.trans ?_ (expect_comm _ _ _)
    exact expect_congr rfl fun K _ => (expect_glue (f K · E)).symm
  have condition (K : Key) (P : Fin R → Perm X) : p K P (last K * segment (k K) P) =
      𝔼 E : Perm X, if last K * segment (k K) P = E then card (Perm X) * p K P E else 0 := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_div_cancel_left₀]
    exact_mod_cast Fintype.card_ne_zero
  rw [expect_congr rfl fun K _ => expect_congr rfl fun P _ => condition K P, reorder, reorder p]
  have ideal (E : Perm X) (rest : Fin R → Perm X) :
      0 ≤ 𝔼 K : Key, 𝔼 ω : Bool × Fin (m + 1) → Perm X, p K (fun i => glue rest ω i) E :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => nonneg _ _ _
  refine sqrt_expect_le (fun E => expect_nonneg fun _ _ => ideal E _) hδ fun E => sqrt_expect_le (ideal E) hδ fun rest => ?_
  choose β glued using fun K => segment_glue (keys K) long rest
  obtain ⟨ι, κ, _, _, ψ, M, computable, contraction, eq⟩ := simulated rest E
  have target (K : Key) (ω : Bool × Fin (m + 1) → Perm X) :
      last K * segment (k K) (fun i : Fin R => glue rest ω i) = E ↔
        twoSegments (halves K) ω = (last K * β K)⁻¹ * E * (Equiv.addRight (k K 0))⁻¹ := by
    rw [glued, eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq]
    simp only [mul_assoc]
  beta_reduce at eq
  simp only [target, eq]
  exact secure _ ι κ ψ M computable contraction

end QuantumEvenMansour.Reduction
