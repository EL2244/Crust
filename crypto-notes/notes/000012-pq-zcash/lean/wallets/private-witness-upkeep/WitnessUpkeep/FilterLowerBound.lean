import WitnessUpkeep.SequentialFilter
/-! Theorem 8(c). o : O is public side information (oracle, coins) with law μ; given o, note i is drawn from ν o i, independently;
the download σ : S is jointly distributed with the notes in any way; the test may read the index and may be randomized. -/
open Finset Real
open scoped Classical
set_option linter.unusedSectionVars false
namespace WitnessUpkeep.RetainedStateBound

theorem sum_unif {U : Type} [Fintype U] [Nonempty U] (n : ℕ) : ∑ _y : Fin n → U, ∏ _j : Fin n, ((Fintype.card U : ℝ))⁻¹ = 1 := by
  have : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [this]

/-- acc o σ i u is the probability that note u is accepted at index i. `fresh`: a fresh note is accepted with average probability ≤ ε.
`real`: the true notes are accepted with average probability ≥ 1 - g. -/
structure Indexed (O S U : Type) [Fintype O] [Fintype S] [Fintype U] (n : ℕ) (ε g : ℝ) where
  μ : O → ℝ
  ν : O → Fin n → U → ℝ
  P : O → S → (Fin n → U) → ℝ
  acc : O → S → Fin n → U → ℝ
  μ0 : ∀ o, 0 ≤ μ o
  μ1 : ∑ o, μ o = 1
  ν0 : ∀ o i u, 0 ≤ ν o i u
  ν1 : ∀ o i, ∑ u, ν o i u = 1
  acc01 : ∀ o σ i u, 0 ≤ acc o σ i u ∧ acc o σ i u ≤ 1
  P0 : ∀ o σ s, 0 ≤ P o σ s
  marg : ∀ o s, ∑ σ, P o σ s = μ o * ∏ i, ν o i (s i)
  fresh : ∑ o, ∑ σ, ∑ s, P o σ s * ∑ i, ∑ u, ν o i u * acc o σ i u ≤ n * ε
  real : n * (1 - g) ≤ ∑ o, ∑ σ, ∑ s, P o σ s * ∑ i, acc o σ i (s i)

variable {O S U : Type} [Fintype O] [Fintype S] [Fintype U] [Nonempty U] {n : ℕ} {ε g : ℝ}
def Indexed.toSeq (M : Indexed O S U n ε g) : Seq O S U n ε g :=
  ⟨M.μ, fun o i _ => M.ν o i, M.P, fun o σ i _ => M.acc o σ i, M.μ0, M.μ1, fun o i _ => M.ν0 o i, fun o i _ => M.ν1 o i,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun o σ i _ => M.acc01 o σ i, M.P0, M.marg, M.fresh, M.real⟩
/-- log |S| ≥ n d(1-g ‖ ε). -/
theorem Indexed.kl (M : Indexed O S U n ε g) (h0 : 0 < ε) (hg : 0 < g) (h : ε + g ≤ 1) :
    n * (g * log (g / (1 - ε)) + (1 - g) * log ((1 - g) / ε)) ≤ log (Fintype.card S) := M.toSeq.kl h0 hg h
/-- g = 0: log |S| ≥ n log (1/ε). -/
theorem Indexed.exact (M : Indexed O S U n ε 0) (h0 : 0 < ε) : n * log (1 / ε) ≤ log (Fintype.card S) := M.toSeq.exact h0
/-- The figure of the page: 108 bits per note at error 2^-108. -/
theorem Indexed.bits108 (M : Indexed O S U n (1 / 2 ^ 108) 0) : 2 ^ (108 * n) ≤ Fintype.card S := by
  have h := M.exact (by positivity)
  have hS : (0:ℝ) < Fintype.card S := by
    have := M.toSeq.total
    rcases isEmpty_or_nonempty S with h | h
    · simp at this
    · exact_mod_cast Fintype.card_pos
  rw [one_div_one_div, ← log_pow, log_le_log_iff (by positivity) hS, ← pow_mul] at h
  exact_mod_cast h

/-- The bound is attained: download every note and compare at the index. -/
noncomputable def whole (U : Type) [Fintype U] [Nonempty U] (n : ℕ) : Indexed Unit (Fin n → U) U n (Fintype.card U : ℝ)⁻¹ 0 where
  μ _ := 1
  ν _ _ _ := (Fintype.card U : ℝ)⁻¹
  P _ σ s := if σ = s then ∏ _j : Fin n, (Fintype.card U : ℝ)⁻¹ else 0
  acc _ σ i u := if σ i = u then 1 else 0
  μ0 := by simp
  μ1 := by simp
  ν0 _ _ _ := by positivity
  ν1 _ _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  acc01 _ _ _ _ := by split <;> simp
  P0 _ _ _ := by split <;> positivity
  marg := by simp
  fresh := by
    simp only [Fintype.sum_unique, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_ite, mul_one, mul_zero]
    rw [← sum_mul, sum_unif]; simp
  real := by
    simp only [Fintype.sum_unique, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [← sum_mul, sum_unif]; simp

/-- Independence is needed: if all notes are one and the same bit, a download of one bit meets every other field at ε = 1/2, g = 0, for any n. -/
theorem independence_needed (n : ℕ) :
    let P : Bool → (Fin n → Bool) → ℝ := fun σ s => if s = fun _ => σ then 1/2 else 0
    let acc : Bool → Bool → ℝ := fun σ u => if σ = u then 1 else 0
    ∑ σ, ∑ s, P σ s = 1 ∧ ∑ σ, ∑ s, P σ s * ∑ _i : Fin n, ∑ u, (1/2 : ℝ) * acc σ u ≤ n * (1/2) ∧
      n * (1 - 0 : ℝ) ≤ ∑ σ, ∑ s, P σ s * ∑ i, acc σ (s i) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true] <;> simp <;> linarith

end WitnessUpkeep.RetainedStateBound
#print axioms WitnessUpkeep.RetainedStateBound.Indexed.kl
#print axioms WitnessUpkeep.RetainedStateBound.Indexed.exact
#print axioms WitnessUpkeep.RetainedStateBound.Indexed.bits108
#print axioms WitnessUpkeep.RetainedStateBound.whole
#print axioms WitnessUpkeep.RetainedStateBound.independence_needed
