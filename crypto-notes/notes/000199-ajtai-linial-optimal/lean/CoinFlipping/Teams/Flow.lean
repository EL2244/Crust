import CoinFlipping.Teams.Hypercontractivity
import Shared.Algebra.Graphs.Flows

/-!
# Lemma 8.7, Step 2: a flow

Draw a set `S` with probability `f̂(S)²` and a uniform point `y`. The players on the list `C S` move some of this mass
into a target set `W`, without overloading any of its points. Hypercontractivity (Lemma 8.4) says that every cut of this
network is large, and so there is a large flow. We run the network on the whole cube, where the paper keeps only the
coordinates on which `W` depends.
-/

noncomputable section

namespace CoinFlipping.Step

open Cube Finset

variable {n : ℕ}

local notation "Ω" => Fin n → Bool
local notation "𝔼" => Law.ex (unif (Fin n → Bool))

/-- A flow from sources `(S, y)` with `S ∈ F`, of capacity `π(S) μ(y)`, to sinks `z` of capacity `room(z) μ(z)`. It
changes only the coordinates in `C S`. -/
structure Steering (C : Finset (Fin n) → Finset (Fin n)) (F : Finset (Finset (Fin n))) (π : Finset (Fin n) → ℝ)
    (room : Ω → ℝ) where
  flow : Ω → Finset (Fin n) × Ω → ℝ
  nonneg : ∀ z p, 0 ≤ flow z p
  edge : ∀ z p, flow z p ≠ 0 → p.1 ∈ F ∧ z ∈ fiber (C p.1) p.2
  source_le : ∀ p, ∑ z, flow z p ≤ if p.1 ∈ F then π p.1 * (unif Ω).mass p.2 else 0
  sink_le : ∀ z, ∑ p, flow z p ≤ (unif Ω).mass z * room z

variable {C : Finset (Fin n) → Finset (Fin n)} {F : Finset (Finset (Fin n))}

namespace Steering

variable {π : Finset (Fin n) → ℝ} {room : (Fin n → Bool) → ℝ} (ρ : Steering C F π room)

/-- The total flow. -/
def value : ℝ := ∑ z, ∑ p, ρ.flow z p

theorem sum_source_le {ψ : Finset (Fin n) → Ω → ℝ} (h : ∀ S y, 0 ≤ ψ S y) :
    ∑ z, ∑ p, ρ.flow z p * ψ p.1 p.2 ≤ ∑ S ∈ F, π S * 𝔼 (ψ S) := by
  rw [sum_comm]
  simp only [← sum_mul]
  refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (ρ.source_le p) (h _ _)).trans_eq ?_
  rw [Fintype.sum_prod_type, ← sum_subset (subset_univ F) fun S _ hS => by simp [hS]]
  exact sum_congr rfl fun S hS => by simp only [ite_eq_left hS, Law.ex_eq_sum_mass, mul_sum, mul_assoc]

theorem sum_sink_le {ψ : Ω → ℝ} (h : ∀ z, 0 ≤ ψ z) : ∑ z, ∑ p, ρ.flow z p * ψ z ≤ 𝔼 fun z => room z * ψ z := by
  simp only [← sum_mul, Law.ex_eq_sum_mass, ← mul_assoc]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ρ.sink_le z) (h z)

theorem flow_eq_zero {z : Ω} (h : room z = 0) (p : Finset (Fin n) × Ω) : ρ.flow z p = 0 :=
  ((single_le_sum (fun p _ => ρ.nonneg z p) (mem_univ p)).trans ((ρ.sink_le z).trans_eq (by rw [h, mul_zero]))).antisymm
    (ρ.nonneg z p)

end Steering

/-- The sinks in a set `W` have little more capacity than the sources adjacent to them. Here `t` is the paper's `3ᵏ`, and
`l` is its `λ`. -/
theorem cut_bound (hC : Predictable C) {t l : ℝ} (hl : 0 ≤ l) (few : ∀ S ∈ F, 3 ^ #(S \ C S) ≤ t) (f : Ω → ℝ)
    (W : Set Ω) : l * 𝔼 (W.indicator fun x => part F f x ^ 2) ≤
      ∑ S ∈ F, coeff f S ^ 2 * (unif Ω).pr (· ∈ reach (C S) W) + (l * t) ^ 2 / 4 * ∑ S ∈ F, coeff f S ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (hC.hypercontractivity _ W) hl).trans ?_
  rw [← sum_subset (subset_univ F) fun S _ hS => by simp [coeff_part, hS], mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨q, q0, hq⟩ : ∃ q, 0 ≤ q ∧ (unif Ω).pr (· ∈ reach (C S) W) = q ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (Law.pr_nonneg _ _)).symm⟩
  rw [coeff_part, ite_eq_left hS, hq, Real.sqrt_sq q0]
  linarith [mul_le_mul_of_nonneg_left (few S hS) (by positivity : 0 ≤ l * coeff f S ^ 2 * q),
    sq_nonneg (coeff f S * (q - l * t / 2))]

/-- **Step 2.** There is a flow that nearly fills the sinks. -/
theorem exists_steering (hC : Predictable C) {t l : ℝ} (hl : 0 ≤ l) (few : ∀ S ∈ F, 3 ^ #(S \ C S) ≤ t) (f : Ω → ℝ)
    (W : Set Ω) : ∃ ρ : Steering C F (coeff f · ^ 2) fun z => l * W.indicator (fun x => part F f x ^ 2) z,
      l * 𝔼 (W.indicator fun x => part F f x ^ 2) - (l * t) ^ 2 / 4 * ∑ S ∈ F, coeff f S ^ 2 ≤ ρ.value := by
  classical
  have cuts (Z : Finset Ω) : ∑ z ∈ Z, (unif Ω).mass z * (l * W.indicator (fun x => part F f x ^ 2) z) ≤
      (∑ p ∈ Z.biUnion fun z => {p : Finset (Fin n) × Ω | p.1 ∈ F ∧ z ∈ fiber (C p.1) p.2},
        if p.1 ∈ F then coeff f p.1 ^ 2 * (unif Ω).mass p.2 else 0) + (l * t) ^ 2 / 4 * ∑ S ∈ F, coeff f S ^ 2 := by
    refine le_trans ?_ ((cut_bound hC hl few f Z).trans_eq (congrArg (· + _) ?_))
    · rw [← Law.ex_const_mul, Law.ex_eq_sum_mass, ← sum_subset (subset_univ Z) fun z _ hz => by simp [hz]]
      refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hl) (Law.mass_nonneg _ _)
      by_cases h : z ∈ W <;> simp [h, hz, sq_nonneg]
    · have adjacent : (Z.biUnion fun z => {p : Finset (Fin n) × Ω | p.1 ∈ F ∧ z ∈ fiber (C p.1) p.2}) =
          {p ∈ F ×ˢ (univ : Finset Ω) | p.2 ∈ reach (C p.1) (Z : Set Ω)} := by
        ext p
        simp only [mem_biUnion, mem_filter, mem_product, mem_univ, mem_reach, mem_coe]
        grind
      rw [adjacent, sum_filter, sum_product]
      exact sum_congr rfl fun S hS => by simp only [Law.pr_eq_sum, sum_filter, ite_eq_left hS, mul_sum, mul_ite, mul_zero]
  obtain ⟨flow, nonneg, edge, sink, source, value⟩ := Flow.exists_transport_of_defect _
    (fun z => mul_nonneg (Law.mass_nonneg _ z) (mul_nonneg hl (Set.indicator_nonneg (fun _ _ => sq_nonneg _) z)))
    (fun p => by split_ifs; exacts [mul_nonneg (sq_nonneg _) (Law.mass_nonneg _ _), le_rfl]) cuts
  refine ⟨⟨flow, nonneg, fun z p h => (mem_filter.1 (not_not.1 (mt (edge z p) h))).2, source, sink⟩, ?_⟩
  rwa [← Law.ex_eq_sum_mass, Law.ex_const_mul] at value

end CoinFlipping.Step
