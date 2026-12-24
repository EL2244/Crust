import QuantumEntropy.Examples
import Shared.Quantum.Entropy.Concavity
import Shared.Probability.Entropy.BinaryCalculus

/-!
# The quantum entropy cone is a convex cone (Pippenger)

Tensor products add entropy vectors. To multiply one by c, take N repetitions of the state with probability c / N, and a fixed
basis vector otherwise. The coin that decides has almost no entropy when N is large.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset Filter Topology
open scoped Kronecker ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}

/-! ## Sums -/

/-- The tensor product of two states, in which each system of the first is joined to the same system of the second. -/
def systemwise {A B : α → Type} (ρ : Op (Config A)) (σ : Op (Config B)) : Op (Config fun a => A a × B a) :=
  (ρ ⊗ₖ σ).submatrix (Equiv.arrowProdEquivProdArrow α A B) (Equiv.arrowProdEquivProdArrow α A B)

theorem marginal_systemwise {A B : α → Type} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] (ρ : Op (Config A)) (σ : Op (Config B))
    (X : Finset α) : marginal (systemwise ρ σ) X = systemwise (marginal ρ X) (marginal σ X) := by
  ext u v
  simp only [systemwise, submatrix_apply, kroneckerMap_apply, marginal, traceRight, of_apply, reindex_apply]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun k => ?_
  refine congrArg₂ (· * ·) (congrArg₂ ρ ?_ ?_) (congrArg₂ σ ?_ ?_)
  all_goals
    ext a
    by_cases h : a ∈ X <;> simp [h]

theorem State.exists_add (ρ σ : State α) : ∃ τ : State α, τ.entropy = ρ.entropy + σ.entropy := by
  obtain ⟨τ, hτ⟩ := exists_state_of_density (ρ := systemwise ρ.matrix σ.matrix) ((ρ.isDensity.kronecker σ.isDensity).submatrix _)
  refine ⟨τ, funext fun X => ?_⟩
  have left := ρ.isDensity.marginal X
  have right := σ.isDensity.marginal X
  rw [hτ, marginal_systemwise]
  exact (vonNeumannEntropy_submatrix (left.kronecker right).isHermitian _).trans (vonNeumannEntropy_kronecker left right)

theorem State.exists_nsmul (ρ : State α) {N : ℕ} (pos : 1 ≤ N) : ∃ τ : State α, τ.entropy = N • ρ.entropy := by
  induction N, pos using Nat.le_induction with
  | base => exact ⟨ρ, (one_smul _ _).symm⟩
  | succ N _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    rw [succ_nsmul, ← hσ]
    exact σ.exists_add ρ

theorem add_mem_quantumCone {S T : Finset (Fin n) → ℝ} (hS : S ∈ quantumCone n) (hT : T ∈ quantumCone n) :
    S + T ∈ quantumCone n :=
  map_mem_closure₂ continuous_add hS hT (by rintro _ ⟨ρ, rfl⟩ _ ⟨σ, rfl⟩; exact ρ.exists_add σ)

/-! ## Multiples -/

/-- Using a state only with probability `p` multiplies its entropies by `p`, up to the entropy of the coin. -/
theorem State.exists_dilution (ρ : State α) {p : ℝ} (nonneg : 0 ≤ p) (le_one : p ≤ 1) :
    ∃ τ : State α, ∀ X, |p * ρ.entropy X - τ.entropy X| ≤ binaryEntropy p := by
  obtain ⟨z⟩ := ρ.isDensity.nonempty
  let weight := ![p, 1 - p]
  let σ := ![ρ.matrix, classicalState (.pure z)]
  have weights : ∀ i, 0 ≤ weight i := Fin.forall_fin_two.2 ⟨nonneg, sub_nonneg.2 le_one⟩
  have total : ∑ i, weight i = 1 := by simp [weight]
  have density : ∀ i, IsDensity (σ i) := Fin.forall_fin_two.2 ⟨ρ.isDensity, isDensity_classicalState _⟩
  refine ⟨⟨ρ.dim, ∑ i, weight i • σ i, isDensity_sum (fun i _ => weights i) total fun i _ => density i⟩, fun X => ?_⟩
  have linear : marginal (∑ i, weight i • σ i) X = ∑ i, weight i • marginal (σ i) X := by
    ext u v
    simp [marginal, traceRight, sum_add_distrib, Finset.mul_sum]
  have average : ∑ i, weight i * vonNeumannEntropy (marginal (σ i) X) = p * vonNeumannEntropy (marginal ρ.matrix X) := by
    simp [weight, σ, entropy_marginal_classicalState]
  have coin : -∑ i, weight i * Real.logb 2 (weight i) = binaryEntropy p := by
    simp only [weight, Fin.sum_univ_two, cons_val_zero, cons_val_one, binaryEntropy]
    ring
  have lower := vonNeumannEntropy_concave weights total fun i => (density i).marginal X
  have upper := vonNeumannEntropy_mixture_le weights fun i => (density i).marginal X
  simp only [State.entropy, linear, abs_le]
  constructor <;> linarith

theorem State.smul_entropy_mem (ρ : State (Fin n)) {c : ℝ} (hc : 0 ≤ c) : c • ρ.entropy ∈ quantumCone n := by
  refine Metric.mem_closure_range_iff.2 fun ε hε => ?_
  have rare := tendsto_const_div_atTop_nhds_zero_nat c
  have coin := (continuous_binaryEntropy.tendsto' 0 0 binaryEntropy_zero).comp rare
  obtain ⟨N, pos, le_one, small⟩ :=
    ((eventually_ge_atTop 1).and ((rare.eventually_le_const one_pos).and (coin.eventually_lt_const hε))).exists
  obtain ⟨σ, hσ⟩ := ρ.exists_nsmul pos
  obtain ⟨τ, close⟩ := σ.exists_dilution (by positivity) le_one
  have scale (X) : c / N * σ.entropy X = c * ρ.entropy X := by
    rw [hσ, Pi.smul_apply, nsmul_eq_mul]
    field_simp
  exact ⟨τ, (dist_pi_lt_iff hε).2 fun X => (scale X ▸ close X).trans_lt small⟩

theorem smul_mem_quantumCone {S : Finset (Fin n) → ℝ} {c : ℝ} (hc : 0 ≤ c) (hS : S ∈ quantumCone n) : c • S ∈ quantumCone n :=
  Set.MapsTo.closure_left (f := (c • ·)) (Set.forall_mem_range.2 fun ρ => ρ.smul_entropy_mem hc) (continuous_const_smul c)
    isClosed_closure hS

theorem quantum_cone_is_convex_cone : QuantumConeIsConvexCone := fun n =>
  ⟨⟨quantumCone n, fun _ pos _ => smul_mem_quantumCone pos.le, fun _ hS _ => add_mem_quantumCone hS⟩, rfl⟩

end QuantumEntropy
