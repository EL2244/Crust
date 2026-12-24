import NoQuantumKEM.Background.Algorithms
import Shared.Quantum.Queries.Hybrid

/-!
# Query weights

Inequality (6.1) of the paper, the hybrid argument of Bennett, Bernstein, Brassard and Vazirani, in the forms in which
we use it. The number `w G x` is the query weight of the point `x` in the run with the oracle `G`.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum

variable {X Y : Register} {Out : Type} {n : ℕ}

/-- The weight of the points where two oracles differ. -/
def changedWeight (w : X → ℝ) (G G' : X → Y) : ℝ := ∑ x, if G x = G' x then 0 else w x

/-- The bound that the hybrid argument puts on the distance between the runs with `G` and with `G'`. -/
def hybridBound (n : ℕ) (w : (X → Y) → X → ℝ) (G G' : X → Y) : ℝ := 2 * √(n * changedWeight (w G) G G')

theorem changedWeight_nonneg {w : X → ℝ} (h : ∀ x, 0 ≤ w x) (G G' : X → Y) : 0 ≤ changedWeight w G G' :=
  sum_nonneg fun x _ => by split_ifs; exacts [le_rfl, h x]

/-- Oracles that differ only inside `B` change at most the weight of `B`. -/
theorem changedWeight_le_sum {w : X → ℝ} (h : ∀ x, 0 ≤ w x) {G G' : X → Y} {B : Finset X} (same : ∀ x ∉ B, G x = G' x) :
    changedWeight w G G' ≤ ∑ x ∈ B, w x := by
  rw [changedWeight, ← sum_subset (subset_univ B) fun x _ hx => ite_eq_left (same x hx)]
  exact sum_le_sum fun x _ => by split_ifs; exacts [h x, le_rfl]

/-- What we need to know about the query weights of an algorithm with at most `n` queries. -/
structure AreQueryWeights (n : ℕ) (w : (X → Y) → X → ℝ) : Prop where
  nonneg : ∀ G x, 0 ≤ w G x
  sum_le : ∀ G, ∑ x, w G x ≤ n
  /-- The weight of a set is a sum of `n` probabilities, to each of which the hybrid argument applies. -/
  abs_sum_sub_le : ∀ (B : Finset X) G G', |∑ x ∈ B, w G x - ∑ x ∈ B, w G' x| ≤ n * hybridBound n w G G'

variable [AddCommGroup Y]

/-- The paper's `w_x(G)`: the query weight of the point `x` in the run of `A` with the oracle `G`. -/
def pointWeight (A : QueryAlgorithm (X × Y) Out) (G : X → Y) (x : X) : ℝ := A.queryWeight (standardOracle G) (·.1 = x)

/-- **Inequality (6.1)**, at every moment `t` of the two runs. -/
theorem norm_state_sub_le (A : QueryAlgorithm (X × Y) Out) (queries : A.queries ≤ n) (G G' : X → Y) {t : ℕ}
    (ht : t ≤ A.queries) :
    ‖A.state (standardOracle G) t - A.state (standardOracle G') t‖₂ ≤ hybridBound n (pointWeight A) G G' := by
  have unitary := isUnitary_standardOracle (X := X) (Y := Y)
  have changed : changedWeight (pointWeight A G) G G' =
      A.queryWeight (standardOracle G) fun p => G p.1 ≠ G' p.1 := by
    rw [A.queryWeight_eq_sum _ Prod.fst fun x => G x ≠ G' x, sum_filter]
    exact sum_congr rfl fun x _ => (ite_not ..).symm
  refine (A.norm₂_state_sub_le (unitary G) (unitary G')
    (agreeOff_standardOracle (B := fun x => G x ≠ G' x) fun _ => not_not.1) ht).trans ?_
  rw [hybridBound, changed]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 queries) (A.queryWeight_nonneg _ _))) zero_le_two

theorem areQueryWeights_pointWeight (A : QueryAlgorithm (X × Y) Out) (queries : A.queries ≤ n) :
    AreQueryWeights n (pointWeight A) := by
  have unitary := isUnitary_standardOracle (X := X) (Y := Y)
  have few : (A.queries : ℝ) ≤ n := Nat.cast_le.2 queries
  refine ⟨fun G x => A.queryWeight_nonneg _ _, fun G => (A.sum_queryWeight (unitary G) _).trans_le few,
    fun B G G' => ?_⟩
  have block (G : X → Y) : ∑ x ∈ B, pointWeight A G x = A.queryWeight (standardOracle G) (·.1 ∈ B) := by
    rw [A.queryWeight_eq_sum _ Prod.fst (· ∈ B)]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [block, block, QueryAlgorithm.queryWeight, QueryAlgorithm.queryWeight, ← sum_sub_distrib]
  calc _ ≤ ∑ _ ∈ range A.queries, hybridBound n (pointWeight A) G G' :=
        (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun t ht =>
          (abs_outcomeProb_sub_le (A.state_isState (unitary G) t) (A.state_isState (unitary G') t) _).trans
            (norm_state_sub_le A queries G G' (mem_range.1 ht).le)
    _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right few (mul_nonneg zero_le_two (Real.sqrt_nonneg _))

/-- The hybrid argument for the final state. -/
theorem exists_weights (A : QueryAlgorithm (X × Y) Out) (queries : A.queries ≤ n) :
    ∃ w, AreQueryWeights n w ∧ ∀ G G' : X → Y,
      ‖A.state (standardOracle G) A.queries - A.state (standardOracle G') A.queries‖₂ ≤ hybridBound n w G G' :=
  ⟨_, areQueryWeights_pointWeight A queries, fun G G' => norm_state_sub_le A queries G G' le_rfl⟩

/-- The hybrid argument for an acceptance probability. -/
theorem IsAcceptance.exists_weights {f : (X → Y) → ℝ} (h : IsAcceptance f n) :
    ∃ w, AreQueryWeights n w ∧ ∀ G G', |f G - f G'| ≤ hybridBound n w G G' := by
  obtain ⟨A, queries, accepts⟩ := h
  obtain ⟨w, weights, close⟩ := NoQuantumKEM.exists_weights A queries
  refine ⟨w, weights, fun G G' => ?_⟩
  rw [← accepts, ← accepts]
  exact (abs_outcomeProb_sub_le (A.state_isState (isUnitary_standardOracle G) _)
    (A.state_isState (isUnitary_standardOracle G') _) _).trans (close G G')

/-- The hybrid argument for a prepared state. -/
theorem StateCosts.exists_weights [Fintype Out] [DecidableEq Out] {ρ : (X → Y) → Op Out} (h : StateCosts ρ n) :
    ∃ w, AreQueryWeights n w ∧ ∀ G G', traceDist (ρ G) (ρ G') ≤ hybridBound n w G G' := by
  obtain ⟨Φ, ⟨A, queries, run⟩, prepared⟩ := h
  let B : QueryAlgorithm (X × Y) Unit :=
    { A with start := A.prepare *ᵥ ket (), start_isState := A.prepare_isIsometry.isState_mulVec (isState_ket ())
             output := fun _ => () }
  let ψ (G : X → Y) : Ket ((X × Y) × A.Work) := B.state (standardOracle G) A.queries
  have state (G : X → Y) : IsState (ψ G) := B.state_isState (isUnitary_standardOracle G) _
  have final (G : X → Y) : ρ G = traceRight (A.finish * ketbra (ψ G) (ψ G) * A.finishᴴ) := by
    rw [← prepared, ← run, QueryChannel.run, show (1 : Op Unit) = ketbra (ket ()) (ket ()) by ext; simp [ketbra_apply],
      conj_ketbra, conj_ketbra, QueryChannel.isometry, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  obtain ⟨w, weights, close⟩ := NoQuantumKEM.exists_weights B queries
  refine ⟨w, weights, fun G G' => ?_⟩
  rw [final, final]
  exact (A.finish_isIsometry.isChannel_traceRight.traceDist_le _ _).trans
    ((traceDist_ketbra_le (state G) (state G')).trans (close G G'))

end NoQuantumKEM
