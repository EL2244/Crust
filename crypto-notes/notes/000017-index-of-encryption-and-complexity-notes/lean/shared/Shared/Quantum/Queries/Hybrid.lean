import Shared.Quantum.Queries.Basic
import Shared.Quantum.Definitions.Puncturing

/-! # The hybrid argument of Bennett, Bernstein, Brassard and Vazirani

Changing the oracle on a set of small query weight hardly changes the state of an algorithm. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {Q W Out X Y : Type} {O O' : Op Q} {S : Q → Prop}

/-! ## Oracles that agree off a set -/

theorem AgreeOff.refl (O : Op Q) (S : Q → Prop) : AgreeOff O O S := fun _ _ _ => rfl

theorem AgreeOff.symm (h : AgreeOff O O' S) : AgreeOff O' O S := fun q hq r => (h q hq r).symm

theorem AgreeOff.trans {O'' : Op Q} (h : AgreeOff O O' S) (h' : AgreeOff O' O'' S) : AgreeOff O O'' S :=
  fun q hq r => (h q hq r).trans (h' q hq r)

theorem AgreeOff.mono {T : Q → Prop} (h : AgreeOff O O' S) (hST : ∀ q, S q → T q) : AgreeOff O O' T :=
  fun q hq => h q (mt (hST q) hq)

theorem agreeOff_standardOracle [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] {H G : X → Y} {B : X → Prop}
    (h : ∀ x, ¬B x → H x = G x) : AgreeOff (standardOracle H) (standardOracle G) fun p => B p.1 := fun q hq r => by
  simp only [standardOracle, basisMap_apply, h q.1 hq]

theorem agreeOff_phaseOracle [DecidableEq X] {x y : X → Bool} {B : X → Prop} (h : ∀ i, ¬B i → x i = y i) :
    AgreeOff (phaseOracle x) (phaseOracle y) fun p => B p.1 := fun q hq r => by
  by_cases e : r = q
  · simp only [phaseOracle, e, diagonal_apply_eq, h q.1 hq]
  · simp only [phaseOracle, diagonal_apply_ne _ e]

theorem agreeOff_inPlaceOracle [DecidableEq X] {π σ : Equiv.Perm X} {B : X → Prop} (h : ∀ x, ¬B x → π x = σ x) :
    AgreeOff (inPlaceOracle π) (inPlaceOracle σ) B := fun q hq r => by
  simp only [inPlaceOracle, basisMap_apply, h q hq]

theorem AgreeOff.parallel (h : AgreeOff O O' S) (p : ℕ) : AgreeOff (parallel p O) (parallel p O') fun q => ∃ j, S (q j) :=
  fun q hq r => by
    simp only [Quantum.parallel, tensorPi_apply]
    exact prod_congr rfl fun j _ => h (q j) (fun hj => hq ⟨j, hj⟩) (r j)

theorem AgreeOff.either {R : Type} {P P' : Op R} {T : R → Prop} (h : AgreeOff O O' S) (h' : AgreeOff P P' T) :
    AgreeOff (either O P) (either O' P') (Sum.elim S T)
  | .inl q, hq, .inl r => h q hq r
  | .inl _, _, .inr _ => rfl
  | .inr _, _, .inl _ => rfl
  | .inr q, hq, .inr r => h' q hq r

variable [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]

/-- The two oracles act alike on the part of a vector that queries outside `S`. -/
theorem AgreeOff.mulVec_proj (h : AgreeOff O O' S) (ψ : Ket (Q × W)) :
    O ⊗ₖ (1 : Op W) *ᵥ (proj fun z : Q × W => ¬S z.1) *ᵥ ψ = O' ⊗ₖ (1 : Op W) *ᵥ (proj fun z : Q × W => ¬S z.1) *ᵥ ψ := by
  classical
  ext p
  rw [kronecker_one_mulVec, kronecker_one_mulVec]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : S q
  · simp [proj_mulVec, hq]
  · simp only [h q hq]

/-- One query: the two oracles differ by at most twice the amplitude on `S`. -/
theorem AgreeOff.norm₂_sub_le (h : AgreeOff O O' S) (hO : IsUnitary O) (hO' : IsUnitary O') (ψ : Ket (Q × W)) :
    ‖O ⊗ₖ (1 : Op W) *ᵥ ψ - O' ⊗ₖ (1 : Op W) *ᵥ ψ‖₂ ≤ 2 * √(outcomeProb ψ fun z => S z.1) := by
  rw [sqrt_outcomeProb]
  conv_lhs => rw [← proj_mulVec_add_not (fun z : Q × W => S z.1) ψ]
  rw [mulVec_add, mulVec_add, h.mulVec_proj, add_sub_add_right_eq_sub]
  refine (Quantum.norm₂_sub_le _ _).trans_eq ?_
  rw [(hO.kronecker isUnitary_one).norm₂_mulVec, (hO'.kronecker isUnitary_one).norm₂_mulVec, two_mul]

/-- The hybrid argument for any unitaries `U` between the queries and any initial vector. -/
theorem AgreeOff.norm₂_evolve_sub_le (h : AgreeOff O O' S) (hO : IsUnitary O) (hO' : IsUnitary O') {U : ℕ → Op (Q × W)}
    (hU : ∀ s, IsUnitary (U s)) (ψ : Ket (Q × W)) (t : ℕ) :
    ‖evolve (fun s => U s * O ⊗ₖ (1 : Op W)) t *ᵥ ψ - evolve (fun s => U s * O' ⊗ₖ (1 : Op W)) t *ᵥ ψ‖₂ ≤
      2 * ∑ s ∈ range t, √(outcomeProb (evolve (fun s => U s * O ⊗ₖ (1 : Op W)) s *ᵥ ψ) fun z => S z.1) := by
  rw [mul_sum]
  refine (hybrid _ (fun s => (hU s).mul (hO'.kronecker isUnitary_one)) ψ t).trans (sum_le_sum fun s _ => ?_)
  rw [← Matrix.mul_sub, ← mulVec_mulVec, (hU s).norm₂_mulVec, sub_mulVec]
  exact h.norm₂_sub_le hO hO' _

/-- The Cauchy–Schwarz inequality for a sum of `t ≤ q` square roots. -/
theorem sum_sqrt_le_sqrt_mul {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) {t q : ℕ} (ht : t ≤ q) :
    ∑ s ∈ range t, √(f s) ≤ √(q * ∑ s ∈ range q, f s) := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono ht) fun _ _ _ => Real.sqrt_nonneg _).trans ?_
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  simpa [Real.sq_sqrt (hf _)] using sq_sum_le_card_mul_sum_sq (s := range q) (f := fun s => √(f s))

namespace QueryAlgorithm
variable (A : QueryAlgorithm Q Out)

/-! ## Query weights -/

theorem queryWeight_mono (O : Op Q) {S T : Q → Prop} (h : ∀ q, S q → T q) : A.queryWeight O S ≤ A.queryWeight O T :=
  sum_le_sum fun _ _ => outcomeProb_mono _ fun z => h z.1

theorem queryWeight_or_le (O : Op Q) (S T : Q → Prop) :
    A.queryWeight O (fun q => S q ∨ T q) ≤ A.queryWeight O S + A.queryWeight O T :=
  (sum_le_sum fun _ _ => outcomeProb_or_le _ _ _).trans sum_add_distrib.le

theorem queryWeight_le (hO : IsUnitary O) (S : Q → Prop) : A.queryWeight O S ≤ A.queries :=
  (sum_le_sum fun t _ => (A.state_isState hO t).outcomeProb_le_one _).trans (by simp)

/-- The weight of a set of positions is the sum of the weights of its points. -/
theorem queryWeight_eq_sum [Fintype X] (O : Op Q) (position : Q → X) (B : X → Prop) [DecidablePred B] :
    A.queryWeight O (fun q => B (position q)) = ∑ x ∈ univ.filter B, A.queryWeight O fun q => position q = x := by
  simp only [queryWeight]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by rw [sum_filter]; exact outcomeProb_comp _ (fun z : Q × A.Work => position z.1) B

/-! ## The distance between two runs -/

variable (hO : IsUnitary O) (hO' : IsUnitary O') (h : AgreeOff O O' S)
include hO hO' h

theorem norm₂_state_sub_le_sum (t : ℕ) :
    ‖A.state O t - A.state O' t‖₂ ≤ 2 * ∑ s ∈ range t, √(outcomeProb (A.state O s) fun z => S z.1) :=
  h.norm₂_evolve_sub_le hO hO' A.step_isUnitary A.start t

theorem norm₂_state_sub_le {t : ℕ} (ht : t ≤ A.queries) :
    ‖A.state O t - A.state O' t‖₂ ≤ 2 * √(A.queries * A.queryWeight O S) :=
  (A.norm₂_state_sub_le_sum hO hO' h t).trans
    (mul_le_mul_of_nonneg_left (sum_sqrt_le_sqrt_mul (fun _ => outcomeProb_nonneg _ _) ht) zero_le_two)

/-- **The lemma of Bennett, Bernstein, Brassard and Vazirani**: ‖ψ − ψ'‖² ≤ 4 q w, where `w` is the query weight, in the first
run, of the set on which the oracles differ. -/
theorem normSq_state_sub_le {t : ℕ} (ht : t ≤ A.queries) :
    normSq (A.state O t - A.state O' t) ≤ 4 * A.queries * A.queryWeight O S := by
  rw [← norm₂_sq]
  refine (pow_le_pow_left₀ (norm₂_nonneg _) (A.norm₂_state_sub_le hO hO' h ht) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (A.queryWeight_nonneg O S))]
  ring

theorem abs_prob_sub_le (E : Out → Prop) : |A.prob O E - A.prob O' E| ≤ 2 * √(A.queries * A.queryWeight O S) :=
  (abs_outcomeProb_sub_le (A.state_isState hO _) (A.state_isState hO' _) _).trans (A.norm₂_state_sub_le hO hO' h le_rfl)

theorem abs_sqrt_prob_sub_le (E : Out → Prop) :
    |√(A.prob O E) - √(A.prob O' E)| ≤ 2 * √(A.queries * A.queryWeight O S) :=
  (abs_sqrt_outcomeProb_sub_le _ _ _).trans (A.norm₂_state_sub_le hO hO' h le_rfl)

/-- The two distributions of the output are statistically close. -/
theorem close_law : Close (2 * √(A.queries * A.queryWeight O S)) (A.law O hO) (A.law O' hO') := fun E => by
  simpa only [pr_law] using A.abs_prob_sub_le hO hO' h E

end QueryAlgorithm

end Shared.Quantum
