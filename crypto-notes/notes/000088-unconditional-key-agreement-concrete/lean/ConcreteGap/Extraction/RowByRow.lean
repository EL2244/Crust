import Shared.Probability.Basic
import Shared.Probability.Concentration.Adaptive

/-!
# Reading a random string row by row

Put the rows in some order, and consider the law of each row given the earlier ones. Only three properties of these
conditional laws are used later.
-/

noncomputable section
namespace ConcreteGap
open Finset Function

variable {Row X : Type} [Fintype Row] [DecidableEq Row] [Fintype X] [Nonempty X]

/-- `P ρ t` behaves like the law of the row `ρ` under `μ`, given that the earlier rows are those of `t`. -/
structure PredictsRows (μ : Law (Row → X)) (P : Row → (Row → X) → Law X) : Prop where
  /-- The chain rule. -/
  mass_eq : ∀ t, μ.mass t = ∏ ρ, (P ρ t).mass (t ρ)
  /-- One can sum over the rows from the last to the first. -/
  sum_le : ∀ (w : Row → Law X → X → ℝ) (M : ℝ), (∀ ρ ν x, 0 ≤ w ρ ν x) → (∀ ρ ν, ∑ x, w ρ ν x ≤ M) →
    ∑ t : Row → X, ∏ ρ, w ρ (P ρ t) (t ρ) ≤ M ^ Fintype.card Row
  /-- Only rows that occur are predicted. -/
  occurs : ∀ t ∈ μ.support, ∀ ρ, ∀ x ∈ (P ρ t).support, ∃ t' ∈ μ.support, t' ρ = x

section Ordered
variable {Row : Type} [Fintype Row] [LinearOrder Row] (μ : Law (Row → X))

/-- The law of the row `ρ`, given that the earlier rows are those of `t`. -/
def nextRow (ρ : Row) (t : Row → X) : Law X := (μ.cond fun t' => ∀ ρ' < ρ, t' ρ' = t ρ').map (· ρ)

omit [Fintype Row] [Fintype X] [Nonempty X] in
theorem nextRow_update {ρ ρ' : Row} (le : ρ ≤ ρ') (t : Row → X) (x : X) : nextRow μ ρ (update t ρ' x) = nextRow μ ρ t := by
  unfold nextRow
  congr 2
  funext t'
  exact propext (forall₂_congr fun σ lt => by rw [update_of_ne (lt.trans_le le).ne])

omit [Fintype Row] [Fintype X] [Nonempty X] in
theorem pr_agree_eq_prod (t : Row → X) (S : Finset Row) (initial : ∀ ρ ∈ S, ∀ ρ' < ρ, ρ' ∈ S) :
    μ.pr (fun t' => ∀ ρ ∈ S, t' ρ = t ρ) = ∏ ρ ∈ S, (nextRow μ ρ t).mass (t ρ) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert ρ S below ih =>
    have earlier (ρ' : Row) : ρ' < ρ ↔ ρ' ∈ S :=
      ⟨fun lt => mem_of_mem_insert_of_ne (initial ρ (mem_insert_self _ _) ρ' lt) lt.ne, below ρ'⟩
    rw [prod_insert fun mem => (below ρ mem).false, ← ih fun σ mem σ' lt => (earlier σ').1 (lt.trans (below σ mem)), nextRow,
      Law.mass_map]
    simp only [earlier]
    rw [mul_comm, Law.pr_mul_pr_cond]
    exact μ.pr_congr fun t' => by simp [and_comm]

theorem sum_prod_nextRow_le (w : Row → Law X → X → ℝ) {M : ℝ} (nonneg : ∀ ρ ν x, 0 ≤ w ρ ν x)
    (bound : ∀ ρ ν, ∑ x, w ρ ν x ≤ M) : ∑ t : Row → X, ∏ ρ, w ρ (nextRow μ ρ t) (t ρ) ≤ M ^ Fintype.card Row := by
  have X0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have mean := Law.ex_prod_le_of_adaptive (μ := fun _ : Row => unif X) (S := univ) (c := fun _ => M / Fintype.card X)
    (D := fun ρ t => w ρ (nextRow μ ρ t) (t ρ))
    (fun ρ _ ρ' lt t x => by rw [nextRow_update μ lt.le, update_of_ne lt.ne]) (fun _ _ _ => nonneg _ _ _) fun ρ _ t => by
      simp only [nextRow_update μ le_rfl, update_self]
      rw [ex_unif]
      exact div_le_div_of_nonneg_right (bound _ _) X0.le
  rwa [← unif_pi, ex_unif, prod_const, card_univ, div_pow, Fintype.card_fun, Nat.cast_pow,
    div_le_div_iff_of_pos_right (by positivity)] at mean

end Ordered

theorem exists_predictsRows (μ : Law (Row → X)) : ∃ P, PredictsRows μ P := by
  obtain ⟨order⟩ : Nonempty (LinearOrder Row) := ⟨.lift' _ (Fintype.equivFin Row).injective⟩
  refine ⟨nextRow μ, fun t => ?_, fun w M nonneg bound => ?_, fun t mem ρ x predicted => ?_⟩
  · rw [← pr_agree_eq_prod μ t univ (by simp)]
    exact μ.pr_congr fun t' => by simp [funext_iff]
  · convert sum_prod_nextRow_le μ w nonneg bound
  · classical
    obtain ⟨t', mem', rfl⟩ := Law.mem_support_map.1 predicted
    refine ⟨t', Law.mem_support.2 fun zero => Law.mem_support.1 mem' ?_, rfl⟩
    rw [Law.mass_cond (Law.pr_pos_iff.2 ⟨t, mem, fun _ _ => rfl⟩), zero, zero_div, ite_self]

end ConcreteGap
