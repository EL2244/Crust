import AaronsonAmbainis.Basics.Degree
import AaronsonAmbainis.Basics.Trees
import Shared.Algebra.MvPolynomial.Functions
import Shared.Complexity.Definitions.DecisionTree
import Shared.Cryptography.Definitions.Queries
import Shared.Probability.Uniform

/-!
# Uniform strings as a product space

On strings over one alphabet, the notions for product spaces turn into the standard ones of the shared library.
-/

noncomputable section
namespace AaronsonAmbainis
open Function Cryptography Complexity

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]

open ProductSpace (uniform)

theorem law_uniform : (uniform ι α).law = unif (ι → α) := (unif_pi _).symm

/-- A polynomial of degree `d` on the Boolean cube has degree at most `d` in the sense of product spaces. -/
theorem DegreeAtMost.of_polynomial {f : (ι → Bool) → ℝ} {d : ℕ} (h : HasCubeDegreeLE f d) :
    DegreeAtMost (Ω := uniform ι Bool) d f := by
  induction h using HasDegreeLEIn.induction with
  | const c d => exact .const c
  | add f g d _ _ hf hg => exact hf.add hg
  | mul_coord f d i _ hf => exact hf.mul (.entry (table := fun x : ι → Bool => x) i fun b => if b then (1 : ℝ) else 0)

omit [Fintype ι] [Fintype α] [DecidableEq α] in
/-- The queries of a round can be asked one after another. -/
theorem exists_sequential (S : Finset ι) (D : ℕ) (next : (ι → α) → QueryAlg ι α β)
    (depends : DependsOn next S) (cost : ∀ x, (next x).AtMost D) :
    ∃ g : QueryAlg ι α β, g.AtMost (D + S.card) ∧ ∀ x, g.run x = (next x).run x := by
  induction S using Finset.induction_on generalizing next with
  | empty => exact ⟨next Classical.ofNonempty, cost _, fun x => by rw [depends (y := x) (by simp)]⟩
  | insert i S hi ih =>
    choose g cost_g run_g using fun v => ih _ (Finset.erase_insert hi ▸ depends.update i v) fun _ => cost _
    exact ⟨.ask i g, by rw [Finset.card_insert_of_notMem hi]; exact cost_g, fun x => by simp [QueryAlg.run, run_g]⟩

/-- A tree of depth `D` is an ordinary algorithm with `D` queries. -/
theorem QueryTree.exists_queryAlg (t : QueryTree (uniform ι α) β) {D : ℝ} (depth : t.DepthAtMost D) :
    ∃ g : QueryAlg ι α β, g.AtMost ⌊D⌋₊ ∧ ∀ x, g.run x = t.eval x := by
  suffices ∀ N, ∃ g : QueryAlg ι α β, g.AtMost N ∧ ∀ x, t.queries x ≤ N → g.run x = t.eval x from
    (this _).imp fun g h => ⟨h.1, fun x => h.2 x (Nat.le_floor (depth x))⟩
  clear depth
  induction t with
  | output b => exact fun N => ⟨.ret b, by simp [QueryAlg.AtMost], fun _ _ => rfl⟩
  | read S next ih =>
    intro N
    by_cases hS : S.card ≤ N
    · choose g cost_g run_g using fun answers => ih answers (N - S.card)
      obtain ⟨g', cost, run⟩ := exists_sequential S (N - S.card) (fun x => g (S.restrict x))
        (fun _ _ agree => congrArg g (S.dependsOn_restrict agree)) fun _ => cost_g _
      exact ⟨g', by rwa [Nat.sub_add_cancel hS] at cost,
        fun x hx => (run x).trans (run_g _ x ((Nat.le_sub_iff_add_le' hS).2 hx))⟩
    · exact ⟨.ret ((read S next).eval Classical.ofNonempty), by simp [QueryAlg.AtMost],
        fun x hx => absurd (Nat.le_of_add_right_le hx) hS⟩

/-- On bits, it is an ordinary decision tree of depth `D`. -/
theorem QueryTree.hasDecisionTree (t : QueryTree (uniform ι Bool) β) {D : ℝ} (depth : t.DepthAtMost D) :
    HasDecisionTree (ι := ι) t.eval ⌊D⌋₊ := by
  obtain ⟨g, cost, run⟩ := t.exists_queryAlg depth
  rw [← funext run]
  clear run
  generalize ⌊D⌋₊ = N at cost
  induction g generalizing N with
  | ret b => exact ⟨.leaf b, Nat.zero_le _, rfl⟩
  | ask i next ih =>
    obtain _ | N := N
    · exact cost.elim
    · choose g depth_g eval_g using fun b => ih b N (cost b)
      exact ⟨.query i g, Nat.succ_le_succ (max_le (depth_g _) (depth_g _)),
        funext fun x => by simp [DecisionTree.eval, eval_g, QueryAlg.run]⟩

end AaronsonAmbainis
