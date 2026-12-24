import TractableCSP.PartialAssignments
import TractableCSP.RankLogic.Ranks

/-!
# The algorithm's linear system, with coefficients zero and one

Equation (1.1) has a coefficient -1, which a matrix of zeros and ones cannot hold. So every tuple y gets two unknowns:
(true, y) for μ(y), and (false, y) for -μ(y).
-/

noncomputable section
namespace TractableCSP.RankLogic
open Finset Classical

/-- The kinds of equation: the two unknowns of a tuple are opposite, and (1.1), (1.2) and (1.3). -/
inductive Kind | opposite | marginal | support | fix
deriving Inhabited, DecidableEq

instance : Fintype Kind := ⟨{.opposite, .marginal, .support, .fix}, fun kind => by cases kind <;> simp⟩

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] {k p : ℕ}

/-- There is an equation of each kind for every tuple y and variable v. These are the unknowns that occur in it. -/
def Occurs (k : ℕ) (Z : Set (Partial V D)) (z : Partial V D) : Kind × Small k V D × V → Bool × Small k V D → Prop
  | (.opposite, y, _), (_, u) => u.1 = y.1
  | (.marginal, y, v), (sign, u) => (#(vars y.1) < k ∧ y.1 v = none) ∧
      (sign = true ∧ (∃ a, u.1 = assign y.1 v a) ∨ sign = false ∧ u.1 = y.1)
  | (.support, y, _), (sign, u) => y.1 ∉ Z ∧ sign = true ∧ u.1 = y.1
  | (.fix, y, _), (sign, u) => vars y.1 = vars z ∧ sign = true ∧ u.1 = y.1

/-- The right side is one only in the equation μ(z) = 1. -/
def IsOne (k : ℕ) (z : Partial V D) (equation : Kind × Small k V D × V) : Prop := equation.1 = .fix ∧ equation.2.1.1 = z

theorem sum_extensions (μ : Partial V D → ZMod p) {y : Partial V D} (size : #(vars y) < k) (v : V) :
    ∑ u : Small k V D, (if ∃ a, u.1 = assign y v a then μ u.1 else 0) = ∑ a, μ (assign y v a) := by
  rw [← sum_filter]
  refine (sum_bij (fun a _ => ⟨assign y v a, card_vars_assign size v a⟩) (by simp) (fun a _ b _ same => ?_)
    (fun u mem => ?_) (by simp)).symm
  · simpa [assign] using congrFun (congrArg Subtype.val same) v
  · obtain ⟨a, same⟩ := (mem_filter.1 mem).2
    exact ⟨a, mem_univ a, Subtype.ext same.symm⟩

/-- The left sides of the equations. -/
theorem sum_occurs (Z : Set (Partial V D)) (z : Partial V D) (μ : Bool → Partial V D → ZMod p) (kind : Kind)
    (y : Small k V D) (v : V) :
    ∑ u, (if Occurs k Z z (kind, y, v) u then μ u.1 u.2.1 else 0) = match kind with
      | .opposite => μ true y.1 + μ false y.1
      | .marginal => if #(vars y.1) < k ∧ y.1 v = none then ∑ a, μ true (assign y.1 v a) + μ false y.1 else 0
      | .support => if y.1 ∈ Z then 0 else μ true y.1
      | .fix => if vars y.1 = vars z then μ true y.1 else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases kind
  case opposite => simp [Occurs, Subtype.val_inj]
  case marginal =>
    by_cases h : #(vars y.1) < k ∧ y.1 v = none
    · simp [Occurs, Subtype.val_inj, h, sum_extensions _ h.1]
    · simp [Occurs, h]
  case support => by_cases h : y.1 ∈ Z <;> simp [Occurs, Subtype.val_inj, h]
  case fix => by_cases h : vars y.1 = vars z <;> simp [Occurs, Subtype.val_inj, h]

/-- The new system is solvable if and only if the algorithm's system is. -/
theorem extendable_iff_solvableMod [Nonempty V] (Z : Set (Partial V D)) {z : Partial V D} (size : #(vars z) ≤ k) :
    Extendable (ZMod p) k Z z ↔ SolvableMod p (Occurs k Z z) (IsOne k z) := by
  constructor
  · intro ⟨μ, solves⟩
    let signed (sign : Bool) (y : Partial V D) := if sign then μ y else -μ y
    refine ⟨fun u => signed u.1 u.2.1, fun (kind, y, v) => (sum_occurs Z z signed kind y v).trans ?_⟩
    cases kind
    case opposite => simp [signed, IsOne]
    case marginal => simp +contextual [signed, IsOne, solves.marginal]
    case support => simpa [signed, IsOne] using solves.support y.1 y.2
    case fix =>
      by_cases same : y.1 = z
      · simp [signed, IsOne, same, solves.fixes.1]
      · simpa [signed, IsOne, same] using solves.fixes.2 y.1
  · intro ⟨unknown, solves⟩
    obtain ⟨μ, rfl⟩ : ∃ μ : Bool → Partial V D → ZMod p, unknown = fun u => μ u.1 u.2.1 :=
      ⟨fun sign y => if size : #(vars y) ≤ k then unknown (sign, ⟨y, size⟩) else 0, funext fun u => by simp [u.2.2]⟩
    have equation (kind y size v) := (sum_occurs Z z μ kind ⟨y, size⟩ v).symm.trans (solves _)
    have v₀ : V := Classical.arbitrary V
    refine ⟨μ true, fun y v size free => ?_, fun y size out => ?_, ?_, fun y same other => ?_⟩
    · have marginal : ∑ a, μ true (assign y v a) + μ false y = 0 := by
        simpa [IsOne, size, free] using equation .marginal y size.le v
      have opposite : μ true y + μ false y = 0 := by simpa [IsOne] using equation .opposite y size.le v
      exact add_right_cancel (marginal.trans opposite.symm)
    · simpa [IsOne, out] using equation .support y size v₀
    · simpa [IsOne] using equation .fix z size v₀
    · simpa [IsOne, same, other] using equation .fix y (same ▸ size) v₀

end TractableCSP.RankLogic
