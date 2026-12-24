import SizeDepth.Formula.Rules
import Shared.Complexity.Definitions.Formula
import Shared.Complexity.Math.F2

/-! Writing a formula out in full, with AND, OR and negated variables. A sum over `k` bits becomes `k` levels of additions,
and an addition becomes two levels of gates. -/

namespace SizeDepth

open Complexity

variable {ν ι : Type} {d d' : ℕ} {f g : (ι → Bool) → F2}

/-- For each value `χ`, a formula of depth at most `d` tells whether `f` has that value. -/
def HasDepth (d : ℕ) (f : (ι → Bool) → F2) : Prop :=
  ∀ χ : F2, ∃ F : DeMorganFormula ι, F.depth ≤ d ∧ ∀ x, F.eval x = decide (f x = χ)

namespace HasDepth

theorem mono (h : HasDepth d f) (le : d ≤ d') : HasDepth d' f := fun χ => (h χ).imp fun _ => .imp_left (·.trans le)

theorem const (c : F2) : HasDepth 0 fun _ : ι → Bool => c := fun χ => ⟨.const (decide (c = χ)), le_rfl, fun _ => rfl⟩

theorem var (i : ι) : HasDepth 0 fun x => ofBit (x i) := fun χ =>
  ⟨.lit i (decide (χ = 1)), le_rfl, fun x => (by decide : ∀ b (χ : F2), (b == decide (χ = 1)) = decide (ofBit b = χ)) (x i) χ⟩

theorem add (hf : HasDepth d f) (hg : HasDepth d g) : HasDepth (d + 2) fun x => f x + g x := fun χ => by
  choose F lowF evalF using hf
  choose G lowG evalG using hg
  refine ⟨.or (.and (F 0) (G χ)) (.and (F 1) (G (χ + 1))), by simp [DeMorganFormula.depth, lowF, lowG], fun x => ?_⟩
  simp only [DeMorganFormula.eval, evalF, evalG]
  rcases F2.eq_zero_or_one (f x) with a | a <;> rcases F2.eq_zero_or_one (g x) with b | b <;> simp only [a, b] <;>
    revert χ <;> decide

theorem mul (hf : HasDepth d f) (hg : HasDepth d g) : HasDepth (d + 1) fun x => f x * g x := fun χ => by
  obtain ⟨⟨F, lowF, evalF⟩, G, lowG, evalG⟩ := And.intro (hf χ) (hg χ)
  rcases F2.eq_zero_or_one χ with rfl | rfl
  · exact ⟨.or F G, Nat.succ_le_succ (max_le lowF lowG), fun x => by
      rcases F2.eq_zero_or_one (f x) with a | a <;> simp [DeMorganFormula.eval, evalF, evalG, a]⟩
  · exact ⟨.and F G, Nat.succ_le_succ (max_le lowF lowG), by simp [DeMorganFormula.eval, evalF, evalG, F2.mul_eq_one_iff]⟩

/-- Guessing costs depth: one addition for each bit. -/
theorem sum {k : ℕ} {f : (Fin k → Bool) → (ι → Bool) → F2} (h : ∀ y, HasDepth d (f y)) :
    HasDepth (d + 2 * k) fun x => ∑ y, f y x := by
  induction k with
  | zero => simpa using h _
  | succ k ih =>
    simp only [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    exact (ih fun _ => h _).add (ih fun _ => h _)

end HasDepth

theorem Expr.hasDepth [DecidableEq ν] (a : Expr ν ι) (γ : ν → List Bool) :
    HasDepth (2 * a.cost 1) fun x => a.eval (fun i => ofBit (x i)) γ := by
  induction a generalizing γ with
  | const | guess => exact .const _
  | var i => exact .var i
  | add a b ha hb =>
    exact (((ha γ).mono (le_max_left _ (2 * b.cost 1))).add ((hb γ).mono (le_max_right ..))).mono (by simp only [cost]; omega)
  | mul a b ha hb =>
    exact (((ha γ).mono (le_max_left _ (2 * b.cost 1))).mul ((hb γ).mono (le_max_right ..))).mono (by simp only [cost]; omega)
  | sum n k a ha => exact (HasDepth.sum (k := k) fun _ => ha _).mono (by simp only [cost]; omega)

theorem Expr.exists_deMorgan [DecidableEq ν] {a : Expr ν ι} {f : (ι → Bool) → Bool} (h : ∀ x, a.Decides x (f x = true)) :
    ∃ F : DeMorganFormula ι, F.eval = f ∧ F.depth ≤ 2 * a.cost 1 :=
  let ⟨F, low, eval⟩ := a.hasDepth (fun _ => []) 1
  ⟨F, funext fun x => by simp [eval, h x fun _ => []], low⟩

end SizeDepth
