import LossyFunctions.Hybrids.Blind
import LossyFunctions.Setting.Efficient

/-!
# One swap goes unnoticed
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

namespace PermutableFamily
theorem ptime_length (P : PermutableFamily) : PTime enc fun a : ℕ × ℕ => P.length a.1 a.2 :=
  (P.permute_efficient false).length (x := fun _ => (fun _ => 0, fun _ => 0, fun _ => 0)) (by ptime)

variable [Regime] [Attackers] {P : PermutableFamily} {s k : Scale} {m : Index → ℕ}

/-- The family is subexponentially secure against the given attackers. -/
def Hides (P : PermutableFamily) : Prop := ∀ {s k : Scale} {m : Index → ℕ}, s ≪ k → ∀ y y' : ∀ i, Str (m i),
  (∀* i, m i ≤ k i ∧ number (y' i) = number (y i) + 1) →
    Hidden s (fun i => law fun K => P.permute (k i) (m i) false (K, y i, y' i))
      fun i => law fun K => P.permute (k i) (m i) true (K, y i, y' i)

theorem Hides.isPermutable (hP : P.Hides) (sk : s ≪ k) (hm : Poly s m) : IsPermutable s k fun i => P.perm (k i) (m i) := by
  have length := P.ptime_length
  have size : Poly k fun i => codeLength (k i, m i) := by small
  refine ⟨Small.of_efficient P.perm_efficient (by ptime) (by ptime) _ size,
    Small.of_efficient P.inverse_efficient (by ptime) (by ptime) _ size, fun F hF y y' next => ?_⟩
  have eval : Small k fun i => P.eval (k i) (m i) := .of_efficient P.eval_efficient (by ptime) (by ptime) _ size
  have inverse : Small k fun i => P.evalInverse (k i) (m i) := .of_efficient P.evalInverse_efficient (by ptime) (by ptime) _ size
  have test := hF (fun i key x => (P.eval (k i) (m i) (key, x), P.evalInverse (k i) (m i) (key, x))) (by small)
  refine ((hP sk y y' ((hm.le sk).and next)).ex (test.mono sk.le)).of_sub_eq ?_
  filter_upwards [hm.le sk, next] with i le next
  have table (c : Bool) (K : Str (k i)) (π : Equiv.Perm (Str (m i)))
      (h : ∀ x, π x = if c then Equiv.swap (y i) (y' i) (P.perm _ _ K x) else P.perm _ _ K x) :
      (fun x => (P.eval _ _ (P.permute (k i) (m i) c (K, y i, y' i), x), P.evalInverse _ _ (P.permute (k i) (m i) c (K, y i, y' i), x))) =
        withInverse π := funext fun x => by
    have correct (x) := P.correct _ _ le c K _ _ x next
    simp only [← h] at correct
    exact Prod.ext (correct x).1 (by simpa [withInverse] using (correct (π.symm x)).2)
  simp only [ex_law, fun K => table false K (P.perm _ _ K) fun _ => rfl,
    fun K => table true K ((P.perm _ _ K).trans (Equiv.swap (y i) (y' i))) fun _ => rfl]

end PermutableFamily

end LossyFunctions
