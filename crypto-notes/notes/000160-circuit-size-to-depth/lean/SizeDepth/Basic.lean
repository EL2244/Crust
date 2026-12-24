import SizeDepth.Definitions
import Shared.Complexity.Timed.Rules
import Shared.Complexity.PolyTime.Binary.Nat

/-! A few facts about the definitions that several parts of the proof use. -/

noncomputable section

namespace SizeDepth

open Complexity

/-- Whether a configuration accepts, given its kind and whether its two successors accept. -/
def StateKind.verdict (P : Bool → Prop) : StateKind → Prop
  | existential => ∃ b, P b
  | universal => ∀ b, P b
  | accepting => True
  | rejecting => False

theorem AlternatingMachine.accepts_iff {Z : AlternatingMachine} {x : List Bool} {c : Z.Config} :
    Z.Accepts x c ↔ (Z.kind c.state).verdict fun b => Z.Accepts x (Z.step x c b) := by
  constructor
  · intro h
    cases h with
    | accepting kind => rw [kind]; trivial
    | existential b kind next => rw [kind]; exact ⟨b, next⟩
    | universal kind next => rw [kind]; exact next
  · cases kind : Z.kind c.state
    exacts [fun ⟨b, h⟩ => .existential b kind h, .universal kind, fun _ => .accepting kind, False.elim]

/-- A constructible function is computed from any string of the right length. -/
theorem ConstructibleIn.inTime_length {f T : ℕ → ℕ} (h : ConstructibleIn f T) (long : ∀ n, n ≤ T n) :
    InTime (fun x => x) (fun x => (enc (Binary.mk (f x.length))).word) fun x => T x.length :=
  (InTime.unaryLength.comp (InTime.pull (i := encode) (o := fun n => encode (Binary.mk (f n))) (T := T) h List.length)).mono
    ((BigO.of_le fun _ => long _).add .rfl)

variable {Ω : Type} {e : Ω → Tree} {n w T : Ω → ℕ}

/-- A number that is known in binary is written out in unary, one mark at a time. -/
theorem inTime_writeUnary {i : Ω → List Bool} (h : InTime i (fun ω => (e ω).word) T) (hn : BTime e n) :
    ∃ k : ℕ, InTime i (fun ω => encode (n ω)) fun ω => T ω + (i ω).length + (n ω + 1) * (e ω).size ^ k := by
  obtain ⟨k, marks⟩ := InTime.stream (piece := fun _ _ _ => [true, false]) h hn (.const _)
  refine ⟨k, (marks.append (.const [false])).congr fun ω => ?_⟩
  induction n ω with
  | zero => rfl
  | succ n ih => exact (congrArg (true :: false :: ·) ih).trans (by simp [List.range_succ_eq_map, List.flatMap_map])

/-- A number modulo `2 ^ w`, as a word. -/
def wordOf (w n : ℕ) : Word w := ⟨.ofNat _ n⟩

theorem val_wordOf (w n : ℕ) : (wordOf w n).val.val = n % 2 ^ w := rfl

theorem val_wordOf_of_lt {w n : ℕ} (lt : n < 2 ^ w) : (wordOf w n).val.val = n := Nat.mod_eq_of_lt lt

@[simp] theorem wordOf_val {w : ℕ} (s : Word w) : wordOf w s.val.val = s :=
  Binary.ext (Fin.ext (Nat.mod_eq_of_lt s.val.isLt))

theorem ptime_wordOf (hw : PTime e w) (hn : BTime e n) : PTime e fun ω => wordOf (w ω) (n ω) := hn.mod_two_pow hw

end SizeDepth
