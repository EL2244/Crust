import EKEX.Definitions.Attackers
import Shared.Complexity.Circuit.Bool

/-! # Eve's input and her requests for keys, as Boolean circuits -/

noncomputable section
namespace EKEX
open Complexity Function

theorem Eve.isProj_start {Step : Type → Type} {In : Type} [Bits In] (E : Eve Step In) : IsProj E.start := .pi fun w =>
  IsProj.elim (E.input w) (f := wiresOf) (.const false) (.pi fun i => (IsProj.id.bit i).toBool)

namespace Keys
variable {n : ℕ} (keys : Keys n) (j : Fin n) (request : Fin 2 → Bool)

/-- The bits that one session holds: its answer to a Reveal, and its answer to a Test. -/
abbrev Bit : Type := Bool × Option (Fin 512)

def stored (b : Bit) : Bool := (keys j b.1).elim false fun key => b.2.elim true key

theorem isProj_stored (b : Bit) : IsProj fun keys : Keys n => keys.stored j b := by
  have one : IsProj fun o : Option Key => o.elim false fun key => b.2.elim true key := fun _ => by
    cases b.2 with
    | none => exact .inl ⟨.inl (), funext fun o => by cases o <;> rfl⟩
    | some i => exact .inl ⟨.inr ⟨i, ()⟩, funext fun o => by cases o <;> rfl⟩
  exact one.comp ((IsProj.apply b.1).comp (IsProj.apply (δ := fun _ : Fin n => Bool → Option Key) j))

theorem answer_eq : keys.answer j request = fun i => request 0 && keys.stored j (request 1, i) := by
  unfold answer stored
  cases request 0
  · rfl
  · cases h : keys j (request 1) <;> simp [h]

theorem stored_after (j' : Fin n) (b : Bit) :
    (keys.after j request).stored j' b = xor (keys.stored j' b) (if j' = j then request 0 && keys.stored j b else false) := by
  by_cases e : j' = j <;> cases h : request 0 <;> simp [after, stored, h, e]

theorem hasCirc_answer {α : Type} [Bits α] {request : α → Fin 2 → Bool} {held : α → Bit → Bool}
    (hr : ∀ i, IsProj (request · i)) (hh : ∀ b, IsProj (held · b)) :
    HasCirc (fun x i => request x 0 && held x (request x 1, i)) 2052 := by
  refine (HasCirc.pi_const (s := 4) fun i => ?_).mono (by simp)
  have choice := HasCirc.ifThenElse (p := fun x => request x 1 = true) (u := 0) (s := 0) (t := 0)
    ((hr 1).hasCirc.congr fun _ => by simp) (hh (true, i)).hasCirc (hh (false, i)).hasCirc
  refine ((HasCirc.boolOp and ((hr 0).hasCirc (s := 0)) choice).mono (by simp)).congr fun x => ?_
  cases request x 1 <;> rfl

theorem hasCirc_after {α : Type} [Bits α] {request : α → Fin 2 → Bool} {keys : α → Keys n} (hr : IsProj (request · 0))
    (hk : IsProj keys) : HasCirc (fun x => (keys x).after j (request x)) 1026 := by
  have size : len (Option Key) = 513 := (rfl : _ = len (Bool × Key)).trans (by simp [len_prod, len_fun])
  have cleared : HasCirc (fun x t => if request x 0 then none else keys x j t) 1026 := by
    refine (HasCirc.pi_const fun t => HasCirc.of_bits (s := 1) fun i => ?_).mono (by simp [size])
    refine (IsProj.op (fun r b => if r = 1 then 0 else b) hr.ofBool
      (((IsProj.apply t).comp ((IsProj.apply j).comp hk)).bit i)).congr fun x => ?_
    cases request x 0 <;> rfl
  refine (cleared.share ((IsProj.update j (hk.comp IsProj.id.fst) IsProj.id.snd).hasCirc (s := 0))).congr fun x => ?_
  cases h : request x 0 <;> simp [after, h]

end EKEX.Keys
