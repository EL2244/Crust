import WalkingOut.Runs.Protocol
import WalkingOut.Staircases.Recipe

/-!
# A run has small circuits if its ingredients have

Bob's plan and Alice's bit only choose among the ingredients. The circuit computes all the choices and selects one, by
the rules of `Runs/Branching`.
-/

namespace WalkingOut.Recipe
open Complexity Cryptography
variable {α β A B Q R : Type} [Bits α] [Bits β] [Bits A] [Bits B] [Bits Q] [Bits R] {O : GateSet} {m s U : ℕ}

/-- Branching on Bob's plan. -/
theorem circuit_by_plan {f : Strategy → α → β} {plan : α → StairPlan (m + 1)} (known : IsProj plan)
    (each : ∀ strategy ≠ .relay 0, HasCircWith O (f strategy) s) :
    HasCircWith O (fun x => f (plan x).strategy x) ((4 * m + 1) * (s + (4 * m + 1) + 2 * len β)) := by
  refine (circuit_by_cases known fun p : StairPlan (m + 1) => each _ p.strategy_ne_relay_zero).mono ?_
  grw [len_fin_le]
  simp

/-- The coins and the messages have at most `U` bits, and every ingredient has a circuit of size `U`. -/
structure Sized (P : Recipe m A B Q R) (O : GateSet) (U : ℕ) : Prop where
  short : len A ≤ U ∧ len B ≤ U ∧ len Q ≤ U ∧ len R ≤ U
  stair : ∀ t, HasCircWith O (P.stair · t) U
  relay : ∀ i : Fin m, HasCircWith O (fun x : B × R => P.relay x.1 i.succ x.2) U
  top : ∀ t, HasCircWith O (P.top · t) U
  answer : ∀ a t, HasCircWith O (fun x : A × Q => P.answer a x.1 t x.2) U
  test : HasCircWith O (fun x : B × R => P.test x.1 x.2) U

/-- Enough gates to choose, by Bob's plan or Alice's bit, among ingredients of size `U`. -/
abbrev runSize (m U : ℕ) : ℕ := (4 * m + 1) * (7 * U + 4 * m + 6)

theorem le_runSize (le : s ≤ 7 * U + 4 * m + 6) : s ≤ runSize m U := le.trans (Nat.le_mul_of_pos_left _ (by omega))

namespace Sized
variable {P : Recipe m A B Q R} (h : P.Sized O U)
include h

theorem conversation_short : len A + len (StairPlan (m + 1) × B) + len Unit + len Q + len R ≤ runSize m U := by
  have := h.short
  have : len (StairPlan (m + 1)) ≤ 4 * m + 1 := (len_fin_le _).trans_eq (by simp)
  rw [len_prod, len_unit]
  exact le_runSize (by omega)

theorem conversation_request (t : Fin (m + 1)) : HasCircWith O (P.conversation.request t) (runSize m U) := by
  have := h.short
  have each (s : Strategy) (not_first : s ≠ .relay 0) : HasCircWith O (fun x : B × Option R =>
      s.sends t (P.stair x.1 t) (x.2.elim P.unused (P.relay x.1 t)) (P.top x.1 t)) (5 * U) := by
    obtain sends | ⟨rfl, sends⟩ | sends := s.sends_cases Q t <;> simp only [sends]
    · exact ((h.stair t).comp_proj IsProj.id.fst).mono (by omega)
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x := t) (by simpa using not_first)
      exact (circuit_on_option (f := (P.relay · i.succ)) (h.relay i) P.unused).mono (by omega)
    · exact ((h.top t).comp_proj IsProj.id.fst).mono (by omega)
  have input : IsProj fun x : (StairPlan (m + 1) × B) × Option R => x := .id
  exact (circuit_by_plan input.fst.fst fun s ok => (each s ok).comp_proj (input.fst.snd.prodMk input.snd)).mono
    (Nat.mul_le_mul_left _ (by omega))

theorem conversation_answer (t : Fin (m + 1)) : HasCircWith O (P.conversation.answer t) (runSize m U) := by
  have := h.short
  have input : IsProj fun x : (Bool × A) × Unit × Q => x := .id
  refine (circuit_by_cases input.fst.fst fun a => (h.answer a t).comp_proj (input.fst.snd.prodMk input.snd.snd)).mono ?_
  rw [Fintype.card_bool, len_bool]
  exact le_runSize (by omega)

theorem conversation_guess : HasCircWith O P.conversation.guess (runSize m U) := by
  have := h.short
  have each (s : Strategy) :
      HasCircWith O (fun x : B × Option R => s.guess (x.2.any (P.test x.1))) (U + len R + 3 * len Bool) := by
    have test := (circuit_on_option h.test false).congr (g := fun x => x.2.any (P.test x.1))
      fun (_, e) => by cases e <;> rfl
    cases s
    exacts [(IsProj.const true).with, (IsProj.const false).with, test, test]
  have input : IsProj fun x : (StairPlan (m + 1) × B) × Option R => x := .id
  refine (circuit_by_plan input.fst.fst fun s _ => (each s).comp_proj (input.fst.snd.prodMk input.snd)).mono ?_
  rw [len_bool]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **The run has size polynomial in `m` and `U`.** -/
theorem conversation {T : ℕ} (le : runSize m U ≤ T) : P.conversation.SizedWith O T where
  short := h.conversation_short.trans le
  opening := (IsProj.const ()).with
  request t := (h.conversation_request t).mono le
  answer t := (h.conversation_answer t).mono le
  guess := h.conversation_guess.mono le

end Sized
end WalkingOut.Recipe
