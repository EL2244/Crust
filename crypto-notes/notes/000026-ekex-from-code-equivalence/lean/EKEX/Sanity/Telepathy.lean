import EKEX.Sanity.Leaky
import EKEX.Definitions.Program

/-! # An admissible implementation that two parties cannot run

Nothing is sent, and Alice's coins fix both strings. This is admissible, so the claim that eKEX can be run needs more. -/

noncomputable section
namespace EKEX
open Complexity

/-- In a conversation, Bob's result depends on Alice's coins only through the bits that were sent. -/
theorem Implementation.TwoParty.bob_hears {P : Protocol} {I : Implementation P} {turns s : ℕ} (h : I.TwoParty turns s) (l : Fin 8)
    (a a' b : Coins) (same : I.sent ((I.play (a, b)).1 l) = I.sent ((I.play (a', b)).1 l)) :
    (((I.play (a, b)).1 l).batch.map fun B => (B.kept, B.bob)) = ((I.play (a', b)).1 l).batch.map fun B => (B.kept, B.bob) := by
  obtain ⟨turn, h⟩ := h
  obtain ⟨-, -, ⟨circuit, -, right⟩, -⟩ := h l
  refine (right (a, b)).symm.trans (Eq.trans ?_ (right (a', b)))
  simp only [same]

namespace Telepathy

@[reducible] def implementation : Implementation Leaky.protocol :=
  { Leaky.implementation with
    length := 0
    encode := fun _ => Fin.elim0
    play := fun c => (fun l => .completed (Leaky.batchOf (eightStrings c.1 l)), eightStrings c.2) }

theorem admissible : implementation.Admissible := by
  refine ⟨by norm_num, ⟨0, by norm_num, _, .start, fun j => j.1.elim0⟩,
    law fun x : Fin 8 → Fin 256 → Bool => (fun l => .completed (Leaky.batchOf (x l)), fun l => Leaky.batchOf (x l)), ?_, ?_, ?_, ?_⟩
  · refine .of_eq ?_ (by positivity)
    refine (law_pair (fun c l => Outcome.completed (P := Leaky.protocol) (length := 0) (Leaky.batchOf (eightStrings c l))) eightStrings).trans ?_
    rw [law_eightStrings, law_map]
    exact congrArg (Law.prod · _) (law_comp law_eightStrings fun (x : Fin 8 → Fin 256 → Bool) (l : Fin 8) =>
      Outcome.completed (P := Leaky.protocol) (length := 0) (Leaky.batchOf (x l)))
  · exact (law_map _ _).trans (law_pi_eq_pi fun _ : Fin 8 => Leaky.batchOf)
  · intro x hx l B h
    obtain ⟨_, rfl⟩ := mem_support_law.1 hx
    exact Outcome.completed.inj h
  · rw [pr_law, Law.pr_eq_zero _ fun _ ⟨_, _, h⟩ => by cases h]
    positivity

/-- No number of turns and gates is enough. -/
theorem not_twoParty (turns s : ℕ) : ¬implementation.TwoParty turns s := fun h => by
  have := h.bob_hears 0 (fun _ _ => false) (fun _ _ => true) (fun _ _ => false) (funext fun i => i.elim0)
  exact Bool.false_ne_true (congrFun (congrArg Prod.snd (Option.some.inj this)) 0)

/-- Nor can the messages be read from what was sent. -/
theorem not_decodable (s : ℕ) : ¬implementation.Decodable s := fun ⟨_, _, right⟩ => by
  have quiet := right (fun _ _ => false, fun _ _ => false) 0 _ rfl
  have loud := right (fun _ _ => true, fun _ _ => false) 0 _ rfl
  exact absurd (congrFun (quiet.symm.trans loud) ⟨0, ()⟩) (by decide)

end Telepathy
end EKEX
