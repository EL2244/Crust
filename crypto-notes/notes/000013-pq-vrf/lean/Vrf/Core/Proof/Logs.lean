import Vrf.Core.Proof.Tied
/-! # Logs, open entries and fresh entries -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common Vrf.Core.System
variable {Q : Type} {R : Q → Type} {S : System Q R} {l : S.Log} {e e' : S.Entry}

theorem opened_cons {m : List (S.Act × Bool)} (a) (h : Opened m e) : Opened (a :: m) e :=
  let ⟨l', s, o⟩ := h; ⟨l', s.trans (List.suffix_cons _ _), o⟩
@[simp] theorem acts_output (r) : acts (S := S) (⟨.output e, r⟩ :: l) = acts l := rfl
@[simp] theorem acts_act (a r) : acts (S := S) (⟨.act a, r⟩ :: l) = (a, S.done a r) :: acts l := rfl
theorem fresh_output {r} : Fresh (⟨.output e, r⟩ :: l) e' ↔ Fresh l e' ∧ e' ≠ e := by
  refine ⟨fun h => ⟨⟨h.1, fun y m => h.2 y (.tail _ m)⟩, fun q => h.2 r (q ▸ .head _)⟩, fun h => ⟨h.1.1, fun y m => ?_⟩⟩
  rcases List.mem_cons.1 m with q | m
  · exact h.2 (Asks.output.inj (congrArg Sigma.fst q))
  · exact h.1.2 y m
theorem fresh_act {a r} : Fresh (⟨.act a, r⟩ :: l) e ↔ Fresh l e ∧ ¬ Opened ((a, S.done a r) :: acts l) e := by
  refine ⟨fun h => ⟨⟨fun o => h.1 (opened_cons _ o), fun y m => h.2 y (.tail _ m)⟩, h.1⟩, fun h => ⟨h.2, fun y m => ?_⟩⟩
  rcases List.mem_cons.1 m with q | m
  · cases congrArg Sigma.fst q
  · exact h.1.2 y m
theorem fresh_note {c r} (h : Fresh (S.note c r l) e) : Fresh l e := by
  cases c
  exacts [(fresh_output.1 h).1, (fresh_act.1 h).1, h]
theorem host_note (c : S.Ask) (s : S.State) : Leaves (fun r => r.2.1 = s.1 ∧ r.2.2.2 = S.note c r.1 s.2.2) (S.host (.inr c) s) := by
  cases c <;> exact Hop.leaves_map _ fun _ => ⟨rfl, rfl⟩
end Vrf.Core.Proof
