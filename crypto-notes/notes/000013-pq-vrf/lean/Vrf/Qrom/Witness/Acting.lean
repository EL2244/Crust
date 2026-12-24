import Vrf.Qrom.Statement.Acting
import Vrf.Qrom.Proof.Normal.Unprobed
/-! # The pins around attackers that make calls hold -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right

theorem owner_at {Q J En : Type} {R : Q → Type} {S : System Q R} {name : S.Pub → En → J} {k} (h : Injective (name k)) (e) :
    owner name k (name k e) = some e := by
  have u : ∃ e', name k e' = name k e := ⟨e, rfl⟩
  rw [owner, dif_pos u, h u.choose_spec]
theorem relayed : Relayed := fun Q J Y En R S W cell name μ any wide k => by
  refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun e => ⟨?_, ?_, ?_, fun v h => ?_⟩⟩
  · exact congrArg (Prog.ask _) (funext fun | none => rfl | some _ => rfl)
  · exact congrArg (Prog.ask _) (funext fun | none => rfl | some _ => rfl)
  · exact congrArg (Prog.ask _) (funext fun | false => rfl | true => rfl)
  · simp only [toChecks, owner_at h]
    exact congrArg (Prog.ask _) (funext fun | false => rfl | true => rfl)
theorem handed : Handed := fun Q J Y En R S W cell name μ k => by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun e v h => ?_, fun _ _ => rfl⟩
  simp only [guesser, guess, toChecks, owner_at h]
  exact congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun | false => rfl | true => rfl))
namespace Trees.Pins
theorem answers_hold : Answers := fun Q Z R V S Sh Rl X Γ k c p v h => by
  refine ⟨by simp only [answers, h]; rfl, fun z => ⟨fun n => ?_, fun v₀ n u => ?_⟩⟩
  · simp only [answers]; rw [dif_neg fun ⟨c, v, a⟩ => n c v a]; rfl
  · have a : ∃ c v, Γ.names z (X.st k c v) := ⟨c, v₀, n⟩
    have e : a.choose = c := a.choose_spec.elim (u _)
    simp only [answers]; rw [dif_pos a]
    generalize a.choose = c' at e
    subst e
    rw [h]
    refine ⟨_, rfl, fun r => ⟨rfl, fun m => ⟨fun a i => ?_, fun i => ⟨fun g => ?_, fun δ g => ?_⟩⟩⟩⟩
    · simp only [Vole.Ops.Tells.query, List.findSome?, Option.bind_some, i]; rfl
    · simp only [Vole.Ops.Tells.query, List.findSome?, Option.bind_some, i, g, Option.map_none]; rfl
    · simp only [Vole.Ops.Tells.query, List.findSome?, Option.bind_some, i, g, Option.map_some]
      refine congrArg (Prog.bind _) (funext fun w => ?_)
      show Prog.via _ ((w.bind (Γ.T.tell m · z)).elim _ _) = _
      cases w.bind (Γ.T.tell m · z) <;> rfl
theorem relays : Relays := fun Q Z R V S Sh Rl X Γ k => by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun z => ⟨rfl, fun n => ?_⟩, fun _ => rfl⟩
  simp only [nearby, answers]; rw [dif_neg fun ⟨c, v, a⟩ => n c v a]; rfl
theorem follows : Follows := fun Q Z R V S Sh Rl X Γ M k t e => by
  refine ⟨fun _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ h => ?_, fun z n => ?_, fun _ => rfl, fun _ => rfl⟩
  iterate 6 simp only [simulator, h]; rfl
  simp only [simulator, answers]; rw [dif_neg fun ⟨c, v, a⟩ => n c v a]; rfl
theorem acting : Answers ∧ Relays ∧ Follows := ⟨answers_hold, relays, follows⟩
end Trees.Pins
theorem acting : Relayed ∧ Handed := ⟨relayed, handed⟩
theorem checkedGame : Unprobed := unprobed_holds
end Vrf.Qrom.Normal
