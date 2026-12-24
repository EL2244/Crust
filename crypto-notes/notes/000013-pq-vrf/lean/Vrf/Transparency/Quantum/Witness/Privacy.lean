import Vrf.Transparency.Quantum.Witness.PrivacySpec
import Vrf.Transparency.Quantum.Proof.Games
import Vrf.Transparency.Witness.Privacy
import Vrf.Math.Tables
import Vrf.Qrom.Counted
/-! # The pins hold -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Vrf.Transparency.Post.Small
open Classical Common Vrf.Nizk Vrf.Core Toy Labelling
attribute [-simp] Threshold.Witness.Pg.pure_eq Threshold.Witness.call_bind Threshold.Witness.sample_bind

theorem sameGames : SameGames := fun G X U Y Key Pub Z R V L => ⟨fun E νX ν α p => by
    have (E' : Env (G ⊕ X) (Pubs R X U)) : Core.beside E' (.random ν) = rom E' ν := by
      simp only [rom, Core.beside]
      congr 1
      · exact congrArg _ (funext fun _ => PMF.pure_map ..)
      · funext c s; cases c <;> rfl
    rw [Post.world, this]; rfl,
  fun W j D => by
    rw [fresh, fresh_eq, serve_via, serve_via]
    congr 4 <;> funext c s <;> rw [serve_call] <;> cases c <;> rfl⟩
theorem stores : Stores := fun G X U Y Key Pub Z S W P K α R V N s s' j rel Γ wit n => by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, rfl, fun w e => by simp [proving, show wit s = some w from e], fun e => by simp [proving, e], fun _ => rfl⟩
  · simp [kept, Vole.remember, n.symm]
  · simp [stored, n.symm]
theorem singles : Singles := fun S Key Pub Q A rel opens E => ⟨fun s w => by
    rw [only]; split <;> rename_i h
    · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg some (e.2 _ h.choose_spec.1)⟩
    · exact ⟨nofun, fun e => absurd ⟨w, e⟩ h⟩,
  fun p => by simp only [Double]; grind, fun l => (Math.pr_pure E (∃ p ∈ l, Double opens p)).trans (by congr)⟩
theorem tests : Tests := ⟨fun before z => by cases before <;> cases z <;> simp [Tester.host, echo, Tester.answer],
  fun two k k' => by cases k <;> cases k' <;> simp [back, echo, isKey, Tester.answer]⟩
theorem gaps : Gaps := by
  refine ⟨fun S W Z V rel E₀ keep G RG E wit B q d h n _ _ _ => ?_, fun T keep ε h => ?_⟩
  · rw [gap, serve_fst (g := proving (mute rel V) wit) (Inv := fun _ => True) (fun _ _ _ => Hop.leaves_true _) (fun c s _ => ?_) _ trivial, sub_self, abs_zero]
    cases c <;> simp only [Tester.host, proving, fixed, Tester.answer, mute]
    · simp
    · simp
    · cases wit _ <;> simp
  let B : Asker (fun _ : Empty => Unit) (fun _ : Empty => Unit) Unit Unit Bool Prop := (· = some true) <$> call (Ask.prove () ())
  have k : kept keep B = B := by cases keep <;> simp [kept, B, Vole.remember]
  have g (w : Bool) := h Empty _ .closed (fun _ => some w) B 0 0 0 1 (Math.steady_fixed _) (fun _ _ _ => trivial)
    ⟨(Qrom.Counted.classical (show Law.Calls _ B 0 from ⟨le_rfl, fun _ => trivial⟩)).mono zero_le_one le_rfl le_rfl le_rfl, ⟨le_rfl, fun _ => trivial⟩⟩
  have a := g true
  have b := g false
  simp only [k, gap, B, via_map, via_call, serve_map, serve_call, proving, Tester.host, Option.elim_some, Witness.sending, own_pure, map_pure,
    Math.pr_pure, Option.isSome_some, if_true, id] at a b
  simp only [Option.some.injEq, Bool.false_eq_true, if_false, abs_le] at a b
  linarith [a.2, b.1]
theorem pr_val' (p) : Small.W.Pr p = val p := by rw [← pr_val, Env.Pr, Env.Pr, (sameGames _ _ _ Bool Bool Bool _ _ _ lab).1]
theorem tested : Tested := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, pr_val', run, front, real, realBack, key, keyless, Labelling.draw,
      lab, mute, Witness.sending, left_sample, Function.update, fresh, realGen, idealGen]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
set_option maxHeartbeats 2000000 in
theorem doubled : Doubled := by
  have d : Double (fun (p : Bool) (_ : Bool) => p = true) true := ⟨true, false, by simp, rfl, rfl⟩
  refine ⟨?_, fun b => ⟨fun f => ?_, ?_, fun two t => ?_⟩⟩
  · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, pr_val', run, front, real, realBack, key, keyless, Labelling.draw,
      lab, mute, Witness.sending, left_sample, Function.update, readProof]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  · generalize only lab.rel = w
    (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, pr_val', run, front, real, realBack, key, keyless, Labelling.draw,
      lab, mute, Witness.sending, left_sample, Function.update, readProof, gap, asker, noting, askBack, proving, Tester.host, Says.pubs, fixed]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
    cases w (.rotate true true []) <;> simp [Prog.bind, val_ask, val_ret, d]
  · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, pr_val', run, front, real, realBack, key, keyless, Labelling.draw,
      lab, mute, Witness.sending, left_sample, Function.update, readProof, doubles, namer, stored, noting, Says.pubs]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
    simp [d]
  · cases two <;> cases b <;> fin_cases t <;> (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, pr_val', run, front, real, realBack, key, keyless, Labelling.draw,
      lab, mute, Witness.sending, left_sample, Function.update, readProof, fresh, realGen, idealGen, teller, back, source, fixed]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
set_option maxHeartbeats 2000000 in
theorem shown_holds : Shown := by
  refine ⟨Math.steady_fixed _, ((Math.steady_fixed _).beside _).beside _, (Qrom.Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl, fun j => ?_, fun keep b => ⟨?_, ?_, ?_⟩⟩
  · simp [readKey, Law.Calls, call, bind, Prog.bind, pure]
  · exact pr_zero _ (Hop.leaves_map _ fun _ (h : Double shown.opens _) => h.elim fun _ h => h.elim fun _ h => h.1 (h.2.1.symm.trans h.2.2))
  iterate 2
    simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, run, readKey, front]
    simp [Law.Calls, call, bind, Prog.bind, pure, onProve]
  · cases keep <;> cases b <;> (simp [stored_true, store, show ∀ F : Fr (Prop × Option (Fin 2)), stored false F = F from fun _ => rfl, -bind_pure_comp, -map_pure, map_eq_pure_bind, pr_val', run, front, real, realBack, key, keyless, Labelling.draw,
      lab, mute, Witness.sending, left_sample, Function.update, readKey, shown]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
theorem marks : Marks := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem inhabited : Nonempty (Tester Unit Bool Unit fun _ : Bool => Bool) ∧
    Nonempty (Prober _ (Hashes (fun _ : Empty => Unit) Bool Bool fun _ : Empty => Unit) Bool Bool Bool Bool Prop) :=
  ⟨⟨echo _ _ ()⟩, ⟨teller lab (fixed _ _ _) true 0 (game honest true)⟩⟩
end Vrf.Transparency.Post.Small
