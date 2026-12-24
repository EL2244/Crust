import Vrf.Transparency.Witness.PrivacySpec
import Vrf.Transparency.Proof.Teller
import Vrf.Nizk.Proof.Rom
/-! # The small directory -/
noncomputable section
namespace Vrf.Transparency.Toy
open Classical Common Vrf.Nizk Vrf.Core Labelling
variable {α β : Type}

def ans : (c : (Empty ⊕ Bool) ⊕ Empty) → Hashes (fun _ => Unit) Bool Bool (fun _ => Unit) c | .inl (.inr x) => x
abbrev W := world (X := Bool) (R := fun _ : Empty => Unit) (V := fun _ : Empty => Unit) .closed PMF.pure fun _ => .pure ()
theorem law_fixed (p : World (Pubs (fun _ : Empty => Unit) Bool Bool) (fun _ : Empty => Unit) α) : W.law p = fixed ans p := by
  have (e) (h : ∀ x v, table .closed PMF.pure (fun _ => .pure ()) e x = some v → v ∈ (PMF.pure x).support) :
      (lawWith W.answer p e).map Prod.fst = fixed ans p := by
    induction p generalizing e with
    | ret a => exact PMF.pure_map ..
    | draw l k ih => rw [lawWith, PMF.map_bind, fixed]; exact congrArg _ (funext fun b => ih b e h)
    | ask c k ih =>
      obtain (⟨⟨⟩⟩ | x) | ⟨⟨⟩⟩ := c
      rw [lawWith, PMF.map_bind, fixed]
      refine (bind_congr_support _ fun r hr => ?_).trans (PMF.bind_const ..)
      have a := table_possible _ _ _ (call (.inl (.inr x))) e h r (by rwa [lawWith_call])
      have b : r.1 = x := by simpa using a x r.1 (by simp [(table_call _ _ _ hr).1])
      exact (ih r.1 r.2 a).trans (by rw [b]; rfl)
  exact (bind_congr_support _ fun e he => this e (by simp [table_start _ _ _ he])).trans (PMF.bind_const ..)
def val (p : World (Pubs (fun _ : Empty => Unit) Bool Bool) (fun _ : Empty => Unit) Prop) : ℝ := (fixed ans p True).toReal
theorem pr_val (p) : W.Pr p = val p := by rw [Env.Pr, law_fixed, val]
theorem val_pure (a : Prop) : val (pure a) = if a then 1 else 0 := (pr_val _).symm.trans (pr_pure _ a)
theorem val_ret (a : Prop) : val (.ret a) = if a then 1 else 0 := val_pure a
theorem val_ask (c) (f) : val (.ask c f) = val (f (ans c)) := rfl
theorem val_draw (f : Bool → _) : val (.draw (unif Bool) f) = (val (f true) + val (f false)) / 2 := by
  show (((unif Bool).bind fun b => fixed ans (f b)) True).toReal = _
  rw [← mean_ind_true, mean_bind, mean_unif]
  simp only [mean_ind_true, Fintype.sum_bool, ENNReal.toReal_div, Fintype.card_bool]
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]; rfl
theorem left_sample {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (l : PMF α) :
    (left (sample l : Prog Q A α) : Prog _ (Two A A') α) = sample l := rfl

set_option maxHeartbeats 1000000 in
theorem broken : Broken := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  iterate 2 · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, lookAfter]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  iterate 2 · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, lookBefore]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  iterate 2 · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, insertAfter]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  iterate 2 · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, insertBefore]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  iterate 2 · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, again]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  iterate 2 · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, stealBefore]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  iterate 2 · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, stealAfter]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  iterate 2 · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, stealRotate]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  iterate 2 · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, readProof]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
set_option maxHeartbeats 2000000 in
theorem allowed : Allowed := fun b => by
  constructor
  · cases b <;> (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, before]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
  · cases b <;> (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, carried]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
theorem mute_hides {S W Z : Type} (rel : S → W → Prop) (V : Z → Type) (ν) : (mute rel V).Hides ν fun _ _ => 0 := fun G RG E B q n _ => by
  rw [System.slack_eq, sub_nonpos, System.real]
  suffices h : ∀ c L (u : List (S × W) × (mute rel V).σ × Log V), L = u.1 → Twin (fun r r' => r.1 = r'.1 ∧ r.2 = r'.2.1)
      ((mute rel V).realHost (RG := RG) c L) ((mute rel V).simHost c u) by
    have := Twin.serve (Inv := fun L u => L = u.1) h B (s := []) (t := ([], (mute rel V).start, [])) rfl
    exact Twin.pr_le (A := Prod.fst) (this.mono fun _ _ e h => .inl (e.1 ▸ h)) _
  rintro c _ u rfl
  cases c <;> simp only [System.realHost, System.simHost]
  · exact .maps _ fun _ => ⟨rfl, rfl⟩
  · exact .ask _ fun _ => .ret ⟨rfl, rfl⟩
  · split <;> exact .pure ⟨rfl, rfl⟩
set_option maxHeartbeats 2000000 in
theorem premises : Premises := by
  refine ⟨id, ⟨fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ => le_rfl, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial⟩, mute_hides _ _ _, fun _ => rfl, fun σ h s j => ?_, fun G RG E B q _ => (pr_zero _ ?_).le,
    fun G RG E B q _ => (pr_zero _ ?_).le, fun b => ⟨?_, ?_⟩⟩
  · simp [lab, mass]
  · exact Hop.leaves_bind (Hop.leaves_true _) fun x _ a => @of_decide_eq_false _ (_) a.2 ⟨_, a.1⟩
  · exact Hop.leaves_bind (Hop.leaves_true _) fun x _ a => a.2 (@of_decide_eq_true _ (_) a.1)
  · simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Front.Fits, run, honest, front]
    simp [Law.Calls, call, bind, Prog.bind, pure]
  · (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, honest, Labelling.rel]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
theorem budget : Budget := fun q n => by
  simp [Front.Fits, Law.Calls, call, bind, Prog.bind]
theorem oneGeneration : OneGeneration := by
  refine ⟨?_, ?_, ?_, ?_, fun ε l h => l.not_ge (le_trans ?_ (h Unit nofun () 0))⟩
  iterate 4
    · rw [fresh_eq]; (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, lax, stuck, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, realGen, idealGen, keyless, Labelling.draw]; try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans])
      all_goals norm_num
  show 1 ≤ ((PMF.pure (true, ())).toOuterMeasure {r | ∃ k, lab.opens r.1 k}).toReal
  rw [PMF.toOuterMeasure_pure_apply, if_pos (by simp [lab])]; simp
theorem inhabited : Nonempty Sys ∧ Nonempty (Att Prop) ∧ Nonempty (Fr Prop) ∧
    Nonempty (Teller (fun _ : Empty => Unit) Bool Bool Bool Bool (fun _ : Empty => Unit) Prop) :=
  ⟨⟨mute _ _⟩, ⟨honest⟩, ⟨game honest true⟩, ⟨lab.teller (mute lab.rel _) id Says.pubs true true 0 (game honest true)⟩⟩
end Vrf.Transparency.Toy
