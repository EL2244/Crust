import Vrf.Qrom.Proof.Normal.Outer
import Vrf.Qrom.Proof.Normal.LateTop
import Vrf.Qrom.Proof.Normal.OneShotBias
import Vrf.Qrom.Statement.Joined
/-! # Values outside a set, private oracles, and the owner of a one-shot key -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

theorem under_start {T : System Q R} (N : T.Sim) (G) (fake : Prog Q R α) (f : α → β) {p} (e : p = f <$> left (left fake)) :
    fixed G (N.under [] p) = (fixed (fun x => G (.inl x)) fake).map f := by
  subst e
  exact (congrArg _ (under_map ..)).trans ((fixed_map ..).trans (congrArg _ ((congrArg _ ((via_via ..).trans (via_via ..))).trans
    (fixed_via _ _ _ (fun _ => rfl) _))))
theorem outside : Outside := fun Q R S B fake η => by
  refine ⟨fun E A hE => ?_, ?_, ?_⟩
  · rw [System.Sim.delta, System.Sim.delta, game_run, game_run]
    congr 2
    · refine congrArg E.Pr (congrArg (_ >>= ·) (funext fun y => congrArg (· >>= _) (.symm ((serve_via ..).trans ?_))))
      refine congrArg (Prog.serve · _ _) (funext fun c => funext fun s => ?_)
      rcases c with x | e | a | e
      exacts [serve_call .., serve_call .., a.elim, serve_call ..]
    refine congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_)
    refine aside_tables (Z := {e // e ∉ B} ⊕ B) (V := Two (fun _ => S.Out) fun _ => S.Out) (Z' := Empty ⊕ S.Entry)
      (V' := Two Nothing fun _ => S.Out) (e := fun | .inl e => .inr e | .inr e => .inr e) (fun | .inl _ => id | .inr _ => id) ?_ ?_ fun t => ?_
    · rintro (a | a) (b | b) e <;> have := Sum.inr.inj e
      exacts [congrArg _ (Subtype.ext this), (a.2 (this ▸ b.2)).elim, (b.2 (this ▸ a.2)).elim, congrArg _ (Subtype.ext this)]
    · rintro (a | a) <;> exact PMF.map_id _
    refine (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
    refine congrArg₂ PMF.bind ?_ (funext fun y => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm))
    · exact (under_start (fakedWithin S B fake η) _ fake (·, ()) rfl).trans (Eq.symm (by exact under_start (faked S fake) _ fake (·, ()) rfl))
    refine .trans ?_ (congrArg (fun p => PMF.bind (fixed _ p) _) (serve_via ..)).symm
    refine run_eq Eq ?_ (fun _ _ _ _ => rfl) _ rfl
    rintro (x | e | a | p) s _ rfl F F' H
    exacts [(PMF.pure_bind ..).trans ((H _ _ _ rfl).trans (Eq.symm (by exact PMF.pure_bind ..))),
      (PMF.pure_bind ..).trans ((H _ _ _ rfl).trans (Eq.symm (by exact PMF.pure_bind ..))), a.elim,
      (PMF.pure_bind ..).trans ((H _ _ _ rfl).trans (Eq.symm (by exact PMF.pure_bind ..)))]
  · rintro (x | e | a | p) s m
    exacts [⟨call (Sum.inl x), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, (Bool.false_ne_true m).elim, a.elim,
      ⟨some <$> call (R := Two R (Two (fun _ : {e // e ∉ B} => S.Out) fun _ : B => S.Out)) (.inr (.inl p)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
  · rintro (x | e | a | p) s m
    exacts [⟨call (Sum.inl x), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, (Bool.false_ne_true m).elim, a.elim, p.elim]
theorem lowers : Lowers := fun Q Z α R V S E ν hE => by
  intro E'
  have bare {β γ τ : Type} {M : Type} {RM : M → Type} (st : Prog Q R (β × τ)) (h : (c : Q ⊕ M) → τ → Prog Q R (Two R RM c × τ))
      (h' : (c : (Q ⊕ Z) ⊕ M) → τ → Prog _ (Two R V) (Two (Two R V) RM c × τ)) (l : γ → τ → Prog Q R Prop)
      (p : β → Prog _ (Two (Two R RM) V) γ) (e₁ : ∀ x s, h' (.inl (.inl x)) s = left (h (.inl x) s))
      (e₂ : ∀ m s, h' (.inr m) s = left (h (.inr m) s)) (e₃ : ∀ z s, h' (.inl (.inr z)) s = (·, s) <$> right (call z)) :
      (st >>= fun y => (aside ν (p y.1)).serve h y.2 >>= fun r => l r.1 r.2) =
        aside ν (left st >>= fun y => (lowered (p y.1)).serve h' y.2 >>= fun r => left (l r.1 r.2)) := by
    rw [← bind_aside]
    refine congrArg _ (funext fun y => ?_)
    rw [aside_serve, aside_bind, lowered, serve_via]
    congr 3; funext c s
    rcases c with (x | m) | z
    exacts [(e₁ ..).symm.trans (serve_call ..).symm, (e₂ ..).symm.trans (serve_call ..).symm, (e₃ ..).symm.trans (serve_call ..).symm]
  refine ⟨fun win p => ?_, fun fake η p => ?_⟩
  · refine .trans (congrArg E.Pr ((bare _ S.host (besides S V).host win p (fun _ _ => rfl) ?_ fun _ _ => rfl).trans
      (congrArg (fun s => aside ν (s >>= _)) (via_map ..)))) (beside_pr ..).symm
    rintro (e | a | p) s <;> exact (via_map ..).symm
  rw [System.Sim.delta, System.Sim.delta]
  congr 2
  · refine .trans (congrArg E.Pr ((bare _ (silent S).bare.host (silent (besides S V)).bare.host (fun a _ => pure a) p (fun _ _ => rfl) ?_
      fun _ _ => rfl).trans (congrArg (fun s => aside ν (s >>= _)) (via_map ..)))) (beside_pr ..).symm
    rintro (e | a | p) s
    exacts [(via_map ..).symm, a.elim, p.elim]
  refine .trans ?_ (beside_pr ..).symm
  rw [game_run, game_run]
  refine congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_)
  have : ((faked S fake).under [] (faked S fake).start >>= fun y => (aside ν (p y.1)).serve (step (faked S fake) η) (y.2, []) >>=
      fun r => pure r.1) = aside ν (left ((faked S fake).under [] (faked S fake).start) >>= fun y =>
      (p y.1).serve (beneath V (step (faked S fake) η)) (y.2, []) >>= fun r => pure r.1) := by
    rw [← bind_aside]; exact congrArg _ (funext fun y => by rw [aside_serve, aside_bind]; rfl)
  erw [this]
  refine nested_tables (Z := Empty ⊕ S.Entry) (V := Two Nothing fun _ => S.Out) (Z₁' := Empty ⊕ S.Entry) (V₁' := Two Nothing fun _ => S.Out)
    (e := Sum.swap) (fun | .inl _ => id | .inr _ => id) Sum.swap_leftInverse.injective ?_ fun t => ?_
  · rintro (a | a)
    · rcases a with a | a; exacts [a.elim, PMF.map_id _]
    · exact PMF.map_id _
  refine (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine congrArg₂ PMF.bind ?_ (funext fun y => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm))
  · exact (fixed_left ..).trans ((under_start (faked S fake) _ fake (·, ()) rfl).trans
      (Eq.symm (by exact (under_start (faked (besides S V) (left fake)) _ (left fake) (·, ()) rfl).trans (congrArg _ (fixed_left ..)))))
  refine .trans ?_ (congrArg (fun p => PMF.bind (fixed _ p) _) (serve_via ..)).symm
  refine run_eq Eq ?_ (fun _ _ _ _ => rfl) _ rfl
  rintro ((x | e | a | p) | z) s _ rfl F F' H
  exacts [(PMF.pure_bind ..).trans ((H _ _ _ rfl).trans (Eq.symm (by exact PMF.pure_bind ..))),
    (PMF.pure_bind ..).trans ((H _ _ _ rfl).trans (Eq.symm (by exact PMF.pure_bind ..))), a.elim, p.elim,
    (PMF.pure_bind ..).trans ((H _ _ _ rfl).trans (Eq.symm (by exact PMF.pure_bind ..)))]
theorem unpinned : OneShot.Unpinned := fun Q Y R S Γ μ E G v₀ tries χ η ε A T j q d h => by
  intro B hE hε share c nd signs
  have a := OneShot.biased Q Y R S Γ μ E G v₀ tries χ η
  have := late _ _ Unit _ (OneShot.wide S Γ).toVerifier E μ T 1 χ (fun _ y => ∃ u ∈ y 0, u ∈ G) B ε j q d h hE hε share c
  linarith [a.1 B, a.2.1 A nd signs]
end Vrf.Qrom.Normal
