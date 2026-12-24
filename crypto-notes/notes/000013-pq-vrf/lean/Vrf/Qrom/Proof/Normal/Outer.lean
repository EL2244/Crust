import Vrf.Qrom.Proof.Normal.Nested
import Vrf.Qrom.Proof.Normal.Chosen
import Vrf.Qrom.Statement.Superposed
/-! # The games of part (a) on one layout of tables -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q J Y En α : Type} {R : Q → Type} {S : System Q R} (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y)
  (M : S.Sim) (η : S.Entry → PMF S.Out)

/-- The oracles, the tables of M and of values, H′ off the values, and the outputs. -/
abbrev Wide := Two (Two R (Two M.V fun _ : S.Entry => S.Out)) (Tables (J × S.Out) En Y)
abbrev Own := M.τ × List (S.Act × Bool)
def step (c : Q ⊕ S.Ask) (s : Own M) : M.Below (Two R S.Reply c × Own M) := (M.game η).host c s
/-- H′ meets the outputs at all values if b holds, and else at open ones. -/
def meet (k : S.Pub) (b : Bool) : (c : _) → Own M → Prog _ (Wide (J := J) (En := En) (Y := Y) M) (Above cell name (Y := Y) c × Own M)
  | .inl (.inl x), s => left (step M η (.inl x) s)
  | .inl (.inr z), s => (·, s) <$> (owner name k z.1).elim (call (Sum.inr (.inl z))) fun e =>
      if b ∨ System.Opened s.2 (cell e) then do
        if (← call (R := Wide (J := J) (En := En) (Y := Y) M) (.inl (.inr (.inr (cell e))))) = z.2 then call (Sum.inr (.inr e))
        else call (Sum.inr (.inl z))
      else call (Sum.inr (.inl z))
  | .inr (.output e), s => (·, s) <$> do
      if ← left (M.under s.2 (M.defined (cell e) s.1)) then some <$> call (Sum.inr (.inr e)) else pure none
  | .inr (.act a), s => left (step M η (.inr (.act a)) s)
  | .inr (.peek p), s => left (step M η (.inr (.peek p)) s)
variable (A : (hashed S Y cell name).Player Prop)
def rest (b : Bool) (y : S.Pub × M.τ) : M.Below Prop :=
  aside (fun _ => μ) ((A y.1).serve (meet cell name M η y.1 b) (y.2, []) >>= fun r => pure r.1)
def met (E : Env Q R) (b : Bool) : ℝ := E.Pr (aside (M.game η).ν (M.under [] M.start >>= rest cell name μ M η A b))

theorem real_values {E : Env Q R} (hE : Tabled E all) :
    (hashed S Y cell name).real (world E _ μ) A = S.real E ((toValues cell name μ).run A) := by
  rw [System.real, System.real, world_pr]
  refine congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_)
  change fixed g (aside _ (((fun y => (y.1, y)) <$> left S.start) >>= fun y => (A y.1).serve _ y.2 >>= fun r => pure r.1)) =
    fixed g (((fun y => (y.1, y)) <$> S.start) >>= fun y => ((toValues cell name μ).run A y.1).serve _ y.2 >>= fun r => pure r.1)
  rw [bind_map_left, bind_map_left, aside_left, fixed_seq, fixed_seq]
  refine congrArg _ (funext fun y => ?_)
  refine .trans ?_ (congrArg (fixed g) (layer_serve (toValues cell name μ) A y.1 y.1 rfl (fun _ _ => rfl) _ _)).symm
  refine aside_same (V := fun _ : J × S.Out => Y) fun t => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine run_eq (fun s s' => s.1 = y.1 ∧ s' = (y.1, s)) ?_ (fun _ _ _ _ => rfl) _ ⟨rfl, rfl⟩
  rintro c ⟨_, s⟩ _ ⟨rfl, rfl⟩ F F' H
  rcases c with (x | z) | e | a | p
  all_goals dsimp only [Law.nest, toValues, System.bare]
  all_goals simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]
  · exact H _ _ _ ⟨rfl, rfl⟩
  · exact H _ _ _ ⟨rfl, rfl⟩
  · refine congrArg _ (funext fun v => ?_); cases v <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id] <;> exact H _ _ _ ⟨rfl, rfl⟩
  · exact congrArg _ (funext fun v => H _ _ _ ⟨rfl, rfl⟩)
  · exact congrArg _ (funext fun v => H _ _ _ ⟨rfl, rfl⟩)
theorem game_run (B : S.Player Prop) : (M.game η).run B () =
    aside (M.game η).ν (M.under [] M.start >>= fun y => (B y.1).serve (step M η) (y.2, []) >>= fun r => pure r.1) :=
  congrArg _ (bind_map_left ..)
theorem random_met {E : Env Q R} (hE : Tabled E all) (shut : ∀ l c, ¬ S.opens l c) :
    E.Pr ((M.game η).run ((toRandom cell name μ).run A) ()) = met cell name μ M η A E false := by
  rw [game_run, met, ← beside_pr, ← beside_pr]
  refine congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq (tabled_beside hE _) fun g => ?_)
  refine (fixed_seq ..).trans (.trans (congrArg _ (funext fun y => ?_)) (fixed_seq ..).symm)
  refine (congrArg (fixed g) (layer_serve (toRandom cell name μ) A y.1 y.1 rfl (fun _ _ => rfl) _ _)).trans ?_
  refine aside_same (V := Tables (J × S.Out) En Y) fun t => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine run_eq (fun s s' => s = (y.1, s')) ?_ (fun _ _ _ _ => rfl) _ rfl
  rintro c _ s rfl F F' H
  rcases c with (x | z) | e | a | p
  all_goals dsimp only [Law.nest, toRandom, meet]
  all_goals simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]
  · exact congrArg _ (funext fun v => H _ _ _ rfl)
  · have this (c : S.Entry) : ¬ (false = true ∨ System.Opened s.2 c) := fun h => h.elim nofun fun ⟨_, _, u⟩ => shut _ _ u
    cases owner name y.1 z.1 <;> simp only [Option.elim_none, Option.elim_some, this, if_false] <;> ((try simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]); (repeat erw [PMF.pure_bind]); exact H _ _ _ rfl)
  · dsimp only [step, System.Sim.game]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]
    refine congrArg _ (funext fun v => ?_); cases v <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((try simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]); (repeat erw [PMF.pure_bind]); exact H _ _ _ rfl)
  · exact congrArg _ (funext fun v => H _ _ _ rfl)
  · exact congrArg _ (funext fun v => H _ _ _ rfl)
theorem values_met {E : Env Q R} (hE : Tabled E all) :
    |E.Pr ((M.game η).run ((toValues cell name μ).run A) ()) - met cell name μ M η A E true| ≤ clash name M E η := by
  have key (g) (y : S.Pub × M.τ) (inj : Injective (name y.1)) : fixed g (((toValues cell name μ).run A y.1).serve (step M η) (y.2, []) >>=
      fun r => pure r.1) = fixed g (rest cell name μ M η A true y) := by
    refine (congrArg (fixed g) (layer_serve (toValues cell name μ) A y.1 y.1 rfl (fun _ _ => rfl) _ _)).trans ?_
    refine aside_tables (V' := Tables (J × S.Out) En Y) (V := fun _ => Y) (ν' := fun _ => μ) (ν := fun _ => μ) (e := spot (owner name y.1) fun e => some (g (.inr (.inr (cell e))))) (fun _ => id)
      (spot_injective _ fun _ _ _ a b => (name_owner name a).symm.trans (name_owner name b)) (fun _ => PMF.map_id _)
      fun t => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
    refine run_eq (fun s s' => s = (y.1, s')) ?_ (fun _ _ _ _ => rfl) _ rfl
    rintro c _ s rfl F F' H
    rcases c with (x | z) | e | a | p
    all_goals dsimp only [Law.nest, toValues, meet]
    all_goals simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]
    · exact congrArg _ (funext fun v => H _ _ _ rfl)
    · simp only [spot]
      cases owner name y.1 z.1 <;> simp only [Option.elim_none, Option.elim_some, true_or, if_true] <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]
      · ((try simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]); (repeat erw [PMF.pure_bind]); exact H _ _ _ rfl)
      · rename_i e
        by_cases u : (show S.Out from g (.inr (.inr (cell e)))) = z.2
        · erw [if_pos (congrArg some u), if_pos u]; ((try simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]); (repeat erw [PMF.pure_bind]); exact H _ _ _ rfl)
        · erw [if_neg fun e => u (Option.some.inj e), if_neg u]; ((try simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]); (repeat erw [PMF.pure_bind]); exact H _ _ _ rfl)
    · dsimp only [step, System.Sim.game]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]
      refine congrArg _ (funext fun v => ?_); cases v <;> simp only [Bool.false_eq_true, if_false, if_true] <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]
      · ((try simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, fixed_call, serve_seq, serve_ite, fixed_seq, beneath, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, Math.join, outer_pure, fixed_inl, id]); (repeat erw [PMF.pure_bind]); exact H _ _ _ rfl)
      · erw [spot, owner_name name inj, Option.elim_some, if_pos rfl]; exact H _ _ _ rfl
    · exact congrArg _ (funext fun v => H _ _ _ rfl)
    · exact congrArg _ (funext fun v => H _ _ _ rfl)
  rw [game_run, met, clash, game_run, ← beside_pr, ← beside_pr, ← beside_pr, abs_sub_le_iff]
  constructor <;> refine sub_le_iff_le_add'.2 (pr_le_of (tabled_beside hE _) fun g => ?_) <;>
    erw [fixed_seq g (M.under [] M.start), fixed_seq g (M.under [] M.start), fixed_seq g (M.under [] M.start)]
  exacts [bad_bind _ fun y i => key g y (not_not.1 i), bad_bind _ fun y i => (key g y (not_not.1 i)).symm]
def inward : (c : Q ⊕ M.Z ⊕ S.Entry) → Prog _ (Two (Hash R (J × S.Out) Y) (Two (Two M.V fun _ : S.Entry => S.Out) fun _ : En => Y))
    (Two R (Two M.V fun _ => S.Out) c) | .inl x => call (Sum.inl (Sum.inl x)) | .inr z => call (Sum.inr (Sum.inl z))
theorem lift_eq (l) (p : S.Reads M.V α) (l') :
    (simulator (Y := Y) cell name M η).under l' (lift cell name M l p) = (M.under l p).via (inward M) := by
  refine (via_via ..).trans ((via_via ..).trans (congrArg (Prog.via · (M.under l p)) (funext ?_)))
  rintro (x | z) <;> rfl
theorem under_map {T : System Q R} (M : T.Sim) {β} (l) (f : α → β) (p) : M.under l (f <$> p) = f <$> M.under l p := via_map ..
theorem fixed_meet (G : (c : _) → Wide (J := J) (En := En) (Y := Y) M c) (k b z s) :
    fixed G (meet cell name M η k b (.inl (.inr z)) s) = .pure ((owner name k z.1).elim (G (.inr (.inl z))) fun e =>
      if (b ∨ System.Opened s.2 (cell e)) ∧ (show S.Out from G (.inl (.inr (.inr (cell e))))) = z.2 then G (.inr (.inr e))
      else G (.inr (.inl z)), s) := by
  refine (fixed_map ..).trans (.trans (congrArg _ ?_) (PMF.pure_map ..))
  cases owner name k z.1 with
  | none => rfl
  | some e =>
    simp only [Option.elim_some]
    by_cases u : b ∨ System.Opened s.2 (cell e)
    · rw [if_pos u]
      change fixed G (if (show S.Out from G (.inl (.inr (.inr (cell e))))) = z.2 then _ else _) = _
      by_cases w : (show S.Out from G (.inl (.inr (.inr (cell e))))) = z.2
      · rw [if_pos w, if_pos ⟨u, w⟩]; rfl
      · rw [if_neg w, if_neg fun h => w h.2]; rfl
    · rw [if_neg u, if_neg fun h => u h.1]; rfl
theorem fixed_matched (G : (c : _) → Two (Hash R (J × S.Out) Y) (Two (Two M.V fun _ => S.Out) fun _ : En => Y) c) (k z) (l : List (S.Act × Bool)) :
    fixed G ((simulator cell name M η).under l (matched cell name
      (fun c => some <$> left (right (right (call (R := fun _ => S.Out) c)))) k z)) =
    .pure ((owner name k z.1).elim (G (.inl (.inr z))) fun e =>
      if System.Opened l (cell e) ∧ (show S.Out from G (.inr (.inl (.inr (cell e))))) = z.2 then G (.inr (.inr e))
      else G (.inl (.inr z))) := by
  unfold matched
  cases owner name k z.1 with
  | none => rfl
  | some e =>
    simp only [Option.elim_some]
    refine (congrArg _ (via_bind ..)).trans ((fixed_seq ..).trans ?_)
    by_cases u : System.Opened l (cell e)
    · have : fixed G ((simulator cell name M η).under l (right (call (R := fun _ => Option Y) e))) = .pure (some (G (.inr (.inr e)))) :=
        congrArg (fun p => fixed G (p >>= pure)) (if_pos u)
      refine (congrArg (PMF.bind · _) this).trans ((PMF.pure_bind ..).trans ?_)
      change fixed G ((simulator cell name M η).under l (if some (show S.Out from G (.inr (.inl (.inr (cell e))))) = some z.2 then _ else _)) = _
      by_cases w : (show S.Out from G (.inr (.inl (.inr (cell e))))) = z.2
      · rw [if_pos (congrArg some w), if_pos ⟨u, w⟩]; rfl
      · rw [if_neg fun h => w (Option.some.inj h), if_neg fun h => w h.2]; rfl
    · have : fixed G ((simulator cell name M η).under l (right (call (R := fun _ => Option Y) e))) = .pure none :=
        congrArg (fun p => fixed G (p >>= pure)) (if_neg u)
      rw [if_neg fun h => u h.1]
      exact (congrArg (PMF.bind · _) this).trans (PMF.pure_bind ..)
section Step
variable {G : (c : _) → Two (Hash R (J × S.Out) Y) (Two (Two M.V fun _ => S.Out) fun _ : En => Y) c}
  {G' : (c : _) → Wide (J := J) (En := En) (Y := Y) M c} (h₀ : ∀ x, G (.inl (.inl x)) = G' (.inl (.inl x)))
  (h₁ : ∀ z, G (.inl (.inr z)) = G' (.inr (.inl z))) (h₂ : ∀ z, G (.inr (.inl z)) = G' (.inl (.inr z)))
  (h₃ : ∀ e, G (.inr (.inr e)) = G' (.inr (.inr e)))
include h₀ h₂ in
theorem fixed_lift (l l') (p : S.Reads M.V α) : fixed G ((simulator cell name M η).under l' (lift cell name M l p)) =
    fixed G' (left (M.under l p)) :=
  (congrArg _ (lift_eq ..)).trans ((fixed_via _ _ _ (by rintro (a | a); exacts [congrArg _ (h₀ a), congrArg _ (h₂ a)]) _).trans
    (fixed_left ..).symm)
include h₀ h₂ in
theorem fixed_lift_map {β} (f : α → β) (l l') (p : S.Reads M.V α) :
    fixed G ((simulator cell name M η).under l' (f <$> lift cell name M l p)) = (fixed G' (left (M.under l p))).map f :=
  (congrArg _ (under_map ..)).trans ((fixed_map ..).trans (congrArg _ (fixed_lift cell name M η h₀ h₂ ..)))
include h₀ h₁ h₂ h₃ in
theorem sim_step (k : S.Pub) (s : Own M) (c) : fixed G (step (simulator cell name M η) (fun _ => μ) c ((k, s.1, s.2), s.2)) =
    (fixed G' (meet cell name M η k false c s)).map fun r => (r.1, (k, r.2.1, r.2.2), r.2.2) := by
  have lm {α β} (f : α → β) (p : M.Below α) : (left (f <$> p) : Prog _ (Wide (J := J) (En := En) (Y := Y) M) β) = f <$> left p := via_map ..
  rcases c with (x | z) | e | a | p
  · refine (fixed_map ..).trans ((congrArg _ (fixed_lift_map cell name M η h₀ h₂ ..)).trans (.trans ?_
      (congrArg _ ((congrArg _ (lm ..)).trans (fixed_map ..))).symm))
    exact (PMF.map_comp ..).trans (Eq.symm (by exact PMF.map_comp ..))
  · rw [fixed_meet, PMF.pure_map]
    have := (congrArg (fixed G) (under_map (simulator cell name M η) s.2 (·, (k, s.1, s.2)) _)).trans ((fixed_map ..).trans
      (congrArg _ (fixed_matched cell name M η G k z s.2)))
    refine (fixed_map ..).trans ((congrArg _ this).trans ?_)
    simp only [PMF.pure_map, h₁, h₂, h₃, Bool.false_eq_true, false_or]
    exact PMF.pure_map ..
  · refine (fixed_seq ..).trans (.trans ?_ (congrArg _ ((fixed_map ..).trans (congrArg _ (fixed_seq ..)))).symm)
    rw [PMF.map_comp, PMF.map_bind]
    refine congrArg₂ _ (fixed_lift cell name M η h₀ h₂ ..) (funext fun v => ?_)
    cases v
    · exact Eq.symm (by exact PMF.pure_map ..)
    · exact (congrArg (fun y => PMF.pure (some y, (k, s.1, s.2), s.2)) (h₃ e)).trans (Eq.symm (by exact PMF.pure_map ..))
  · refine (fixed_seq ..).trans (.trans ?_ (congrArg _ ((congrArg _ (via_bind ..)).trans (fixed_seq ..))).symm)
    refine (congrArg (PMF.bind · _) (fixed_lift_map cell name M η h₀ h₂ ..)).trans ((PMF.bind_map ..).trans
      (.trans (congrArg _ (funext fun v => ?_)) (PMF.map_bind ..).symm))
    refine (fixed_seq ..).trans (.trans ?_ (congrArg _ ((congrArg _ (via_bind ..)).trans (fixed_seq ..))).symm)
    exact (congrArg (PMF.bind · _) (fixed_lift_map cell name M η h₀ h₂ ..)).trans ((PMF.bind_map ..).trans
      (.trans (congrArg _ (funext fun v => Eq.symm (by exact PMF.pure_map ..))) (PMF.map_bind ..).symm))
  · refine (fixed_map ..).trans ((congrArg _ (fixed_lift cell name M η h₀ h₂ ..)).trans (.trans ?_
      (congrArg _ ((congrArg _ (lm ..)).trans (fixed_map ..))).symm))
    exact Eq.symm (by exact PMF.map_comp ..)
end Step
theorem ideal_met {E : Env Q R} (hE : Tabled E all) :
    (world E _ μ).Pr (((simulator cell name M η).game fun _ => μ).run A ()) = met cell name μ M η A E false := by
  rw [world_pr, met, game_run]
  refine congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_)
  have : M.under [] M.start >>= rest cell name μ M η A false = aside (fun _ => μ) (left (M.under [] M.start) >>= _) := bind_aside ..
  erw [this]
  refine nested_tables (Z₁ := (M.Z ⊕ S.Entry) ⊕ En) (V₁ := Two (Two M.V fun _ => S.Out) fun _ => Y) (Z' := M.Z ⊕ S.Entry)
    (V' := Two M.V fun _ => S.Out) (V₁' := Tables (J × S.Out) En Y) (e := fun | .inl z => .inr (.inl z) | .inr (.inl z) => .inl z | .inr (.inr e) => .inr (.inr e))
    (fun | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id) ?_ ?_ fun t => ?_
  · rintro (a | a | a) (b | b | b) e <;> simp_all
  · rintro (a | a | a) <;> exact PMF.map_id _
  refine (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine (congrArg (PMF.bind · _) (fixed_lift_map cell name M η (fun _ => rfl) (fun _ => rfl) ..)).trans ((PMF.bind_map ..).trans
    (congrArg _ (funext fun y => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm))))
  refine run_eq (fun s s' => s = ((y.1, s'.1, s'.2), s'.2)) ?_ (fun _ _ _ _ => rfl) _ rfl
  rintro c _ s rfl F F' H
  exact (congrArg (PMF.bind · F) (sim_step cell name μ M η (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ..)).trans
    ((PMF.bind_map ..).trans (congrArg _ (funext fun v => H _ _ _ rfl)))
end Vrf.Qrom.Normal
