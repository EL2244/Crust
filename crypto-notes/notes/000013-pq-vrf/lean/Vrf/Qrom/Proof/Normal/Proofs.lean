import Vrf.Qrom.Proof.Normal.Outer
import Vrf.Qrom.Statement.Joined
/-! # A simulator of acts on a simulator of values -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {S : System Q R} (P : Prover S) (M : (quiet S).Sim) (η : S.Entry → PMF S.Out)
namespace Prover
/-! ## The parts of Prover.layer and Prover.on, by name -/
abbrev Asking := Prog ((Q ⊕ (quiet S).Ask) ⊕ P.Z) (Two (Two R (quiet S).Reply) P.V)
def ask (c : (quiet S).Ask) : P.Asking ((quiet S).Reply c) := left (right (call c))
def tool : (c : (Q ⊕ S.Peek) ⊕ P.Z) → P.Asking (Two (Two R S.Seen) P.V c)
  | .inl (.inl x) => left (left (call x)) | .inl (.inr p) => P.ask (.peek p) | .inr z => right (call z)
def tell (l : List (S.Act × Bool)) : (c : ((Q ⊕ S.Peek) ⊕ P.Z) ⊕ S.Entry) →
    P.Asking (Two (Two (Two R S.Seen) P.V) (fun _ => Option S.Out) c)
  | .inl c => P.tool c | .inr e => if System.Opened l e then P.ask (.output e) else pure none
def raised (p : (quiet S).Reads M.V β) : S.Reads (Two M.V P.V) β := p.via fun
  | .inl (.inl x) => left (left (call x)) | .inl (.inr z) => left (right (left (call z))) | .inr _ => pure none
def toolOn : (c : (Q ⊕ S.Peek) ⊕ P.Z) → M.τ → S.Reads (Two M.V P.V) (Two (Two R S.Seen) P.V c × M.τ)
  | .inl (.inl x), t => P.raised M (M.oracle x t) | .inl (.inr p), t => (·, t) <$> P.raised M (M.peek p t)
  | .inr z, t => (·, t) <$> left (right (right (call z)))
def tellOn : (c : ((Q ⊕ S.Peek) ⊕ P.Z) ⊕ S.Entry) → M.τ →
    S.Reads (Two M.V P.V) (Two (Two (Two R S.Seen) P.V) (fun _ => Option S.Out) c × M.τ)
  | .inl c, t => P.toolOn M c t
  | .inr e, t => do
    (← right (call (R := fun _ => Option S.Out) e)).elim (pure (none, t)) fun v =>
      (fun b => (if b then some v else none, t)) <$> P.raised M (M.defined e t)
/-- Code of P on M after the acts l, and the calls below M among those below it. -/
abbrev Under := Prog (Q ⊕ (M.Z ⊕ P.Z) ⊕ S.Entry) (Two R (Two (Two M.V P.V) fun _ => S.Out))
def down (l : List (S.Act × Bool)) (p : S.Reads (Two M.V P.V) β) : P.Under M β := (P.on M).under l p
theorem down_bind (l) (p : S.Reads (Two M.V P.V) α) (f : α → S.Reads (Two M.V P.V) β) :
    P.down M l (p >>= f) = P.down M l p >>= fun a => P.down M l (f a) := via_bind ..
theorem down_map (l) (f : α → β) (p) : P.down M l (f <$> p) = f <$> P.down M l p := via_map ..
def into : (c : Q ⊕ M.Z ⊕ S.Entry) → P.Under M (Two R (Two M.V fun _ => S.Out) c)
  | .inl x => call (Sum.inl x) | .inr (.inl z) => call (Sum.inr (Sum.inl (Sum.inl z))) | .inr (.inr e) => call (Sum.inr (Sum.inr e))
theorem down_raised (l l') (p : (quiet S).Reads M.V β) : P.down M l (P.raised M p) = (M.under l' p).via (P.into M) := by
  refine (via_via ..).trans (.trans (congrArg (Prog.via · p) (funext ?_)) (via_via ..).symm)
  rintro ((x | z) | e)
  iterate 2 rfl
  dsimp only; rw [if_neg fun ⟨_, _, u⟩ => u]; rfl

/-! ## One law -/
/-- The ideal game of M, which passes P's tables on. -/
abbrev below := beneath P.V (step M η)
section Law
variable {G : (c : _) → Two R (Two (Two M.V P.V) fun _ : S.Entry => S.Out) c}
  {G' : (c : _) → Two (Two R (Two M.V fun _ : S.Entry => S.Out)) P.V c}
  (h : (∀ x, G (.inl x) = G' (.inl (.inl x))) ∧ (∀ z, G (.inr (.inl (.inl z))) = G' (.inl (.inr (.inl z)))) ∧
    (∀ z, G (.inr (.inl (.inr z))) = G' (.inr z)) ∧ ∀ e, G (.inr (.inr e)) = G' (.inl (.inr (.inr e))))
variable (G G') in
/-- Code of the layer, served by the ideal game of M, acts as code of the joined simulator after the acts l. -/
def Match (l : List (S.Act × Bool)) (a : P.Asking β) (b : M.τ → S.Reads (Two M.V P.V) (β × M.τ)) : Prop :=
  ∀ t, fixed G' (a.serve (P.below M η) (t, [])) = (fixed G (P.down M l (b t))).map fun r => (r.1, r.2, [])
theorem Match.code {C : Type} {RC : C → Type} {l f k} (u : ∀ c : C, Match (β := RC c) P M η G G' l (f c) (k c)) (p : Prog C RC β) :
    Match P M η G G' l (p.via f) (p.serve k) := by
  induction p with
  | ret a => exact fun t => Eq.symm (by exact PMF.pure_map ..)
  | draw d c ih => exact fun t => (congrArg d.bind (funext fun b => ih b t)).trans (PMF.map_bind ..).symm
  | ask x c ih =>
    refine fun t => (congrArg _ (serve_seq ..)).trans ((fixed_seq ..).trans (.trans ?_ (congrArg _ ((congrArg _ (down_bind ..)).trans (fixed_seq ..))).symm))
    rw [u x t, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
include h
theorem fixed_raised (l) (p : (quiet S).Reads M.V β) : fixed G (P.down M l (P.raised M p)) = fixed G' (left (M.under [] p)) :=
  (congrArg _ (down_raised P M l [] p)).trans ((fixed_via _ _ _ (by
    rintro (a | a | a); exacts [congrArg _ (h.1 a), congrArg _ (h.2.1 a), congrArg _ (h.2.2.2 a)]) _).trans (fixed_left ..).symm)
theorem match_tool (l c) : Match P M η G G' l (P.tool c) (P.toolOn M c) := fun t => by
  rcases c with (x | p) | z
  · refine (congrArg _ (serve_call ..)).trans (.trans ?_ (congrArg _ (fixed_raised P M h ..)).symm)
    exact (congrArg _ (via_map ..)).trans (fixed_map ..)
  · rw [toolOn, down_map, fixed_map, fixed_raised P M h, PMF.map_comp]
    exact (congrArg _ ((serve_call ..).trans (via_map ..))).trans (fixed_map ..)
  · exact (congrArg (fun v => PMF.pure (v, t, [])) (h.2.2.1 z).symm).trans (Eq.symm (by exact PMF.pure_map ..))
theorem fixed_output (l e t) : fixed G' ((P.ask (.output e)).serve (P.below M η) (t, [])) =
    (fixed G (P.down M l (P.raised M (M.defined e t)))).map fun b => (if b then some (G (.inr (.inr e))) else none, t, []) := by
  rw [fixed_raised P M h, h.2.2.2]
  refine (congrArg _ ((serve_call ..).trans (via_bind ..))).trans ((fixed_seq ..).trans (congrArg _ (funext fun b => ?_)))
  cases b <;> rfl
theorem match_tell (l c) : Match P M η G G' l (P.tell l c) (P.tellOn M c) := fun t => by
  rcases c with c | e
  · exact match_tool P M η h l c t
  rw [tellOn, down_bind, fixed_seq]
  by_cases o : System.Opened l e
  · have : fixed G (P.down M l (right (call (R := fun _ => Option S.Out) e))) = .pure (some (G (.inr (.inr e)))) :=
      congrArg (fun p => fixed G (p >>= pure)) (if_pos o)
    rw [tell, if_pos o, fixed_output P M η h l, this, PMF.pure_bind, Option.elim_some, down_map, fixed_map, PMF.map_comp]; rfl
  · have : fixed G (P.down M l (right (call (R := fun _ => Option S.Out) e))) = .pure none :=
      congrArg (fun p => fixed G (p >>= pure)) (if_neg o)
    rw [tell, if_neg o, this, PMF.pure_bind]
    exact Eq.symm (by exact PMF.pure_map ..)
theorem joined_step (c) (s : P.τ) (t : M.τ) (l) : fixed G' (Law.nest P.layer.host (P.below M η) c ((s, l), t, [])) =
    (fixed G (step (P.on M) η c ((s, t), l))).map fun r => (r.1, (r.2.1.1, r.2.2), r.2.1.2, []) := by
  rcases c with x | e | a | p
  · change fixed G' (_ <$> (_ <$> (P.oracle x s).via P.tool).serve _ _) =
      (fixed G (_ <$> P.down M l (_ <$> (P.oracle x s).serve (P.toolOn M) t))).map _
    erw [serve_map, fixed_map, fixed_map, Match.code P M η (match_tool P M η h l), down_map, fixed_map, fixed_map]
    simp only [PMF.map_comp]; erw [PMF.map_comp, PMF.map_comp]; rfl
  · change fixed G' (_ <$> (_ <$> P.ask (.output e)).serve _ _) = (fixed G (P.down M l (P.raised M (M.defined e t)) >>= _)).map _
    erw [serve_map, fixed_map, fixed_map, fixed_output P M η h l, fixed_seq]
    refine (congrArg _ (PMF.map_comp ..)).trans ((PMF.map_comp ..).trans (.trans (congrArg (PMF.bind _) (funext fun b => ?_)) (PMF.map_bind ..).symm))
    cases b <;> exact Eq.symm (by exact PMF.pure_map ..)
  · change fixed G' (_ <$> ((P.agrees a s).via (P.tell l) >>= fun b : Bool × P.τ => (P.act a b.1 b.2).via (P.tell ((a, b.1) :: l)) >>= _).serve _ _) =
      (fixed G (P.down M l (_ <$> (P.agrees a s).serve (P.tellOn M) t) >>= fun b : Bool × P.τ × M.τ =>
        P.down M ((a, b.1) :: l) (_ <$> (P.act a b.1 b.2.1).serve (P.tellOn M) b.2.2) >>= _)).map _
    erw [serve_seq, fixed_map, fixed_seq, Match.code P M η (match_tell P M η h l), down_map, bind_map_left, fixed_seq, PMF.bind_map,
      PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun b => ?_)
    erw [comp_apply, serve_seq, fixed_seq, Match.code P M η (match_tell P M η h _), down_map, bind_map_left, fixed_seq, PMF.bind_map,
      PMF.map_bind, PMF.map_bind]
    exact congrArg _ (funext fun r => (PMF.pure_map ..).trans (Eq.symm (by exact PMF.pure_map ..)))
  · change fixed G' (_ <$> (_ <$> P.tool (.inl (.inr p))).serve _ _) = (fixed G (_ <$> P.down M l (P.raised M (M.peek p t)))).map _
    erw [serve_map, fixed_map, fixed_map, match_tool P M η h l, toolOn, down_map, fixed_map, fixed_map]
    simp only [PMF.map_comp]; erw [PMF.map_comp]; rfl
end Law
theorem ideal_joined (g) (A : S.Player Prop) : fixed g (((P.on M).game η).run A ()) = fixed g ((M.game η).run (P.layer.run A) ()) := by
  have e (y : S.Pub × M.τ) : ((P.layer.run A y.1).serve (step M η) (y.2, []) >>= fun r => pure r.1) = aside P.ν
      ((P.layer.first y.1).serve (P.below M η) (y.2, []) >>= fun u =>
        (A u.1.1).serve (Law.nest P.layer.host (P.below M η)) (u.1.2, u.2) >>= fun r => pure r.1) := by
    rw [Layer.run]
    refine (congrArg (· >>= _) (aside_serve ..)).trans ((aside_bind ..).trans (congrArg _ ?_))
    rw [serve_seq, LawfulMonad.bind_assoc]
    exact bind_congr fun u => serve_nest ..
  rw [game_run, game_run]
  erw [funext e, bind_aside]
  refine .trans ?_ (((Prog.Same.of_alike (Quantum.aside_joint _ _ _)).fixed_eq g).trans (congrArg (fun p => fixed g (aside _ p)) (thru_eq ..))).symm
  refine aside_tables (Z := (M.Z ⊕ P.Z) ⊕ S.Entry) (V := Two (Two M.V P.V) fun _ => S.Out) (Z' := (M.Z ⊕ S.Entry) ⊕ P.Z)
    (V' := Two (Two M.V fun _ => S.Out) P.V) (e := fun | .inl (.inl z) => .inl (.inl z) | .inl (.inr z) => .inr z | .inr e => .inl (.inr e))
    (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) ?_ ?_ fun t => ?_
  · rintro ((a | a) | a) ((b | b) | b) e <;> simp_all
  · rintro ((a | a) | a) <;> exact PMF.map_id _
  refine .trans ?_ (fixed_via _ _ (Math.join (Math.join g fun z => t (.inl z)) fun z => t (.inr z)) (by rintro ((a | a) | a) <;> rfl) _).symm
  generalize hG : Math.join g _ = G
  generalize hG' : Math.join (Math.join g fun z => t (.inl z)) _ = G'
  have h : (∀ x, G (.inl x) = G' (.inl (.inl x))) ∧ (∀ z, G (.inr (.inl (.inl z))) = G' (.inl (.inr (.inl z)))) ∧
      (∀ z, G (.inr (.inl (.inr z))) = G' (.inr z)) ∧ ∀ e, G (.inr (.inr e)) = G' (.inl (.inr (.inr e))) := by
    subst hG hG'; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  change fixed G (P.down M [] (P.raised M M.start >>= fun y => (y.1, ·) <$> (P.start y.1).serve (P.toolOn M) y.2) >>= _) = _
  refine (congrArg _ ((congrArg (· >>= _) (down_bind ..)).trans (LawfulMonad.bind_assoc ..))).trans ((fixed_seq ..).trans
    (.trans (congrArg₂ _ (fixed_raised P M h ..) (funext fun y => ?_)) (fixed_seq ..).symm))
  change _ = fixed G' ((_ <$> (P.start y.1).via P.tool).serve _ _ >>= _)
  erw [down_map, bind_map_left, serve_map, bind_map_left, fixed_seq, fixed_seq, Match.code P M η (match_tool P M η h []), PMF.bind_map]
  refine congrArg _ (funext fun u => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm))
  refine run_eq (fun s s' => s' = ((s.1.1, s.2), s.1.2, [])) ?_ (fun _ _ _ _ => rfl) _ rfl
  rintro c ⟨⟨s, t⟩, l⟩ _ rfl F F' H
  exact (congrArg _ (funext fun v => H _ _ _ rfl)).trans ((PMF.bind_map ..).symm.trans (congrArg (PMF.bind · F') (joined_step P M η h c s t l).symm))

/-! ## Counts -/
theorem plain_marks {G : Type} {RG : G → Type} {o} {f : (x : Q) → Prog G RG (R x)} (v : ∀ x, Law.Plain o (f x) 1) {p : Prog Q R α} {k}
    (u : Law.Plain all p k) : Law.Plain o (p.via f) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw => exact u.elim
  | ask x c ih => exact ((v x).bind fun r => ih r (u.2.2 r)).mono (by have := u.2.1; omega)
theorem layer_pointwise {k} (u : ∀ x t, Law.Plain all (P.oracle x t) k) :
    Law.Pointwise S.mark (Sum.elim (quiet S).mark all) (max k 1) P.layer.host := by
  have one (c) : Law.Plain (Sum.elim (quiet S).mark all) (P.tool c) 1 := by rcases c with (x | p) | z <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  rintro (x | e | a | p) s hc
  exacts [⟨_, (plain_marks one (u x s.1)).mono (le_max_left ..), rfl⟩, (nomatch hc), (nomatch hc), ⟨_, (one (.inl (.inr p))).mono (le_max_right ..), rfl⟩]
theorem tools_still {k} (still : M.Still η k) (l) : Law.Pointwise all all (max k 1) fun c t => P.down M l (P.toolOn M c t) := by
  have into {β : Type} {f : M.Below β} (u : Law.Plain all f k) : Law.Plain all (f.via (P.into M)) (max k 1) :=
    (plain_marks (by rintro (a | a | a) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) u).mono (le_max_left ..)
  rintro ((x | p) | z) t -
  · obtain ⟨f, u, e⟩ := still (.inl x) (t, []) rfl
    refine ⟨_, into u, (down_raised P M l [] _).trans (.trans (congrArg _ ?_) (via_map ..))⟩
    have := congrArg ((fun r => (r.1, r.2.1)) <$> ·) e
    exact .trans (Eq.symm (by exact (Functor.map_map ..).trans (id_map _))) (this.trans (Functor.map_map ..))
  · obtain ⟨f, u, e⟩ := still (.inr (.peek p)) (t, []) rfl
    refine ⟨_, into u, (down_map ..).trans (congrArg _ ((down_raised P M l [] _).trans (congrArg _ ?_)))⟩
    have := congrArg (Prod.fst <$> ·) e
    exact .trans (Eq.symm (by exact (Functor.map_map ..).trans (id_map _))) (this.trans ((Functor.map_map ..).trans (id_map _)))
  · exact ⟨call (R := Two R (Two (Two M.V P.V) fun _ => S.Out)) (.inr (.inl (.inr z))),
      And.intro rfl ⟨lt_max_of_lt_right one_pos, fun _ => trivial⟩, rfl⟩
theorem on_still {k k'} (u : ∀ x t, Law.Plain all (P.oracle x t) k) (still : M.Still η k') : (P.on M).Still η (max k 1 * max k' 1) := by
  rintro (x | e | a | p) ⟨⟨s, t⟩, l⟩ hc
  · obtain ⟨f, v, e⟩ := (u x s).serve (tools_still P M η still l) t
    refine ⟨f, v.mono (Nat.mul_le_mul_right _ (le_max_left ..)), ?_⟩
    have : P.down M l ((P.oracle x s).serve (P.toolOn M) t) = (·, t) <$> f := (via_serve ..).trans e
    change _ <$> P.down M l (_ <$> (P.oracle x s).serve (P.toolOn M) t) = _
    erw [down_map, this]
    exact (congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..)
  · cases hc
  · cases hc
  · obtain ⟨f, v, e⟩ := tools_still P M η still l (.inl (.inr p)) t rfl
    refine ⟨f, v.mono (Nat.le_mul_of_pos_left _ (lt_max_of_lt_right one_pos)), ?_⟩
    have := congrArg ((fun r => (r.1, (s, t), l)) <$> ·) ((down_map ..).symm.trans e)
    exact (Functor.map_map ..).symm.trans (this.trans (Functor.map_map ..))
end Prover
theorem proofs : Proofs := fun Q R S P M η k k' => by
  refine ⟨fun E A hE => ?_, fun u => ⟨P.layer_pointwise u, P.on_still M η u⟩, fun T U E N μ A => ?_⟩
  · rw [System.Sim.delta, System.Sim.delta, Env.Pr, mix_eq hE fun g => P.ideal_joined M η g A]
    exact abs_sub_le ..
  · rfl
end Vrf.Qrom.Normal
