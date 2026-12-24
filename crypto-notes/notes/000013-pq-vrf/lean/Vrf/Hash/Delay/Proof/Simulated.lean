import Vrf.Hash.Delay.Proof.Owner
import Vrf.Hash.Delay.Proof.Hide
import Quantum.Textbook.Proof.Basic
import Common.OracleGames.Proof.Move
/-! # The real game and the simulator's game are those of the family -/
noncomputable section
namespace Vrf.Hash.Delay
open Classical Common Quantum Quantum.Textbook Function Vrf.Core Family
variable {X ι Y α : Type} {S : System X fun _ => Y} {Λ : Layout S ι} [Fintype ι] [Fintype Y] [Nonempty Y] {ε δ : ℝ}

theorem real_from (fit : Λ.Fits) {g s v} (sol : Λ.F.Solves g s v) (p : Prog _ (Two (fun _ : X => Y) S.Reply) α) {l T} (t : Λ.Tracks l T) :
    (fixed g (p.serve S.bare.host (Λ.pub v, Λ.state v l))).map Prod.fst =
      (fixed g ((p.serve Λ.host l).serve (Λ.F.answer v) T)).map (·.1.1) := by
  induction p generalizing l T with
  | ret a => simp only [Prog.serve, fixed, PMF.pure_map]
  | draw p k ih => exact (PMF.map_bind ..).trans ((congrArg _ (funext fun b => ih b t)).trans (PMF.map_bind ..).symm)
  | ask c k ih =>
    simp only [Prog.serve, Law.serve_bind]
    rcases c with x | e | a | p
    · exact ih _ t
    · refine (congrArg _ ((congrArg _ (Law.map_bind ..)).trans (Hop.fixed_bind ..))).trans ?_
      rw [fit.output g s v l e sol, PMF.pure_bind, Layout.host]
      split_ifs <;> exact ih _ t
    · obtain ⟨T', x, y⟩ := serve_act fit (h := Λ.F.answer v) (v := v) (fun _ _ => rfl) t a
      refine (congrArg _ ((congrArg _ (Law.map_bind ..)).trans (Hop.fixed_bind ..))).trans ?_
      rw [fit.act g s v l a sol, PMF.pure_bind, x]
      exact ih _ y
    · exact (Λ.blind.false p).elim
theorem real_eq (ok : Λ.F.Ok ε δ) (fit : Λ.Fits) (A : S.Player Prop) :
    S.real (.random fun _ => unif Y) A = pr (Λ.F.real (Λ.code.run A ())) (·.1) := by
  rw [System.real, Env.Pr, Env.law_random, pr_true', ← show _ = pr _ (fun r : End ι Y Prop => r.1) from pr_map _ Prod.fst id,
    ← ties _ _ _ _ Λ.F ε δ ok _ _ (S.bare.run A ()) _ (solves_foldAt ok) fun g => ?_]
  · rfl
  refine (Hop.fixed_bind ..).trans ?_
  rw [show fixed g (S.bare.first ()) = _ from Hop.fixed_map g (fun y : S.Pub × S.σ => (y.1, y)) S.start,
    fit.start g _ (solves_foldAt ok g), PMF.map_comp]
  refine (PMF.bind_map ..).trans ?_
  refine congrArg _ (funext fun s => ?_)
  obtain ⟨T, t, e⟩ := serve_run fit (h := Λ.F.answer (Λ.F.foldAt g Λ.F.order s)) fun _ _ => rfl
  rw [← fixed_answer _ g _ _ ∅, e, Hop.fixed_map, PMF.map_comp]
  exact (Hop.fixed_map ..).trans (real_from fit (solves_foldAt ok g s) _ t)

variable [Fintype S.Out] [Nonempty S.Out]
abbrev Below (_Λ : Layout S ι) : X ⊕ X ⊕ S.Entry → Type := Two (fun _ => Y) (Two (fun _ => Y) fun _ => S.Out)
def back (Λ : Layout S ι) : (z : X ⊕ S.Entry) → Below Λ (.inr z) → Y | .inl _ => id | .inr _ => Λ.out.symm
def down (Λ : Layout S ι) (z : X ⊕ S.Entry) : Prog _ (Below Λ) Y := back Λ z <$> call (R := Below Λ) (.inr z)
omit [Fintype S.Out] [Nonempty S.Out] in
theorem under_read (fit : Λ.Fits) (w l x) : Λ.sim.under l (Λ.sim.oracle x (w, l)) =
    (·, w, l) <$> (Λ.F.read w (Λ.shown l) x).via (down Λ) := by
  simp only [Layout.sim, Family.read]
  split
  · rename_i c
    have sp := c.choose_spec
    generalize c.choose = n at sp
    cases n with
    | inl i => rfl
    | inr k =>
      refine (congrArg (Prog.bind · _) (if_pos (fit.opens l k sp.2.1))).trans ?_
      rfl
  · rfl
theorem ideal_from (ok : Λ.F.Ok ε δ) (fit : Λ.Fits) (w) (p : Prog _ (Two (fun _ : X => Y) S.Reply) α) {l T} (t : Λ.Tracks l T) :
    Prod.fst <$> p.serve (Λ.sim.game fun _ => unif S.Out).host ((w, l), l) =
      (·.1.1) <$> ((p.serve Λ.host l).serve (Λ.F.delayed w) T).via (down Λ) := by
  induction p generalizing l T with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b t)
  | ask c k ih =>
    simp only [Prog.serve, Law.serve_bind]
    rw [← bind_eq, ← bind_eq, Hop.via_bind]
    refine (_root_.map_bind ..).trans (Eq.trans ?_ (_root_.map_bind ..).symm)
    rcases c with x | e | a | p
    · have : (Λ.host (.inl x) l).serve (Λ.F.delayed w) T = (fun y => ((y, l), T)) <$> Λ.F.read w T x := Law.map_bind ..
      have that : (Λ.sim.game fun _ => unif S.Out).host (.inl x) ((w, l), l) =
          (fun y => (y, (w, l), l)) <$> (Λ.F.read w (Λ.shown l) x).via (down Λ) :=
        (congrArg (_ <$> ·) (under_read fit w l x)).trans (Law.map_bind ..)
      rw [this, Hop.via_map, Λ.F.read_congr ok.reads t (fun _ _ => rfl), that]
      refine (Law.map_bind ..).trans (Eq.symm ((Law.map_bind ..).trans ?_))
      exact congrArg _ (funext fun y => (ih y t).symm)
    · simp only [System.Sim.game, Layout.host]
      refine (congrArg (· >>= _) (show _ = ite (Λ.defined l e = true) _ _ from rfl)).trans ?_
      split_ifs
      · refine congrArg (Prog.ask _) (funext fun y => (ih _ t).trans ?_)
        show _ = _ <$> (((k (some (Λ.out (Λ.out.symm y)))).serve _ _).serve _ _).via _
        rw [Equiv.apply_symm_apply]
      · exact ih _ t
    · obtain ⟨T', x, y⟩ := serve_act fit (h := Λ.F.delayed w) (v := w) (fun _ _ => rfl) t a
      rw [x]; exact ih _ y
    · exact (Λ.blind.false p).elim
theorem ideal_eq (ok : Λ.F.Ok ε δ) (fit : Λ.Fits) (A : S.Player Prop) : (Env.random fun _ : X => unif Y).Pr
    ((Λ.sim.game fun _ => unif S.Out).run A ()) = pr (Λ.F.ideal (Λ.code.run A ())) (·.1) := by
  rw [Env.Pr, Env.law_random, pr_true', ← show _ = pr _ (fun r : End ι Y Prop => r.1) from pr_map _ Prod.fst id, Family.ideal, random, ← lazy_map,
    ← lazy_rename (R := fun _ => Y) (fun _ => unif Y) (R' := Below Λ) (fun | .inl _ => unif Y | .inr (.inl _) => unif Y | .inr (.inr _) => unif S.Out) .inr (back Λ)
      Sum.inr_injective fun | .inl _ => PMF.map_id _ | .inr _ => unif_map_equiv _, Layer.run, aside, moved]
  congr 2
  · funext z; rcases z with _ | _ | _ <;> rfl
  · refine congrArg (Prog.draw _) (funext fun w => ?_)
    obtain ⟨T, t, e⟩ := serve_run fit (h := Λ.F.delayed w) (v := w) fun _ _ => rfl
    refine (ideal_from ok fit w _ t).trans ?_
    show _ = Prog.via (down Λ) (Prod.fst <$> (fun r : Prop × Set ι => (r.1, r.2, w)) <$> (Λ.code.run A ()).serve (Λ.F.delayed w) ∅)
    rw [e]; simp only [Hop.via_map, Functor.map_map]
  · funext z; cases z <;> rfl
omit [Fintype S.Out] [Nonempty S.Out] in
/-- A yes of the restricted attacker shows that the public data meet C. -/
theorem on_calm (fit : Λ.Fits) (C : S.Pub → Prop) (A : S.Player Prop) {Z} {h : Call X ι S.Entry → Set ι → Program Z Y (Y × Set ι)} {v}
    (e : ∀ i S, h (.show i) S = pure (v i, insert i S)) :
    (fun r => (r.1, r.2, v)) <$> (Λ.code.run (fun k => (C k ∧ ·) <$> A k) ()).serve h ∅ =
      (fun r => (C (Λ.pub r.2.2) ∧ r.1, r.2)) <$> (fun r => (r.1, r.2, v)) <$> (Λ.code.run A ()).serve h ∅ := by
  obtain ⟨T, -, e⟩ := serve_run fit e
  simp only [e, serve_map, Functor.map_map]
theorem simulatedOn_of (H : DelaysOn) : SimulatedOn := fun X ι Y S _ _ _ _ _ Λ ε δ₀ δ C ok hid fit A q d h u => by
  have := H _ _ _ _ Λ.F ε δ₀ ok _ δ hid _ _ 1 q d h (fun r => C (Λ.pub r.2.2) ∧ r.1) (fun _ a => a.1) (Λ.counted u)
  rw [Nat.cast_one, one_mul] at this
  simp only [Ideal]
  rw [real_eq ok fit, ideal_eq ok fit]
  convert this using 1
  · simp only [Family.real, random, on_calm fit C A (h := Λ.F.answer _) fun _ _ => rfl, ← _root_.map_bind, lazy_map, pr_map]
  · simp only [Family.ideal, random, on_calm fit C A (h := Λ.F.delayed _) fun _ _ => rfl, ← _root_.map_bind, lazy_map, pr_map]
theorem still : Λ.sim.Still (fun _ => unif S.Out) 1 := by
  rintro (x | e | a | p) ⟨⟨w, l⟩, l'⟩ hx
  · refine ⟨Prod.fst <$> Λ.sim.under l' (Λ.sim.oracle x (w, l)), ?_⟩
    simp only [System.Sim.game, Layout.sim, Family.read]
    split
    · cases Exists.choose _ with
      | inl i => exact ⟨trivial, rfl⟩
      | inr k =>
        by_cases c : System.Opened l' k
        · simp only [System.Sim.under, Sum.elim, call, Prog.via, Law.map_eq, Prog.bind, if_pos c]
          exact ⟨⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
        · simp only [System.Sim.under, Sum.elim, call, Prog.via, Law.map_eq, Prog.bind, if_neg c]
          exact ⟨trivial, rfl⟩
    · exact ⟨⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · cases hx
  · cases hx
  · exact (Λ.blind.false p).elim
theorem simulated_of (H : Delays) : Simulated := fun X ι Y S _ _ _ _ _ Λ ε δ ok fit => ⟨still, fun A q d h u => by
  have := H _ _ _ _ Λ.F ε δ ok _ _ 1 q d h (·.1) (Λ.counted u)
  rw [Nat.cast_one, one_mul] at this
  simp only [Ideal]
  rwa [real_eq ok fit, ideal_eq ok fit]⟩
end Vrf.Hash.Delay
