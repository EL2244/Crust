import VrfRefine.Raw.Proof.Games
import VrfRefine.Raw.Proof.Behind
import VrfRefine.Raw.Statement.More
import Vrf.Core.Proof.Blind
/-! # Ideal games over a bridge -/
noncomputable section
namespace VrfRefine.Raw.Proof.Parties
open Classical Common Vrf.Core Vrf.Core.Proof Vrf.Core.System
variable {S Q α β : Type} {B : S → Type} {R : Q → Type} {b : Bridge B R} {j k l r : ℕ}

/-! ## Simulators -/
section Sim
variable (b) {T : System Q R} (M : T.Sim) (μ : T.Entry → PMF T.Out)
theorem under_lift (l) (p : T.Reads M.V α) : (b.sim M).under l (b.liftReads p) = (M.under l p).via (down b) := by
  refine (via_via ..).trans (.trans (congrArg (Prog.via · p) (funext fun x => ?_)) (via_via ..).symm)
  rcases x with (x | z) | e
  · refine (via_via ..).trans (.trans ?_ (via_call (down b) (.inl x)).symm)
    erw [Bridge.lift, via_call]; exact via_via ..
  · rfl
  · refine (via_call ..).trans ?_
    show ite _ _ _ = Prog.via _ (ite _ _ _)
    by_cases o : Opened l e
    · erw [if_pos o, if_pos o]; rfl
    · erw [if_neg o, if_neg o]; rfl
def pair (u : (M.τ × b.σ) × List (T.Act × Bool)) : (M.τ × List (T.Act × Bool)) × b.σ := ((u.1.1, u.2), u.1.2)
theorem sim_host (x u) : (fun r => (r.1, pair b M r.2)) <$> ((b.sim M).game μ).host x u = rear b (M.game μ).host x (pair b M u) := by
  have um {α β : Type} (l) (f : α → β) (p : T.Reads M.V α) :
      (b.sim M).under l (f <$> b.liftReads p) = f <$> (M.under l p).via (down b) := (via_map ..).trans (congrArg _ (under_lift b M l p))
  rcases x with s | e | a | p
  · show _ <$> _ <$> Prog.via _ (_ <$> (b.back s u.1.2).serve _ u.1.1) = _ <$> (b.back s u.1.2).serve _ (u.1.1, u.2)
    erw [via_map, via_serve, Functor.map_map, Functor.map_map]
    refine abs_map (·, u.2) (fun x t => ?_) fun _ => rfl
    rcases x with x | z
    · exact (congrArg _ (under_lift b M u.2 _)).trans (via_map ..).symm
    · rfl
  · show _ <$> ((b.sim M).under u.2 (b.liftReads _) >>= _) = _ <$> Prog.via _ (_ >>= _)
    erw [under_lift, via_bind, _root_.map_bind, _root_.map_bind]
    refine bind_congr fun d => ?_
    cases d <;> rfl
  · show _ <$> ((b.sim M).under u.2 (_ <$> b.liftReads _) >>= fun r => (b.sim M).under _ (_ <$> b.liftReads _) >>= _) =
      _ <$> Prog.via _ (_ >>= _)
    erw [um, bind_map_left, via_bind, _root_.map_bind, _root_.map_bind]
    refine bind_congr fun r => ?_
    erw [um, bind_map_left, via_bind, _root_.map_bind, _root_.map_bind]; rfl
  · show _ <$> _ <$> (b.sim M).under u.2 (b.liftReads _) = _ <$> Prog.via _ (_ <$> _)
    erw [under_lift, via_map, Functor.map_map, Functor.map_map]; rfl
theorem sim_run (A) : ((b.sim M).game μ).run A () = ((M.game μ).run (b.turn A) ()).via b.read := by
  refine .trans ?_ ((congrArg (fun p => (aside (M.game μ).ν p).via b.read) (bind_congr fun y => (bind_pure_comp _ _).symm)).symm.trans
    (behind b (M.game μ).ν ((b.sim M).game μ).ν (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ((M.game μ).first ()) (M.game μ).host A)).symm
  refine congrArg (aside _) ?_
  show (_ <$> (b.sim M).under [] (_ <$> b.liftReads _)) >>= _ = Prog.via _ (_ <$> _) >>= _
  erw [Sim.under, via_map, ← Sim.under, under_lift, via_map, bind_map_left, bind_map_left, bind_map_left]
  exact bind_congr fun y => (bind_pure_comp _ _).trans (abs_map (pair b M) (sim_host b M μ) fun _ => rfl)
theorem sim_still (st : b.Still k l) (rd : ∀ x, Law.Plain (fun _ => true) (b.read x) r) (hl : 1 ≤ l) (hj : 1 ≤ j) (hr : 1 ≤ r)
    (sm : M.Still μ j) : (b.sim M).Still μ (l * j * r) := fun x u m => by
  have back {f} (e : rear b (M.game μ).host x (pair b M u) = (·, pair b M u) <$> f) : ((b.sim M).game μ).host x u = (·, u) <$> f := by
    have := congrArg (Functor.map fun r => (r.1, (r.2.1.1, r.2.2), r.2.1.2)) ((sim_host b M μ x u).trans e)
    exact (id_map _).symm.trans ((Functor.map_map ..).symm.trans this |>.trans (Functor.map_map ..))
  rcases x with s | e | a | p
  exacts [(rear_still st rd hj hr (fun x => sm (.inl x) _ rfl) s).imp fun f h => ⟨h.1, back h.2⟩, (nomatch m), (nomatch m), by
    obtain ⟨f, pl, e⟩ := sm (.inr (.peek p)) (u.1.1, u.2) rfl
    refine ⟨f.via (down b), (plain_via (plain_down rd hr) pl).mono (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hl), back ?_⟩
    show _ <$> Prog.via _ ((M.game μ).host _ (u.1.1, u.2)) = _
    erw [e, via_map, Functor.map_map]; rfl]
end Sim

/-! ## Rings -/
section Ring
variable {T : Ring Q R} {n : ℕ}
theorem side_turn (y A i) : (T.side n y).run (b.turn A) i = b.turn (((ring b.read T).side n y).run A) i := by
  refine Eq.trans (by rfl) (Eq.trans (turn_inside (b := b) (h := Blind.sh y) (h' := Blind.sh (S := ring b.read T) y) (fun _ _ => rfl) (fun _ _ => rfl) (fun c s t => ?_) A i (i, [])
    fun r => r.1 ∧ T.Matched n r.2.2) (by rfl))
  rcases c with (c | (⟨i, l, x, m, a⟩ | i) | p) | ⟨i, l, x, m, a⟩
  exacts [rfl, rfl, rfl, p.elim, by
    erw [Blind.sh_either, Blind.sh_either]
    by_cases h : s.1 i.1 ∈ l ∧ s.1 i.2 ∈ l
    · erw [if_pos h, if_pos h]; rfl
    · erw [if_neg h, if_neg h]; rfl]
variable (b) (M : T.Blind n) (μ : PMF T.Out)
theorem up_lift (p : Prog _ (Two R M.V) α) : Blind.up (b.blind M) (b.lift p) = (Blind.up M p).via (down b) := by
  refine (via_via ..).trans (.trans (congrArg (Prog.via · p) (funext fun x => ?_)) (via_via ..).symm)
  rcases x with x | z
  · exact (via_via ..).trans (via_call (down b) (.inl x)).symm
  · rfl
def order (u : (Fin n → T.PK) × M.τ × b.σ) : ((Fin n → T.PK) × M.τ) × b.σ := ((u.1, u.2.1), u.2.2)
theorem blind_host (x u) : (fun r => (r.1, order b M r.2)) <$> Blind.bh (b.blind M) μ x u = rear b (Blind.bh M μ) x (order b M u) := by
  rcases x with s | e | (⟨i, l, x, m, a⟩ | i) | p
  · show _ <$> _ <$> Prog.via _ (_ <$> (b.back s u.2.2).serve _ u.2.1) = _ <$> (b.back s u.2.2).serve _ (u.1, u.2.1)
    erw [via_map, via_serve, Functor.map_map, Functor.map_map]
    refine abs_map (u.1, ·) (fun x t => ?_) fun _ => rfl
    rcases x with x | z
    · exact (congrArg _ (up_lift b M _)).trans (via_map ..).symm
    · rfl
  · rfl
  · show _ <$> ite _ _ _ = _ <$> Prog.via _ (ite _ _ _)
    by_cases h : u.1 i ∈ l
    · erw [if_pos h, if_pos h]
      refine congrArg (Prog.ask _) (funext fun y => ?_)
      show _ <$> (Blind.up (b.blind M) (_ <$> b.lift _) >>= _) = _ <$> Prog.via _ (Blind.up M _ >>= _)
      erw [Blind.up, via_map, ← Blind.up, up_lift, bind_map_left, via_bind, _root_.map_bind, _root_.map_bind]; rfl
    · erw [if_neg h, if_neg h]; rfl
  · rfl
  · exact p.elim
theorem blind_run (A) : ((b.blind M).game μ).run A () = ((M.game μ).run (b.turn A) ()).via b.read := by
  rw [Blind.game_run, Blind.game_run]
  have := behind b (Blind.nu M μ) (Blind.nu (b.blind M) μ) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ((fun y => (y.1, y)) <$> Blind.up M M.start) (Blind.bh M μ) A
  rw [bind_map_left] at this
  refine .trans (congrArg (aside _) ?_) this.symm
  show Blind.up (b.blind M) (_ <$> b.lift _) >>= _ = Prog.via _ (_ <$> _) >>= _
  erw [Blind.up, via_map, ← Blind.up, up_lift, via_map, bind_map_left, bind_map_left]
  exact bind_congr fun y => abs_map (order b M) (blind_host b M μ) fun _ => rfl
theorem blind_still (st : b.Still k l) (rd : ∀ x, Law.Plain (fun _ => true) (b.read x) r) (hj : 1 ≤ j) (hr : 1 ≤ r)
    (sm : M.Still μ j) : (b.blind M).Still μ (l * j * r)
  | .inl s, u, _ => (rear_still (h := Blind.bh M μ) (u := order b M u) st rd hj hr (fun x => sm (.inl x) _ rfl) s).imp fun f h => ⟨h.1, by
    have := congrArg (Functor.map fun r => (r.1, r.2.1.1, r.2.1.2, r.2.2)) ((blind_host b M μ _ u).trans h.2)
    exact (id_map (Blind.bh (b.blind M) μ (.inl s) u)).symm.trans ((Functor.map_map ..).symm.trans this |>.trans (Functor.map_map ..))⟩
  | .inr _, _, m => nomatch m
end Ring
theorem _root_.VrfRefine.Raw.Proof.ideals : Ideals := fun S Q B R b => by
  refine ⟨fun T m N χ last => ⟨fun _ _ => rfl, through_ext b.read (T.late χ last) (fun _ => rfl) (fun _ _ => rfl) (fun c s => ?_) fun p s => ?_⟩,
    fun T M μ A => Prog.Same.of_eq (sim_run b M μ A), fun T n => ⟨fun y A i => Prog.Same.of_eq (side_turn y A i),
      fun M μ => ⟨fun A => Prog.Same.of_eq (blind_run b M μ A), fun _ _ _ _ => blind_still b M μ⟩⟩⟩
  · cases s <;> rfl
  · cases s
    exacts [rfl, by simp only [Verifier.late, Option.elim, via_ite, via_pure]]
end VrfRefine.Raw.Proof.Parties
