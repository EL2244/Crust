import Vrf.Qrom.Proof.Normal.Worlds
import Common.Hops.Proof.RunCalls
/-! # The real and the ideal game agree until a call names a value, and the guesser then wins -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code)
open Common hiding right
open scoped ENNReal
variable {Q J Y En α : Type} {R : Q → Type} {S : System Q R} (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J)
  (g : (x : Q) → R x)
  (t : (J × S.Out) ⊕ En → Y)
theorem point_eq {k w w'} {s : St S} {z} (h : ¬ New W cell name g k s z) : point W cell name g k w s z = point W cell name g k w' s z := by
  simp only [point, spot]
  cases o : owner name k z.1 with
  | none => rfl
  | some e =>
    by_cases v : worth W g k (cell e) s.1 = some z.2
    · have : System.Opened s.2.1 (cell e) := by_contra fun n => h ⟨e, o, v, n⟩
      simp [this]
    · simp only [Option.elim_some]; split_ifs <;> simp_all
theorem point_none {k w} {s : St S} {z} (o : owner name k z.1 = none) : point W cell name g k w s z = .inl z := by
  simp only [point, spot, o, Option.elim_none]
theorem point_some {k w} {s : St S} {z e} (o : owner name k z.1 = some e) : point W cell name g k w s z =
    if worth W g k (cell e) s.1 = some z.2 ∧ (w ∨ System.Opened s.2.1 (cell e)) then .inr e else .inl z := by
  simp only [point, spot, o, Option.elim_some]; split_ifs <;> simp_all
theorem flag_stays (k w c) (s : St S) (h : s.2.2) : ∀ r ∈ (fixed t (canon Y W cell name g k w c s)).support, r.2.2.2 := by
  refine fixed_leaves t ?_
  rcases c with (x | z) | e | a | p
  exacts [h, Hop.leaves_map _ fun _ => .inl h, Hop.leaves_map _ fun _ => h, Hop.leaves_map _ fun _ => h, Hop.leaves_map _ fun _ => h]
theorem live_le (w w' : Prop) (A : (hashed S Y cell name).Player α) (y) (φ : α → Prop) :
    mean (fixed t (play W cell name g w A y)) (fun r => ind (φ r.1 ∧ ¬ r.2.2.2)) ≤
      mean (fixed t (play W cell name g w' A y)) fun r => ind (φ r.1 ∧ ¬ r.2.2.2) := by
  rw [play, play, fixed_serve, fixed_serve]
  refine run_le Eq (·.2.2) (flag_stays W cell name g t _ _) ?_ (fun _ _ d => ind_neg fun h => h.2 d) (fun _ _ _ e => e ▸ le_rfl) _ rfl
  rintro c s _ rfl F F' H D
  rcases c with (x | z) | c
  · exact mean_mono _ fun r _ => H _ _ _ rfl
  · simp only [canon, fixed_map, fixed_call, mean_map, mean_pure]
    by_cases n : New W cell name g y.1 s z
    · exact (D _ (_, _, _) (Or.inr n)).le.trans zero_le
    · rw [point_eq W cell name g (w' := w') n]; exact H _ _ _ rfl
  · cases c <;> exact mean_mono _ fun r _ => H _ _ _ rfl
theorem flag_le (w w' : Prop) (A : (hashed S Y cell name).Player α) (y) :
    mean (fixed t (play W cell name g w A y)) (fun r => ind r.2.2.2) ≤ mean (fixed t (play W cell name g w' A y)) fun r => ind r.2.2.2 := by
  have := live_le W cell name g t w' w A y fun _ => True
  simp only [true_and] at this
  refine (ENNReal.add_le_add_iff_right (mean_ind_ne_top (fixed t (play W cell name g w A y)) fun r => ¬ r.2.2.2)).1 ?_
  rw [mean_ind_add_not, ← mean_ind_add_not (fixed t (play W cell name g w' A y)) fun r => r.2.2.2]
  exact add_le_add le_rfl this
variable (μ : PMF Y)
theorem until_flag (w w' : Prop) (A : (hashed S Y cell name).Player Prop) (y) :
    drawn μ (Prod.fst <$> play W cell name g w A y) True ≤ drawn μ (Prod.fst <$> play W cell name g w' A y) True +
      drawn μ ((·.2.2.2) <$> play W cell name g False A y) True := by
  refine (mix_pr (Quantum.Lifting.tabled_random _ _) fun t => ?_).trans_eq (add_zero _)
  simp only [← mean_ind_true, fixed_map, mean_map, add_zero]
  refine le_trans ?_ (add_le_add ((live_le W cell name g t w w' A y id).trans (mean_ind_mono _ fun _ _ h => h.1))
    (flag_le W cell name g t w False A y))
  exact (mean_ind_mono _ fun r _ h => by by_cases r.2.2.2 <;> simp [*]).trans (mean_ind_or_le ..)

/-! ## The guesser -/
/-- Some guess in the log named the value of an entry that was fresh. -/
def Named (k : S.Pub) (s : S.σ) (l : (probed W false).guessing.Log) : Prop :=
  ∃ u l', ⟨.act (.inr u), ()⟩ :: l' <:+ l ∧ System.Fresh l' u.1 ∧ worth W g k u.1 s = some u.2
theorem fixed_foretold (s : (probed W false).guessing.State) : fixed g (foretold W () s) = .pure (Named W g s.1 s.2.1.1 s.2.2) := by
  refine (fixed_anyOf g _ (fun | ⟨.act (.inr u), _⟩ :: l => System.Fresh l u.1 ∧ worth W g s.1 u.1 s.2.1.1 = some u.2 | _ => False) _
    fun c _ => ?_).trans (congrArg _ (propext ⟨?_, fun ⟨u, l, i, h⟩ => ⟨_, (List.mem_tails ..).2 i, h⟩⟩))
  · rcases c with _ | ⟨⟨e | (a | u) | p, r⟩, l⟩ <;> first | rfl | simp only [fixed_map, fixed_worth, PMF.pure_map]
  · rintro ⟨_ | ⟨⟨e | (a | u) | p, r⟩, l⟩, i, h⟩ <;> first | exact h.elim | exact ⟨u, l, (List.mem_tails ..).1 i, h⟩
/-- The acts in a log with guesses. -/
def deeds (l : List ((S.Act ⊕ S.Entry × S.Out) × Bool)) : List (S.Act × Bool) := l.filterMap fun a => a.1.getLeft?.map (·, a.2)
theorem first_eq {β γ : Type} {d : PMF α} {p : Prog Q R γ} (f : α → γ) (e : fixed g p = d.map f) (k : γ → Prog Q R β) :
    fixed g (p >>= k) = d.bind fun y => fixed g (k (f y)) := by rw [fixed_seq, e, PMF.bind_map]; rfl
theorem drawn_le_aside {T : Type} {p' : Prog T (fun _ => Y) Prop} {p : Prog (Q ⊕ T) (Two R fun _ => Y) Prop}
    (h : ∀ t, mean (fixed t p') ind ≤ mean (fixed (Math.join g t) p) ind) : drawn μ p' True ≤ fixed g (aside (fun _ => μ) p) True := by
  rw [fixed_aside, ← mean_ind_true, ← mean_ind_true]
  simpa using mix_le (Quantum.Lifting.tabled_random (fun _ => μ) _) (p := p') (p' := p.via (Math.fill g)) (p'' := p') (φ'' := fun _ => 0)
    (c := 0) fun t => by simpa [fixed_fill] using h t
theorem flag_told (A : (hashed S Y cell name).Player Prop) :
    ∃ x : _ → PMF Prop, fixed g (((probed W false).guessing.game (foretold W)).run ((guesser W cell name μ).run A) ()) = (fixed g S.start).bind x ∧
      ∀ y, drawn μ ((·.2.2.2) <$> play W cell name g False A y) True ≤ x y True := by
  refine ⟨_, (congrArg (fixed g) ((run_aside (V := Tables (J × S.Out) En Y) _ _ _ _).trans (aside_left ..))).trans
    (first_eq g (fun y => (y.1, y.1, (y.2, []), [])) (by simp only [System.game, fixed_map, PMF.map_comp]; rfl) _), fun y => ?_⟩
  refine drawn_le_aside g μ fun t => le_of_le_of_eq ?_ (congrArg (fun p => mean (fixed (Math.join g t) p) ind) (serve_nest ..)).symm
  rw [fixed_seq, mean_bind, fixed_map, mean_map, play, fixed_serve, fixed_serve]
  refine run_le (τ := S.Pub × S.Pub × (S.σ × List (S.Act × Bool)) × (probed W false).guessing.Log)
    (fun s u => ∃ l, u = (y.1, y.1, (s.1, s.2.1), l) ∧ deeds (System.acts l) = s.2.1 ∧ (∀ c r, ⟨.output c, r⟩ ∉ l) ∧
    (s.2.2 → Named W g y.1 s.1 l)) (fun _ => False) (fun _ _ => False.elim) ?_ (fun _ _ => False.elim) ?_ _ ⟨[], rfl, rfl, by simp, False.elim⟩
  · rintro c ⟨s, l, b⟩ _ ⟨m, rfl, rfl, no, i⟩ F F' H -
    rcases c with (x | z) | e | a | p
    all_goals dsimp +instances only [Law.nest, guesser, toChecks, canon, System.game, System.host, handing, guess]
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; simp only [mean_pure]; exact H _ _ _ ⟨m, rfl, rfl, no, i⟩
    · cases o : owner name y.1 z.1 with
      | none =>
        rw [point_none W cell name g o, Option.map_none]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; simp only [mean_pure]
        exact H _ _ _ ⟨m, rfl, rfl, no, fun h => i (Or.resolve_right h fun ⟨_, h, _⟩ => by simp [o] at h)⟩
      | some e =>
        rw [point_some W cell name g o, Option.map_some]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
        have tell : b ∨ New W cell name g y.1 (s, deeds (System.acts m), b) z → Named W g y.1 s (⟨.act (.inr (cell e, z.2)), ()⟩ :: m) := by
          rintro (h | ⟨e', o', v, n⟩)
          · obtain ⟨u, l, a, h⟩ := i h; exact ⟨u, l, a.trans (List.suffix_cons ..), h⟩
          · obtain rfl : e = e' := Option.some.inj (o.symm.trans o')
            exact ⟨_, m, List.suffix_refl _, ⟨fun ⟨l, a, h⟩ => n ⟨_, a.filterMap _, h⟩, no _⟩, v⟩
        split_ifs <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join] <;> simp only [mean_pure] <;> first | exact H _ _ _ ⟨_, rfl, rfl, by simpa using no, tell⟩ | tauto
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; split_ifs <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join] <;> simp only [mean_pure] <;> exact H _ _ _ ⟨m, rfl, rfl, no, i⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; simp only [mean_map]
      refine mean_mono _ fun r hr => H _ _ _ ⟨_, rfl, rfl, by simpa using no, fun h => ?_⟩
      obtain ⟨u, l, a, f, v⟩ := i h
      exact ⟨u, l, a.trans (List.suffix_cons ..), f, (worth_act W g hr _).trans v⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; simp only [mean_map]; exact mean_mono _ fun r _ => H _ _ _ ⟨m, rfl, rfl, no, i⟩
  · rintro a s _ ⟨m, rfl, -, -, i⟩
    refine (ind_mono i).trans_eq ?_
    exact ((congrArg (mean · ind) ((fixed_up g t _).trans (fixed_foretold W g (y.1, (s.1, s.2.1), m)))).trans (mean_pure ..)).symm
end Vrf.Qrom.Normal
