import Vrf.Qrom.Statement.Acting
import Vrf.Qrom.Proof.Normal.Stored
/-! # Adv_chk is Core's prediction with checks -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code)
open Common hiding right
variable {Q : Type} {R : Q → Type} {S : System Q R} [IsEmpty S.Peek] (W : Valued S) (g : (x : Q) → R x)
set_option linter.unusedSimpArgs false in
theorem unprobed_eq (defined) (B) (hv : W.val = S.output) (hd : ∀ k c s, fixed g (Option.isSome <$> S.output k c s) = fixed g (defined k c)) :
    fixed g (((probed W true).game (guesses W true)).run B ()) =
      fixed g ((S.checked.game (S.checked.predicts 1)).run ((unprobed W defined).run B) ()) := by
  refine (first_eq g (d := fixed g S.start) (fun y => (y.1, y.1, (y.2, []), [])) (by simp only [System.game, fixed_map, PMF.map_comp]; rfl) _).trans
    (.trans (congrArg _ (funext fun y => ?_)) (first_eq g (d := fixed g S.start) (fun y => (y.1, y.1, y.2, [])) (fixed_map ..) _).symm)
  refine (fixed_seq ..).trans (.trans ?_ ((congrArg _ (serve_nest ..)).trans (fixed_seq ..)).symm)
  have wg (k c s) : worth W g k c s = given g k c s := by rw [worth, hv]; rfl
  refine run_eq (σ := (probed W true).State) (τ := (S.Pub × List (S.Act × Bool)) × S.checked.State)
    (fun s u => s.1 = y.1 ∧ u = ((y.1, s.2.1.2), y.1, s.2.1.1, u.2.2.2) ∧ System.acts s.2.2 = System.acts u.2.2.2 ∧
      ∀ c r, ⟨.output c, r⟩ ∈ s.2.2 ↔ ⟨.output c, r⟩ ∈ u.2.2.2) ?_ ?_ _ ⟨rfl, rfl, rfl, by simp⟩
  · rintro c ⟨_, ⟨s, l⟩, m⟩ ⟨_, _, _, m'⟩ ⟨rfl, ⟨⟩, i⟩ F F' H
    rcases c with x | c | a | (p | c) | u
    all_goals dsimp +instances only [Law.nest, unprobed, System.game, System.host]
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      dsimp only [System.host]
      simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      exact H _ _ _ ⟨rfl, rfl, i⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      dsimp only [System.host]
      simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      exact H _ _ _ ⟨rfl, rfl, i.1, fun c r => by simp [i.2 c r]⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      dsimp only [System.host]
      simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      exact congrArg _ (funext fun r => H _ _ _ ⟨rfl, rfl, congrArg _ i.1, fun c r => by simpa using i.2 c r⟩)
    · exact (IsEmpty.false p).elim
    · rw [serve_map, host_left]; simp only [Functor.map_map]; rw [fixed_map g _ (defined _ _), ← hd _ _ s]
      simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      exact H _ _ _ ⟨rfl, rfl, i⟩
    · split_ifs with e
      · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
        dsimp only [System.host]
        simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
        simp only [true_and, e, wg, and_true]
        exact H _ _ _ ⟨rfl, rfl, i⟩
      · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure,
        Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure,
        comp_def, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
        simp only [true_and, e, and_false, decide_false]; exact H _ _ _ ⟨rfl, rfl, i⟩
  · rintro a ⟨_, ⟨s, l⟩, m⟩ ⟨_, _, _, m'⟩ ⟨rfl, ⟨⟩, i⟩
    rcases a with _ | a
    · rfl
    have f : System.Fresh m a.1 ↔ System.Fresh m' a.1 := and_congr (by erw [i.1]; rfl) (forall_congr' fun r => (i.2 _ r).not)
    refine (fixed_map ..).trans (.trans ?_ (fixed_anyOf g (fun c => (fun z => System.Fresh m' c.1 ∧ z = some c.2) <$> S.output y.1 c.1 s)
      (fun c => System.Fresh m' c.1 ∧ given g y.1 c.1 s = some c.2) [a] fun c _ =>
      (fixed_map ..).trans ((congrArg _ (fixed_given W g ..)).trans (PMF.pure_map ..))).symm)
    rw [hv, fixed_given W, PMF.pure_map]; simp [f]
theorem unprobed_holds : Unprobed := fun Q R S _ W defined => by
  refine ⟨fun E B hE hv hd => congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => unprobed_eq W g defined B hv (hd g)),
    fun k hk => ?_⟩
  rintro (x | c | a | (p | c) | u) s hc
  · exact ⟨_, (show Law.Plain S.checked.mark (left (call x)) 1 from ⟨rfl, one_pos, fun _ => trivial⟩).mono (le_max_right ..), rfl⟩
  · cases hc
  · cases hc
  · exact isEmptyElim p
  · refine ⟨_, Law.Plain.mono ?_ (le_max_left ..), rfl⟩
    have u := hk s.1 c
    generalize defined s.1 c = p at u
    clear hk
    induction p generalizing k with
    | ret a => trivial
    | draw l f ih => exact u.elim
    | ask x f ih => exact ⟨rfl, u.2.1, fun r => ih r _ (u.2.2 r)⟩
  · by_cases e : u.1 ∨ System.Opened s.2 u.2.1
    · exact ⟨_, (show Law.Plain S.checked.mark (right (call (R := S.checked.Reply) (.peek u.2))) 1 from
        ⟨rfl, one_pos, fun _ => trivial⟩).mono (le_max_right ..), if_pos e⟩
    · exact ⟨pure false, trivial, if_neg e⟩
end Vrf.Qrom.Normal
