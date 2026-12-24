import Game.LoggedPasses
import Game.RecursiveServed
/-! # The bound is not idle: admitted queries that pass the tests on the book are answered -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (need needAll got Nev Nev.pure Nev.bind Nev.each Nev.ask)
set_option synthInstance.maxSize 4000
variable {P : Par} {E U N Q : Nat} {Z : Bool → Nat} {ω : K Tag Nat → Nat} {s : Bool} {X' : Pub (sig U) → Query (sig U) → Bool}
/-- a seen Addr, Wake, Pay or Redo, or a Build of kind none, that passes Plan and Release on the book of side s shows fail -/
def unserved (P : Par) (E : Nat) (s : Bool) (C : Pub (sig U)) (q : Query (sig U)) (r : Ans (sig U)) : Bool := match q, r with
  | .seen i _, .fail => planned P E s C q && (match i s with | .ask .. => false | _ => true)
  | .build .none .., .fail => planned P E s C q
  | _, _ => false
theorem nev_name : ∀ l (h : Hon U), Nev ω (nameT P false l h) fun _ => True
  | [], _ => .pure trivial
  | x :: l, h => by simp only [nameT]; nev; exact nev_name l _
theorem nev_step (C : Pub (sig U)) (h a q) : Nev ω (stepT P E s false C h a q) fun r => unserved P E s C q r.1 = false := by
  have ex : ∀ i, Nev ω (execT P s false C h i) fun _ => True := fun i => by
    cases i <;> simp only [execT, freeT, needAll, Option.elim] <;> nev
  have rv : ∀ vs out tst h, Nev ω (revealT P E s false C q vs out tst h a) fun r => unserved P E s C q r.1 = false := by
    intro vs out tst h
    have := nev_name (P := P) (ω := ω) (C.news q) h
    unfold revealT showT openT; nev
    rcases q with _ | _ | _ | ⟨_ | _ | _⟩ | _ | _ <;> rfl
  cases q with
  | seen i β =>
    simp only [stepT]; split
    swap; exact .pure (Bool.and_eq_false_iff.2 (.inl (decide_eq_false ‹_›)))
    refine (ex _).bind fun h => ?_
    cases e : i s <;> simp only [seenT] <;> first | exact rv _ _ _ _ | exact .pure (by simp [unserved, e]) | nev
  | unseen d i => have := ex i; simp only [stepT]; nev
  | build k =>
    cases k <;> simp only [stepT]
    · split; exacts [rv _ _ _ _, .pure (decide_eq_false ‹_›)]
    · split; exacts [rv _ _ _ _, .pure rfl]
    · exact .pure rfl
  | _ => simp only [stepT, enter, needAll, memT]; nev
theorem never (A : Adv (sig U)) : ∀ C h a, (gameT P E s false X' (watch E (unserved P E s) A C) C h a).run ω = false := by
  induction A with
  | out => intros; rfl
  | call c k ih =>
    intro C h a
    cases c with
    | ask c => exact ih ..
    | free Y g D => exact Nev.each (fun c : Call => Nev.ask c.1 c.2) D _ fun _ _ => ih ..
  | query q k ih =>
    intro C h a
    simp only [watch, gameT]; split
    · exact nev_step C h a q _ fun r e => by rw [e]; exact ih ..
    · rw [show unserved P E s C q .refused = false by rcases q with _ | _ | _ | ⟨_ | _ | _⟩ | _ | _ <;> rfl]; exact ih ..
/-- the real game shows such a fail with probability at most 4 Q (Z0 + Z1) / N -/
theorem served (hP : P.Ok) (hN : 0 < N) (hX : Covers E P X') (A : Adv (sig U)) (s : Bool)
    (hb : ∀ d t, Bounded N Q (Z d) (ideal (playT P E d t X' (watch E (unserved P E s) A .init)) .init) fun _ => none)
    (hc : ∀ d t, Counted N Q (ideal (playT P E d t X' (watch E (unserved P E s) A .init)) .init) fun _ => none) :
    ∃ l₀, ∀ l, l₀ ⊆ l → Ex N l (fun ω => if play E P.M (scheme P) X' ω s (watch E (unserved P E s) A .init)
      then 1 else 0) ≤ 4 * Q * (Z false + Z true) / N := by
  generalize hA : watch E (unserved P E s) A .init = A at *
  refine ⟨[false, true].flatMap fun s => [false, true].flatMap fun t => (real (playT P E s t X' A)).supp N, fun l hl => ?_⟩
  have e := fun s t => pr_play hN (playT P E s t X' A) l fun c m => hl (List.mem_flatMap.2 ⟨s, by cases s <;> simp,
    List.mem_flatMap.2 ⟨t, by cases t <;> simp, m⟩⟩)
  let g := fun s => Ex N l fun ω => if play E P.M (scheme P) X' ω s A then 1 else 0
  have up : ∀ s, g s ≤ pr N true (real (playT P E s true X' A)) fun _ => none := fun s => e s true ▸ Ex_mono l fun ω => by
    rcases real_play (ω := ω) (s := s) (t := true) (E := E) hP hX A with h | h <;> rw [h]; split <;> simp
  have lo : ∀ s, pr N true (real (playT P E s false X' A)) (fun _ => none) ≤ g s := fun s => e s false ▸ Ex_mono l fun ω => by
    rcases real_play (ω := ω) (s := s) (t := false) (E := E) hP hX A with h | h <;> rw [h]; split <;> split <;> simp_all
  have h0 := two_sides hN _ _ (hb false true) (hc false true) (hb true false) (hc true false) fun ω _ =>
    let ⟨_, u, w, h⟩ := one_weight (ω := ω) (N := N) (P := P) (t := (!·)) hP hX A
    ⟨_, _, fun n F => ⟨h false true n F, h true false n F⟩, by rw [w.sides]; exact w.two hN _ _⟩
  have h1 := two_sides hN _ _ (hb true true) (hc true true) (hb false false) (hc false false) fun ω _ =>
    let ⟨_, u, w, h⟩ := one_weight (ω := ω) (N := N) (P := P) (t := id) hP hX A
    ⟨_, _, fun n F => ⟨h true true n F, h false false n F⟩, by rw [w.sides]; exact w.two hN _ _⟩
  have z : pr N true (real (playT P E s false X' A)) (fun _ => none) = 0 := by
    rw [e]; refine Eq.trans ?_ (Ex_const hN l 0); congr 1; funext ω
    rw [playT, ← hA, never]; rfl
  have := up false; have := up true; have := lo false; have := lo true
  rw [add_comm] at h1
  have : (4 : ℚ) * Q * (Z false + Z true) / N = 2 * (2 * Q * (Z false + Z true) / N) := by ring
  change g s ≤ _
  cases s <;> linarith
#print axioms served
end PrivacyGame.Logged
