import Counted.LoggedCounters
import Counted.RecursiveCounters
import Game.LoggedServed
/-! # Needless failures, bounded from the size of A -/
namespace PrivacyGame
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
section
variable {G : Sig} {E vmax : Nat} {S : Scheme G} {X : Pub G → Query G → Bool} {wc : G.Call → Prop} {wq : Query G → Prop}
  {bad : Pub G → Query G → Ans G → Bool}
theorem within_watch (A : Adv G) : ∀ {h n C}, Within wc wq A h n → Within wc wq (watch E bad A C) h n := by
  induction A with
  | out => intros; trivial
  | call c k ih => exact fun g => ⟨g.1, g.2.1, fun r => ih r (g.2.2 r)⟩
  | query q k ih => exact fun g => ⟨g.1, g.2.1, fun r => by dsimp only; split; exacts [trivial, ih r (g.2.2 r)]⟩
variable [DecidablePred wc] [DecidablePred wq]
theorem watch_game {ω b E'} (A : Adv G) : ∀ {h n C σ C'}, Keeps E vmax S X wc wq ω b A h n C σ →
    game E vmax S X ω b (watch E' bad A C') C σ = game E vmax S X ω b (watch E' bad (cut wc wq A h n) C') C σ := by
  induction A with
  | out => intros; rfl
  | call c k ih => intro h n C σ C' g; rw [cut, if_pos ⟨g.1, g.2.1⟩]; exact ih _ g.2.2
  | query q k ih =>
    intro h n C σ C' g; rw [cut, if_pos ⟨g.1, g.2.1⟩]; have := @ih _ _ _ _ _ (C'.after E' q (if C.allows E vmax X q then answer E S ω b C σ q else (.refused, σ)).1) g.2.2
    simp only [watch, game]
    generalize (if C.allows E vmax X q then answer E S ω b C σ q else (.refused, σ)) = r at *
    split; exacts [rfl, this]
theorem watch_cut {A h n} (g : Makes E vmax S X wc wq A h n) (E' ω b) :
    play E vmax S X ω b (watch E' bad A .init) = play E vmax S X ω b (watch E' bad (cut wc wq A h n) .init) :=
  watch_game A (g ω b)
end
open Classical in
/-- **A seen Addr, Wake, Pay or Redo, or a Build of kind none, that passes the wallet's tests is seldom shown fail.** -/
theorem Logged.served_counted {U N c n w E} {P : Logged.Par} (hP : P.Plain) (hN : 0 < N) (A : Adv (Logged.sig U)) (s : Bool)
    (g : Makes E P.M (Logged.scheme P) (Logged.Xs P [0, 1, 4, 5, 6] E) (Logged.Wc w) (Logged.Wq P w) A c n) :
    let Z := 14 * U + n * ((w + 1) ^ 2 * (170 + 8 * ((n + P.g + P.A) / P.E + 1)) + 4 * n)
    let Q := c * ((w + 1) * (w + 2)) + n * (w * w + w + 12) + Z + 1
    ∃ l₀, ∀ l, l₀ ⊆ l → Ex N l (fun ω => if play E P.M (Logged.scheme P) (Logged.Xs P [0, 1, 4, 5, 6] E) ω s
      (watch E (Logged.unserved P E s) A .init) then 1 else 0) ≤ 8 * Q * Z / N := by
  intro Z Q
  have hX : Logged.Covers (U := U) E P (Logged.Xs P [0, 1, 4, 5, 6] E) := Logged.plain_covers hP (by simp) (by simp)
  simp only [watch_cut g, show (8 * Q * Z / N : ℚ) = 4 * Q * (Z + Z) / N by ring]
  exact seldom (Z := fun _ => Z) hN (Logged.playT P E · · _ _) (play E P.M (Logged.scheme P) _ · · _)
    (fun _ _ _ => Logged.real_play hP.ok hX _) (fun _ _ => Logged.one_weight hP.ok hX _)
    (Logged.met hP _ (within_watch _ (cut_fit A c n))) s fun _ => Logged.never ..
namespace Recursive
open Classical in
/-- **A seen Addr, Wake, Ask, Pay or Redo whose plan has a served shape is seldom shown fail.** -/
theorem served_counted {U N c n w P S} {R : Pubr} (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv (sig U)) (s : Bool)
    (g : Makes P.E P.M (scheme P S R) (X P R) (Wc w) (Wq w) A c n) :
    let Z := 19 * U + n * ((w + 1) * (2 * cplan P w + 4 * (n / P.E + 2) + 85))
    let Q := (P.L + 2) * can P 0 w + 1 + c * (w * (w + 1) + 9) + n * pq P n w + Z + 1
    ∃ l₀, ∀ l, l₀ ⊆ l → Ex N l (fun ω => if play P.E P.M (scheme P S R) (X P R) ω s
      (watch P.E (unserved P R s) A .init) then 1 else 0) ≤ 8 * Q * Z / N := by
  intro Z Q
  simp only [watch_cut g, show (8 * Q * Z / N : ℚ) = 4 * Q * (Z + Z) / N by ring]
  exact seldom (Z := fun _ => Z) hN (playT P S R · · _) (play P.E P.M (scheme P S R) (X P R) · · _)
    (fun _ _ _ => real_play hP hS hL _) (fun _ _ => one_weight hP _) (met _ (within_watch _ (cut_fit A c n))) s fun ω => by
      rw [playT, Den.each _ _ (fun _ _ => .dec _)]
      exact never hP hS _ (start_ok hL).1 (start_ok (R := R) (S := S) (ω := ω) hL).2.1 (start_ok (R := R) (S := S) (ω := ω) (s := s) hL).2.2
end Recursive
#print axioms Logged.served_counted
#print axioms Recursive.served_counted
end PrivacyGame
