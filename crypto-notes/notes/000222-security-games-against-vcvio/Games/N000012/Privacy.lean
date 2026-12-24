import Counted.RecursiveCounters
import Counted.LoggedCounters
import Games.N000012.Lazy
/-! Note 000012, privacy with opaque memos: the advantage of the note is the distance of two bits under the random oracle. -/
open Sylvanite ENNReal PrivacyGame Games.N000012.Lazy
noncomputable section
namespace Games.N000012.Privacy
variable {G : Sig} {N : ℕ} [NeZero N] (E vmax : ℕ) (S : PrivacyGame.Scheme G) (X : Pub G → Query G → Bool) (A : Adv G)

/-- The programs `d b` compute the play on side `b` from queries to the random function. -/
def Plays (d : Bool → Dice G.ι (fun _ => Fin N) Bool) : Prop := ∀ b (ω : G.ι → Fin N), (dice (d b)).eval ω = PMF.pure (play E vmax S X (fun x => ω x) b A)

/-- Such programs exist if the play depends on finitely many points. -/
theorem exists_plays (l : List G.ι) (h : ∀ b (ω ω' : G.ι → Fin N), (∀ x ∈ l, ω x = ω' x) →
    play E vmax S X (fun x => ω x) b A = play E vmax S X (fun x => ω' x) b A) : ∃ d, Plays (N := N) E vmax S X A d := by
  choose d hd using fun b => exists_program l _ (h b)
  exact ⟨d, hd⟩

variable {E vmax S X A} {d : Bool → Dice G.ι (fun _ => Fin N) Bool} (h : Plays E vmax S X A d)
include h

/-- For each list that holds the points asked, the advantage is that of the two programs under the random oracle. -/
theorem advantage_eq {l : List G.ι} (hl : ∀ b, Within l.toFinset (dice (d b))) :
    (advantage E vmax S X N l A : ℝ) = (adv (rom (unif _) (dice (d false))) (rom (unif _) (dice (d true)))).toReal :=
  guess_eq (f := fun b ω => play E vmax S X ω b A) h hl

theorem bound {ε : ℚ} (le : ∃ l₀, ∀ l, l₀ ⊆ l → advantage E vmax S X N l A ≤ ε) :
    (adv (rom (unif _) (dice (d false))) (rom (unif _) (dice (d true)))).toReal ≤ ε := carry (f := fun b ω => play E vmax S X ω b A) h le

omit h
open PrunedLedger

open Recursive Classical in
/-- The bound `4QZ/N` for the model of the recursive design. -/
theorem recursive {U w n c} {P : Params} {S : PrunedLedger.Scheme ℕ} {R : Pubr} (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') {A : Adv (sig U)}
    (g : Makes P.E P.M (scheme P S R) (Recursive.X P R) (Wc w) (Wq w) A c n) {d} (h : Plays (N := N) P.E P.M (scheme P S R) (Recursive.X P R) A d) :
    let Z := 19 * U + n * ((w + 1) * (2 * cplan P w + 4 * (n / P.E + 2) + 85))
    let Q := (P.L + 2) * can P 0 w + 1 + c * (w * (w + 1) + 9) + n * pq P n w + Z + 1
    (adv (rom (unif _) (dice (d false))) (rom (unif _) (dice (d true)))).toReal ≤ (4 * Q * Z / N : ℚ) :=
  bound h (counted hP hS hL (NeZero.pos N) A g)

open Logged Classical in
/-- The same for the model of the logged design. -/
theorem logged {U E w n c} {P : Par} (hP : P.Plain) {A : Adv (sig U)} (g : Makes E P.M (scheme P) (Xs P [0, 1, 4, 5, 6] E) (Wc w) (Wq P w) A c n)
    {d} (h : Plays (N := N) E P.M (scheme P) (Xs P [0, 1, 4, 5, 6] E) A d) :
    let Z := 14 * U + n * ((w + 1) ^ 2 * (170 + 8 * ((n + P.g + P.A) / P.E + 1)) + 4 * n)
    let Q := c * ((w + 1) * (w + 2)) + n * (w * w + w + 12) + Z + 1
    (adv (rom (unif _) (dice (d false))) (rom (unif _) (dice (d true)))).toReal ≤ (4 * Q * Z / N : ℚ) :=
  bound h (counted hP (NeZero.pos N) A g)

end Games.N000012.Privacy
