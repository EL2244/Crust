import WalkingOut.Definitions.Oracle
import WalkingOut.Runs.Hybrids
import WalkingOut.Staircases.Recipe

/-!
# The protocol of Proposition 10.2

Here Bob prepares the list of moves, and Alice only masks its entries. The walk has `R = m + 1` steps and a list has
`D + 1` entries. The clock starts after `T₀`, so that Alice's last answer has the final clock value `T = T₀ + 2R`.

The comments in this folder call Alice's bit `a`, as the paper does. In the Lean it is `bit`, since `a` is taken for the
length of a move.
-/

noncomputable section
namespace WalkingOut.WalkMaps
open Complexity Cryptography
variable {a s c D : ℕ} (W : WalkMaps a s c)

/-- A request or an answer is a list of strings. -/
abbrev Entries (s D : ℕ) : Type := Fin (D + 1) → Str s

/-- Bob's coins for one list: a move and a string of coins for each entry. -/
abbrev ListCoins (a c D : ℕ) : Type := Fin (D + 1) → Str a × Str c

/-- Fresh samples of the results of his moves, at clock `j` and height `t`. -/
def results (j t : ℕ) (coins : ListCoins a c D) : Entries s D := fun u => W.moved j t (coins u).1 (coins u).2

/-- Independent runs of Step on the string `y`. -/
def steps (j : ℕ) (y : Str s) (coins : ListCoins a c D) : Entries s D := fun u => W.step j (y, (coins u).2)

/-- The index `u*` of the first correct move, or the first index if there is none. -/
def chosen (t : ℕ) (coins : ListCoins a c D) : Fin (D + 1) :=
  ((List.finRange (D + 1)).find? fun u => W.correct t (coins u).1 = 1).getD 0

/-- Alice masks an entry again if her bit is 1, and returns a fresh string from the top if it is 0. -/
def respond (R : ℕ) (bit : Bool) (j : ℕ) (coins : Str c) (y : Str s) : Str s :=
  if bit then W.remask j (y, coins) else W.fresh (j + 1) R coins

/-- The clock of Bob's request in round `i`. -/
def clock (T₀ i : ℕ) : ℕ := T₀ + 2 * i + 1

theorem clock_pos {T₀ i : ℕ} : 1 ≤ clock T₀ i := Nat.succ_pos _

theorem clock_lt {T₀ R : ℕ} (i : Fin R) : clock T₀ i < T₀ + 2 * R := by
  unfold clock
  omega

theorem clock_succ_lt {T₀ m : ℕ} (i : Fin m) : clock T₀ i + 1 < T₀ + 2 * (m + 1) := by
  unfold clock
  omega

/-- One run. A *live* request in round `i` is a list of results at height `R - i`, and a *null* one is such a list at
the top. To relay, Bob applies Step to Alice's answer at `u*`. To read, he applies End to it. -/
def recipe (m D T₀ : ℕ) :
    Recipe m (Fin (m + 1) → Fin (D + 1) → Str c) (Fin (m + 1) → ListCoins a c D) (Entries s D) (Entries s D) where
  stair b i := W.results (clock T₀ i) (m + 1 - i) (b i)
  relay b i answers := W.steps (clock T₀ (before i) + 1) (answers (W.chosen (m + 1 - before i) (b (before i)))) (b i)
  top b i := W.results (clock T₀ i) (m + 1) (b i)
  answer bit coins i y u := W.respond (m + 1) bit (clock T₀ i) (coins i u) (y u)
  test b answers := W.atBottom (answers (W.chosen 1 (b (.last m)))) = 1
  unused := 0

/-! ## Bob almost always knows a correct move -/

/-- The index `u*` depends only on the moves. -/
theorem chosen_congr (t : ℕ) {coins coins' : ListCoins a c D} (same_moves : ∀ u, (coins' u).1 = (coins u).1) :
    W.chosen t coins' = W.chosen t coins := by
  simp only [chosen, same_moves]

/-- The move at `u*` is not correct. -/
def Misses (t : ℕ) (coins : ListCoins a c D) : Prop := W.correct t (coins (W.chosen t coins)).1 ≠ 1

/-- Otherwise the entry `u*` is a fresh string one step down. -/
theorem moved_chosen {t : ℕ} {coins : ListCoins a c D} (hit : ¬W.Misses t coins) (j : ℕ) (r : Str c) :
    W.moved j t (coins (W.chosen t coins)).1 r = W.fresh j (t - 1) r := ite_eq_left (not_not.1 hit)

/-- Bob misses only if all `D + 1` independent moves are incorrect. -/
theorem pr_misses {t : ℕ} {p : ℝ} (likely : p ≤ (unif (Str a)).pr (W.correct t · = 1)) :
    (unif (ListCoins a c D)).pr (W.Misses t) ≤ (1 - p) ^ (D + 1) := by
  have none_correct (coins : ListCoins a c D) (misses : W.Misses t coins) (u) : W.correct t (coins u).1 ≠ 1 := by
    rw [Misses, chosen] at misses
    cases found : (List.finRange (D + 1)).find? fun u => W.correct t (coins u).1 = 1
    · simpa using List.find?_eq_none.1 found u (List.mem_finRange u)
    · exact (misses (by simpa [found] using List.find?_some found)).elim
  refine (Law.pr_mono _ none_correct).trans ?_
  rw [pr_unif_forall fun x : Str a × Str c => W.correct t x.1 ≠ 1, Fintype.card_fin]
  refine pow_le_pow_left₀ (Law.pr_nonneg _ _) ?_ _
  rw [pr_unif_fst (W.correct t · ≠ 1), Law.pr_not]
  linarith

/-- What the analysis needs at one length. The maps have size `Z`. The error of End, the advantages of circuits of size
`S`, and the chance that a list has no correct move are all at most `η`. -/
structure Suits (O : GateSet) (m D T₀ P Z S : ℕ) (η : ℝ) : Prop where
  sized : W.Sized O (m + 1) P (T₀ + 2 * (m + 1)) Z
  ends : W.Ends (m + 1) (T₀ + 2 * (m + 1)) η
  hides : W.Hides O (m + 1) (T₀ + 2 * (m + 1)) S η
  long : (1 - 1 / P : ℝ) ^ (D + 1) ≤ η

theorem Suits.rarely_misses {W : WalkMaps a s c} {O : GateSet} {m T₀ P Z S t : ℕ} {η : ℝ} (h : W.Suits O m D T₀ P Z S η)
    (above_bottom : 1 ≤ t) (below_top : t ≤ m + 1) {A : Type} [Finite A] [Nonempty A] (i : Fin (m + 1)) :
    ((unif (A × (Fin (m + 1) → ListCoins a c D))).pr fun ω => W.Misses t (ω.2 i)) ≤ η :=
  calc _ = (unif (ListCoins a c D)).pr (W.Misses t) :=
        pr_unif_comp ((isPart_update (K := fun _ => ListCoins a c D) i).snd (Ξ := A)).law_get _
    _ ≤ η := (W.pr_misses (h.sized.succeeds t above_bottom below_top)).trans h.long

end WalkingOut.WalkMaps
