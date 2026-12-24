import ThreeXors.PostQuantum.FixingAnswers.Games
import ThreeXors.PostQuantum.FixingAnswers.HintProblem

/-! # Fixing the answers of quantum circuits (Section 30.3)

The classical reductions treat the attacker as a fixed function. A quantum circuit is not one, and it has no coins to
fix. So we draw its answer to every input once and for all, and offer the resulting table as an extra gate. Two things
must be shown.

1. *The table distinguishes as well as the quantum circuits did* (`Distinguishers`).
2. *It is of little help in games* (`Games`). A circuit with such gates is one of few programs (`Programs`). On average
   over the table, a quantum circuit does what a program does (`LazySampling`). And it is exponentially unlikely that
   the table favors a program (`Moments`), so the program may even be chosen after the table.

Each requirement fails so rarely that one table meets them all (`Compactness`). Telling two distributions apart is a
game (`Guessing`), and by the minimax theorem so is the hint problem (`WorstCase`, `HintProblem`). -/
namespace ThreeXors.PostQuantum
open Complexity Cryptography Shared.Quantum FixingAnswers

/-- The gates G keep hard whatever is hard for quantum circuits, among the given games and pairs and the hint problem.
In each case B bounds the index, the lengths and the cost s of the circuit, and quantum circuits have a size S of at
least (B + 1)^C. -/
structure KeepsHard (G : GateSet) (Q : Set QGate) (advice : Advice) (C : ℕ) (games : List ℕ → Game)
    (pairs : List ℕ → Pair) : Prop where
  /-- The gates add at most 1/B to the probability of winning a game. -/
  game : ∀ (i : List ℕ) {B s S : ℕ} {β : ℝ}, indexSize i + len (games i).In + len (games i).Out < B → s ≤ B →
    (B + 1) ^ C ≤ S → QHard Q advice (games i).draw S β → HardWith G (games i).draw s (β + 1 / B)
  /-- They add at most 1/B to the advantage on a pair of distributions. -/
  pair : ∀ (i : List ℕ) {B s S : ℕ} {ε : ℝ}, indexSize i + len (pairs i).Sample < B → s ≤ B → (B + 1) ^ C ≤ S →
    QIndist Q advice S ε (pairs i).left (pairs i).right → IndistWith G s (ε + 1 / B) (pairs i).left (pairs i).right
  /-- They do not solve a hint problem that quantum circuits do not solve. -/
  hint : ∀ {n t B s S : ℕ}, n + t < B → 0 < s → s ≤ B → (B + 1) ^ C ≤ S →
    ¬HintHasSolver Q advice n t S → ¬ExtraGates.HintSolved G n t s

/-- All three kinds of problems as one family of games. The first entry of the index tells the kind. -/
noncomputable def FixingAnswers.allGames (Q : Set QGate) (advice : Advice) (games : List ℕ → Game)
    (pairs : List ℕ → Pair) : List ℕ → Game
  | 0 :: i => games i
  | 1 :: i => ⟨guessingGame (pairs i).left (pairs i).right⟩
  | 2 :: i => ⟨guessingGame (pairs i).right (pairs i).left⟩
  | [3, n, t, B] => ⟨hintGame Q advice n t (9 * B ^ 4)⟩
  | _ => games []

/-- **Fixing the answers.** Some set of extra gates simulates quantum distinguishers and keeps the given problems
hard. -/
theorem fixing_answers : ∃ C, ∀ Q advice, IsUniversal Q → ∀ games pairs,
    ∃ G, Simulates G Q advice ∧ KeepsHard G Q advice C games pairs := by
  refine ⟨8 * 37, fun Q advice hQ games pairs => ?_⟩
  obtain ⟨G, simulates, keeps⟩ := exists_gates hQ.contains advice (allGames Q advice games pairs)
  -- For the bound B we use the games at the cost 9 B⁴, which leaves room for an instance of the hint problem.
  have above (B : ℕ) : B ≤ B ^ 4 := Nat.le_self_pow four_ne_zero B
  have large {B S : ℕ} (pos : 0 < B) (le : (B + 1) ^ (8 * 37) ≤ S) {k : ℕ} (hk : k ≤ 37) :
      (9 * B ^ 4 + 1) ^ k ≤ S := by
    have base : 9 * B ^ 4 + 1 ≤ (B + 1) ^ 8 :=
      calc 9 * B ^ 4 + 1 ≤ 2 ^ 4 * B ^ 4 := by have := above B; omega
        _ ≤ (B + 1) ^ 4 * (B + 1) ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_left B.le_succ 4)
        _ = (B + 1) ^ 8 := (pow_add ..).symm
    exact (Nat.pow_le_pow_right (Nat.succ_pos _) hk).trans
      ((Nat.pow_le_pow_left base 37).trans ((pow_mul ..).symm.trans_le le))
  have finer {B : ℕ} (pos : 0 < B) : 2 * (1 / (9 * B ^ 4 : ℕ) : ℝ) ≤ 1 / B := by
    have := above B
    rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 pos), one_mul]
    exact_mod_cast show 2 * B ≤ 9 * B ^ 4 by omega
  refine ⟨G, simulates, ?game, ?pair, ?hint⟩
  case game =>
    intro i B s S β fits cost size hard A small
    have pos : 0 < B := by omega
    have := above B
    have index : indexSize (0 :: i) = indexSize i + 1 := by
      simp only [indexSize, List.sum_cons, List.length_cons]; omega
    have kept : KeepsGameHard G Q advice (games i).draw _ _ := keeps (9 * B ^ 4) (0 :: i) (by omega) (by omega)
      (show len (games i).In ≤ _ by omega) (show len (games i).Out ≤ _ by omega)
    have wins := kept β (fun A hA => hard A (hA.mono (large pos size (by omega)))) A (small.mono (by omega))
    linarith [finer pos, show (0 : ℝ) ≤ 1 / (9 * B ^ 4 : ℕ) by positivity]
  case pair =>
    intro i B s S ε fits cost size indist
    have pos : 0 < B := by omega
    have := above B
    have index (k : ℕ) (hk : k ≤ 2) : indexSize (k :: i) ≤ 9 * B ^ 4 := by
      simp only [indexSize, List.sum_cons, List.length_cons] at fits ⊢
      omega
    have input : len (pairs i).Sample ≤ 9 * B ^ 4 := by omega
    have output : len F2 ≤ 9 * B ^ 4 := by rw [len_F2]; omega
    have kept := indistWith_of_keepsGameHard (μ := (pairs i).left) (ν := (pairs i).right)
      (keeps _ (1 :: i) (by omega) (index 1 (by omega)) input output)
      (keeps _ (2 :: i) (by omega) (index 2 le_rfl) input output)
      fun D hD => indist D (hD.mono (large pos size (by omega)))
    exact kept.mono (by omega) (by linarith [finer pos])
  case hint =>
    intro n t B s S fits pos cost size
    have := above B
    obtain ⟨input, cases⟩ := hint_problem_is_small fits
    have index : indexSize [3, n, t, B] ≤ 9 * B ^ 4 := by
      simp only [indexSize, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      omega
    have output : len F2 ≤ 9 * B ^ 4 := by rw [len_F2]; omega
    exact not_hintSolved hQ.contains input cases pos (by omega) (large (by omega) size le_rfl)
      (keeps _ [3, n, t, B] (by omega) index input output)

end ThreeXors.PostQuantum
