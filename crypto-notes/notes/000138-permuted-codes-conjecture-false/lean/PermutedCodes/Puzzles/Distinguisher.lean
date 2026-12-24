import PermutedCodes.HeavyNoise
import PermutedCodes.Puzzles.Words
import Shared.Cryptography.Efficient

/-!
# The distinguisher for puzzles

It learns the classes of labels from the first half of the samples, turns the second half into rows, and runs the test
`B'` for heavy noise on them.
-/

noncomputable section

namespace PermutedCodes.Puzzles

open Complexity Cryptography Equiv HeavyNoise

variable {K : Type} [Field K] [Fintype K] {N w Q k : ℕ}

/-! ## Both puzzles in one -/

section
variable [NeZero N]

/-- The samples of a puzzle whose words are drawn from `μ`. -/
def puzzleOf (μ : Law (Fin N → K)) (w Q : ℕ) : Law (Fin Q → Fin w → Fin N × K) :=
  (unif (Perm (Fin N × K))).bind fun π => (μ.bind (reveal π w)).iid (Fin Q)

theorem puzzle_eq (C : LinearCode K (Fin N)) : puzzle C w Q = puzzleOf (words C (.pure none)) w Q := by
  have : words C (.pure none) = law fun c : C => c.1 := (law_congr fun _ => by simp [altered_apply]).trans (law_fst _)
  rw [this]
  rfl

theorem hintedPuzzle_map (C : LinearCode K (Fin N)) :
    (hintedPuzzle C w Q).map (fun Y t => (Y t).2) = puzzleOf (words C (law some)) w Q := by
  refine (Law.bind_map ..).trans (congrArg _ (funext fun π => (Law.pi_map _ fun _ => Prod.snd).symm.trans ?_))
  refine congrArg Law.pi (funext fun _ => Law.ext' fun φ => ?_)
  have (i₀ : Fin N) (c : C) (a : K) : altered C (some i₀) (c, a) = Function.update c.1 i₀ a :=
    funext fun i => by simp [altered_apply, Function.update_apply, eq_comm]
  simpa [words, ex_law, ex_unif_pair, this] using Law.ex_comm (unif C) (unif (Fin N)) _

end

/-! ## The algorithm -/

variable [DecidableEq K]

/-- The distinguisher. Its only coins fill the gaps in the rows. -/
def distinguisher (k : ℕ) (Y : Fin Q → Fin w → Fin N × K) : Law F2 :=
  (Law.pi fun t => ((unif K).iid (Fin N)).map (toRow (learnedClasses (firstHalf Y)) (secondHalf Y t))).map
    fun M => if repeatedTest k ⟨Q / 2, N, M⟩ then 1 else 0

section RunningTime
variable [Coded K] {α : Type} {e : α → Tree} {Q w N : α → ℕ} {Y : ∀ x, Fin (Q x) → Fin (w x) → Fin (N x) × K}
  {S : ∀ x, Classes K (N x)} {l : ∀ x, Fin (N x) × K}

omit [Field K] [DecidableEq K] in
theorem ptime_learnedClasses (hQ : PTime e Q) (hw : PTime e w) (hN : PTime e N) (hY : PTime e Y) :
    PTime e fun x => learnedClasses (Y x) := by polytime

omit [Field K] [DecidableEq K] in
theorem ptime_columnOf (hN : PTime e N) (hS : PTime e S) (hl : PTime e l) : PTime e fun x => columnOf (S x) (l x) := by
  polytime

omit [DecidableEq K] in
theorem ptime_symbolOf (hS : PTime e S) (hl : PTime e l) : PTime e fun x => symbolOf (S x) (l x) := by polytime

theorem ptime_toRow {s : ∀ x, Fin (w x) → Fin (N x) × K} {fill : ∀ x, Fin (N x) → K} (hw : PTime e w) (hN : PTime e N)
    (hS : PTime e S) (hs : PTime e s) (hf : PTime e fill) : PTime e fun x => toRow (S x) (s x) (fill x) := by
  polytime [ptime_columnOf, ptime_symbolOf]

/-- The distinguisher takes polynomial time. Uniform symbols can be drawn exactly, since their number is a power of two. -/
theorem psample_distinguisher {b : ℕ} (card : Fintype.card K = 2 ^ b) (k : ℕ) (hQ : PTime e Q) (hw : PTime e w)
    (hN : PTime e N) (hY : PTime e Y) : PSample e fun x => distinguisher k (Y x) := by
  have bits : Str b ≃ K := Fintype.equivOfCardEq (by simp [card])
  have symbols : PSample e fun _ => unif K :=
    (PSample.law (f := fun _ => bits) (by ptime) (by polytime)).congr fun _ => (law_bijective bits.bijective).symm
  have classes : PTime e fun x => learnedClasses (firstHalf (Y x)) := by polytime [ptime_learnedClasses]
  have rest : PTime e fun x => secondHalf (Y x) := by polytime
  unfold distinguisher
  ptime [ptime_toRow, (polyTime_repeatedTest (K := K) k).call]

end RunningTime

/-! ## Its advantage -/

variable [NeZero N] {μ : Law (Fin N → K)}

/-- Unless it fails to learn the classes, the distinguisher runs `B'` on independent rows made with the true classes. -/
theorem abs_pr_distinguisher_sub_le (hμ : PairwiseUniform μ) (hw : 2 ≤ w) (hQ : N * (N * Fintype.card K) ^ 2 ≤ Q / 2)
    (π : Perm (Fin N × K)) :
    |(((μ.bind (reveal π w)).iid (Fin Q)).bind (distinguisher k)).pr (· = 1) -
      ((rows (trueClasses π) (μ.bind (reveal π w))).iid (Fin (Q / 2))).pr (fun M => repeatedTest k ⟨Q / 2, N, M⟩)| ≤
      (N * Fintype.card K) ^ 2 * Real.exp (-N) := by
  have learned := pr_learnedClasses_ne_le hμ hw hQ π
  generalize μ.bind (reveal π w) = ν at *
  let run (S : Classes K N) := (rows S ν).iid (Fin (Q / 2))
  have split : (ν.iid (Fin Q)).bind (distinguisher k) = (((ν.iid (Fin (Q / 2))).map learnedClasses).bind run).map
      fun M => if repeatedTest k ⟨Q / 2, N, M⟩ then 1 else 0 := by
    have halves := congrArg (Law.bind · fun Y => Law.pi fun t =>
      ((unif K).iid (Fin N)).map (toRow (learnedClasses Y.1) (Y.2 t))) (map_halves ν Q)
    simp only [Law.map_bind, Law.prod_bind] at halves
    unfold distinguisher
    rw [← Law.bind_map, halves]
    simp only [run, rows, Law.pi_bind, Law.map_bind]
  have close := ((close_map_map (ν.iid (Fin (Q / 2))) learnedClasses fun _ => trueClasses π).mono learned).bind_left run
  simpa [split] using close fun M => repeatedTest k ⟨Q / 2, N, M⟩

/-- The chance that the distinguisher errs, in the two cases together. -/
def puzzleError (q N : ℕ) : ℝ := totalError q N + 2 * ((N * q) ^ 2 * Real.exp (-N))

/-- The number of samples that it needs: enough to learn the classes from one half, and to run `B'` on the other. -/
def samplesNeeded (k q N : ℕ) : ℕ := 2 * (N * (N * q) ^ 2 + numBlocks k N * height 2 N)

theorem two_le_of_rate {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hk : 72 / δ ^ 2 ≤ k) : 2 ≤ k := by
  have : 2 ≤ 72 / δ ^ 2 := (le_div_iff₀ (pow_pos hδ.1 2)).2 (by linarith [pow_le_one₀ (n := 2) hδ.1.le hδ.2.le])
  exact_mod_cast this.trans hk

/-- The bound at the end of the proof of Corollary 10.2, for either form of the puzzle. -/
theorem le_advantage {C : LinearCode K (Fin N)} {hint : Law (Option (Fin N))} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hk : 72 / δ ^ 2 ≤ k) (large : Large k (Fintype.card K) N) (tower : IsTowerCode (ell k) C)
    (dual : 2 < dualDistance C) (spread : ∀ i, hint.pr (· = some i) ≤ 1 / N)
    (two : 2 ≤ w) (hw : δ * N ≤ w ∧ w ≤ N) (hQ : samplesNeeded k (Fintype.card K) N ≤ Q) :
    1 - puzzleError (Fintype.card K) N ≤
      advantage (distinguisher k) (puzzleOf (words C hint) w Q) (puzzleOf (words ⊤ hint) w Q) := by
  have := large.ten_le
  have hk2 := two_le_of_rate hδ hk
  rw [samplesNeeded] at hQ
  have structured : 1 - 1 / N - (N * Fintype.card K) ^ 2 * Real.exp (-N) ≤
      ((puzzleOf (words C hint) w Q).bind (distinguisher k)).pr (· = 1) := by
    rw [puzzleOf, Law.bind_bind, Law.pr_bind]
    refine Law.const_le_ex _ fun π => ?_
    have close := abs_pr_distinguisher_sub_le (k := k) (Q := Q) (pairwiseUniform_words (hint := hint) dual) two (by omega) π
    have accepted := (isNoisyWord_rows (C := C) hδ hk (by omega) two hw.1 spread π).le_pr_repeatedTest (Q := Q / 2)
      hk2 le_rfl (hasLowDegree_of_tower tower) (tower.1.card ▸ rho_sq_le_ell_sq k) large (by omega)
    linarith [(abs_le.1 close).1]
  have uniform : ((puzzleOf (words (⊤ : LinearCode K (Fin N)) hint) w Q).bind (distinguisher k)).pr (· = 1) ≤
      height 2 N * falseAlarm (Fintype.card K) (height 2 N) N + (N * Fintype.card K) ^ 2 * Real.exp (-N) := by
    rw [puzzleOf, Law.bind_bind, Law.pr_bind]
    refine Law.ex_le_const _ fun π => ?_
    have all : 2 < dualDistance (⊤ : LinearCode K (Fin N)) :=
      (lt_dualDistance_iff (d := 2)).2 fun _ _ y => ⟨y, by simp⟩
    have close := abs_pr_distinguisher_sub_le (k := k) (Q := Q) (pairwiseUniform_words (hint := hint) all) two (by omega) π
    have rejected := pr_repeatedTest_unif_le (K := K) (N := N) (Q := Q / 2) (k := k) (by omega) (by omega) (by omega)
    rw [words_top] at close ⊢
    rw [rows_unif] at close
    linarith [(abs_le.1 close).2]
  exact le_trans (by rw [puzzleError, totalError]; linarith) (le_abs_self _)

end PermutedCodes.Puzzles
