import RandomWiring.RandomMatrix.Tables

/-!
# A natural property finds the key

One random probe is a vote between two guesses for one key word. Averaged over the imaginary fault, the moves for the
true key word do not change the probability that the natural property accepts, so the vote favours the true word. By a
second moment bound this remains so for most single matrices. The majority of many votes is then right, and the true key
word wins against all others. These are Steps 3 and 4 of Lemma 17.3.

The paper applies Chebyshev's inequality to the mean of the votes, where we use it for the matrix and Hoeffding's
inequality for the votes. Our statement is the one that the theorem needs: the whole cipher is shallow, the attack is
allowed to read the matrix (it does not), and it succeeds with probability 3/4.
-/

noncomputable section
namespace RandomWiring.RandomMatrix
open Complexity Cryptography

theorem ex_score {A Ω : Type} (ν : Law Ω) (probe : Law (A × F2)) (q : Ω → A → ℝ) (side : F2) :
    (ν.ex fun ω => probe.ex (score (q ω) side)) = probe.ex (score (fun x => ν.ex fun ω => q ω x) side) := by
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun p => ?_
  by_cases same : p.2 = side <;> simp [score, same, Law.ex_sub]

theorem pr_add_eq_score {A Ω : Type} (ν : Law Ω) (answer : Ω → A → F2) (side : F2) (p : A × F2) :
    (ν.pr fun ω => answer ω p.1 + p.2 = side) = score (fun x => ν.pr fun ω => answer ω x = 1) side p := by
  have cases : ∀ b c s : F2, b + c = s ↔ if c = s then ¬b = 1 else b = 1 := by decide
  by_cases same : p.2 = side <;> simp only [score, cases, same, ite_true, ite_false, Law.pr_not]

variable {F : Type} [Words F] {a h μ d t Z : ℕ} {S : Equiv.Perm F} {G : Block F a h → Equiv.Perm (Block F a h)}

/-- For most matrices, a small random circuit that reads the codebook votes for the right one of two guesses, with
advantage `1 / (16 J)`, where `J` bounds the length of a path of moves. -/
theorem exists_vote (differ : MovesDiffer S) (property : NaturalProperty μ (d + 3 * t + 2 * width F + 3) Z)
    (shallow : ∀ α k i, HasDepth d fun x => bit i (encrypt S G α k x)) (μ_lt : μ < 2 ^ t)
    (short : len (Block F a h) ≤ 2 ^ t) {J : ℕ} (long : 2 ^ μ * (μ + 1) * 4 ^ μ ≤ J) (y₀ : Fin h) (j : Fin a)
    {guess : F2 → F} (ne : guess 0 ≠ guess 1) :
    ∃ vote : Law ((Block F a h → Block F a h) → F2),
      IsRandomCircuit vote (Z + 2 ^ μ * ((μ + 1) * (len (Block F a h) + 1)) + 1) ∧ ∀ k side, guess side = k y₀ j →
      ((unif _).pr fun α => (vote.pr fun A => A (encrypt S G α k) = side) < 1 / 2 + 1 / (16 * J : ℝ)) ≤
        2 ^ (2 * (μ + 1) ^ 2) / 2 ^ (a - 1) / (1 / (16 * J : ℝ)) ^ 2 := by
  obtain ⟨test, small, accepts, rejects⟩ := property
  have J_pos : 0 < J := lt_of_lt_of_le (by positivity) long
  obtain ⟨word, probe, distinct, favours⟩ :=
    exists_probe (R := Fin (μ + 1)) (μ := μ) differ ne J_pos (by simpa using long)
  refine ⟨(unif (Trial (Fin (μ + 1)) μ j)).bind fun χ => probe.bind fun p =>
    law fun u E => test (table y₀ E χ u p.1) + p.2, ?_, fun k side right => ?_⟩
  · simp only [IsRandomCircuit, Law.mem_support_bind, mem_support_law]
    rintro _ ⟨χ, -, p, -, u, rfl⟩
    exact ((small.comp (size_table y₀ χ u p.1)).op (· + ·) ((IsProj.const p.2).hasCirc (s := 0))).mono
      (by rw [Fintype.card_fin])
  have value (E : Block F a h → Block F a h) (χ : Trial (Fin (μ + 1)) μ j) (p : WordArray F (Fin (μ + 1)) μ × F2) :
      ((unif _).pr fun u => test (table y₀ E χ u p.1) + p.2 = side) = score (accept y₀ test E χ) side p :=
    pr_add_eq_score _ (fun u x => test (table y₀ E χ u x)) side p
  simp only [Law.pr_bind, pr_law, value]
  -- Reread the mixers as intended ones `α` with a random fault `U b`, and fix `α`.
  obtain ⟨U, shift, reread⟩ := exists_fault (R := Fin (μ + 1)) (μ := μ) (j := j) y₀ S G k
  rw [← (unif (Others j → F)).ex_const (Law.pr _ _), ← Law.ex_congr _ fun b => pr_unif_comp (law_mul_right (U b)) _]
  refine (Law.ex_comm _ (unif _) _).trans_le (Law.ex_le_const _ fun α => ?_)
  -- The fault acts as a move `B` for the true key word. If `B` were uniform, then the vote would favour that word.
  let moved (χ : Trial (Fin (μ + 1)) μ j) (B) (x) := accept y₀ test (encrypt S G α k) χ (moveAll S (k y₀ j) B x)
  let chance (χ : Trial (Fin (μ + 1)) μ j) (B) := probe.ex (score (moved (χ + shift) B) side)
  have real (b) : ((unif (Trial (Fin (μ + 1)) μ j)).ex fun χ =>
      probe.ex (score (accept y₀ test (encrypt S G (α * U b) k) χ) side)) =
      (unif _).ex fun χ => chance χ (combine χ b) := by
    rw [← ex_unif_comp (law_add_right shift)]
    refine Law.ex_congr _ fun χ => congrArg (fun q => probe.ex (score q side)) (funext fun x => ?_)
    refine Law.pr_congr _ fun u => Eq.congr_left (congrArg test (funext fun z => ?_))
    simp only [table, reread, LinearBits.add_add_cancel_right, moveAll]
  have ideal : 1 / 2 + 1 / (8 * J : ℝ) ≤ (unif _).ex fun χ => (unif _).ex (chance χ) := by
    refine Law.const_le_ex _ fun χ => le_of_le_of_eq (favours _ side (fun B x => ?_) ?_ ?_) (ex_score ..).symm
    · simp only [moved, right, moveAll_moveAll]
      exact ex_unif_comp (law_add_left B) fun B => moved (χ + shift) B x
    · refine (Law.ex_congr _ fun B => Law.pr_eq_zero _ fun u => ?_).trans (Law.ex_const _ 0)
      rw [rejects _ (depth_table y₀ (shallow α k) μ_lt ((Fintype.card_fin _).trans_le μ_lt) short ..)]
      exact zero_ne_one
    · rw [Law.ex_comm]
      exact Law.const_le_ex _ fun B => accept_random y₀ accepts (encrypt_injective S G α k) (Fintype.card_fin _) _
        (fun z l b => move S (k y₀ j) (affine B z l) (word b))
        fun z l same => distinct ((move_involutive S _ _).injective same)
  have range (χ B p) : 0 ≤ score (moved χ B) side p ∧ score (moved χ B) side p ≤ 1 := by
    have nonneg : 0 ≤ moved χ B p.1 := Law.pr_nonneg ..
    have le_one : moved χ B p.1 ≤ 1 := Law.pr_le_one ..
    unfold score
    split_ifs <;> constructor <;> linarith
  have concentrated := pr_mean_le chance (fun χ B => Law.const_le_ex _ fun p => (range ..).1)
    (fun χ B => Law.ex_le_const _ fun p => (range ..).2) (ε := 1 / (16 * J : ℝ)) (by positivity)
  rw [show Fintype.card (Coefficient (Fin (μ + 1)) μ) = (μ + 1) ^ 2 by simp [sq],
    show Fintype.card (Others j) = a - 1 by simp [Fintype.card_subtype_compl]] at concentrated
  refine le_trans (Law.pr_mono _ fun b low => ?_) concentrated
  have twice : 1 / (8 * J : ℝ) = 2 * (1 / (16 * J : ℝ)) := by field_simp; norm_num
  linarith [real b]

/-- Two different guesses for a key word. -/
abbrev Guesses (F : Type) : Type := F2 ↪ F

/-- Given the results of all comparisons, some rule picks the word that has won all of its own. -/
theorem exists_winner : ∃ winner : (Guesses F → F2) → F, ∀ result κ,
    (∀ (guess : Guesses F) side, guess side = κ → result guess = side) → winner result = κ := by
  let Wins (result : Guesses F → F2) (κ : F) : Prop :=
    ∀ (guess : Guesses F) side, guess side = κ → result guess = side
  suffices unique : ∀ result κ κ', Wins result κ → Wins result κ' → κ' = κ from
    ⟨fun result => Classical.epsilon (Wins result), fun result κ wins =>
      unique result κ _ wins (Classical.epsilon_spec (p := Wins result) ⟨κ, wins⟩)⟩
  intro result κ κ' wins chosen
  by_contra ne
  let both : Guesses F := Function.Embedding.embFinTwo ne
  exact zero_ne_one ((chosen both 0 rfl).symm.trans (wins both 1 rfl))

theorem card_guesses_le : Fintype.card (Guesses F) ≤ Fintype.card F ^ 2 :=
  Fintype.card_embedding_eq.trans_le (Nat.descFactorial_le_pow _ 2)

/-- Compare all pairs of guesses for each key word by a majority of votes, and output the winners. -/
def tournament {X : Type} {m : ℕ} (winner : (Guesses F → F2) → F) (votes : Fin h × Fin a × Guesses F → Fin m → X → F2)
    (x : X) : Block F a h :=
  fun y j => winner fun guess => majority fun i => votes (y, j, guess) i x

theorem hasCirc_tournament {X : Type} [Bits X] {B : ℕ} (large : 16 ≤ B) (few : h * a * Fintype.card F ^ 2 ≤ B)
    (narrow : width F ≤ B) (rule : 2 ^ Fintype.card F ^ 2 ≤ B) (winner : (Guesses F → F2) → F)
    {votes : Fin h × Fin a × Guesses F → Fin (B ^ 12) → X → F2} (size : ∀ c i, HasCirc (votes c i) (B ^ 4)) :
    HasCirc (tournament winner votes) (B ^ 40) := by
  refine (HasCirc.pi_const fun y => HasCirc.pi_const fun j => (HasCirc.table winner).comp
    (HasCirc.pi_const fun guess => hasCirc_majority_of (size (y, j, guess)) le_rfl)).mono ?_
  have positions : h * a ≤ B := (Nat.le_mul_of_pos_right _ (Nat.pow_pos Fintype.card_pos)).trans few
  have results := (Nat.pow_le_pow_right Nat.two_pos card_guesses_le).trans rule
  have comparisons := Nat.lt_two_pow_self.le.trans results
  simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card, len_fun, len_F2, len_word, ← mul_assoc h]
  monomial_bound large

/-- If a vote has the advantage `1 / B ^ 5` for most matrices, then the majority of `B ^ 12` such votes is rarely
wrong. -/
theorem pr_majority_wrong {Ω V : Type} (matrices : Law Ω) (vote : Law V) (answer : V → Ω → F2) (side : F2) {B : ℕ}
    (B_pos : (0 : ℝ) < B)
    (favours : (matrices.pr fun α => (vote.pr fun A => answer A α = side) < 1 / 2 + 1 / (B : ℝ) ^ 5) ≤
      1 / (B : ℝ) ^ 2) :
    (matrices.ex fun α => (vote.iid (Fin (B ^ 12))).pr fun A => (majority fun i => answer (A i) α) ≠ side) ≤
      1 / (B : ℝ) ^ 2 + 1 / (B : ℝ) ^ 2 := by
  refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun α good => ?_).trans
    (add_le_add le_rfl favours)
  refine (pr_majority_ne _ (fun _ A => answer A α) side (by positivity) fun _ => not_lt.1 good).trans ?_
  have exponent : 2 * (Fintype.card (Fin (B ^ 12)) : ℝ) * (1 / (B : ℝ) ^ 5) ^ 2 = 2 * (B : ℝ) ^ 2 := by
    rw [Fintype.card_fin]
    push_cast
    field_simp
  rw [exponent, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [Real.add_one_le_exp (2 * (B : ℝ) ^ 2), sq_nonneg (B : ℝ)])

/-- Votes with a small advantage, for all positions and pairs of guesses, find the key. -/
theorem broken_of_votes {B : ℕ} (large : 16 ≤ B) (few : h * a * Fintype.card F ^ 2 ≤ B) (narrow : width F ≤ B)
    (rule : 2 ^ Fintype.card F ^ 2 ≤ B)
    (votes : ∀ (y : Fin h) (j : Fin a) (guess : Guesses F),
      ∃ vote : Law ((Block F a h → Block F a h) → F2), IsRandomCircuit vote (B ^ 4) ∧ ∀ k side, guess side = k y j →
        ((unif _).pr fun α => (vote.pr fun A => A (encrypt S G α k) = side) < 1 / 2 + 1 / (B : ℝ) ^ 5) ≤
          1 / (B : ℝ) ^ 2) :
    Broken S G (B ^ 40) := by
  choose vote size favours using votes
  obtain ⟨winner, wins⟩ := exists_winner (F := F)
  let voters := Law.pi fun c : Fin h × Fin a × _ => (vote c.1 c.2.1 c.2.2).iid (Fin (B ^ 12))
  refine ⟨voters.map fun A input => tournament winner A input.2, ?_, fun k => ?_⟩
  · simp only [IsRandomCircuit, Law.mem_support_map, voters, Law.iid, Law.mem_support_pi]
    rintro _ ⟨A, mem, rfl⟩
    exact (hasCirc_tournament large few narrow rule winner fun c i => size _ _ _ _ (mem c i)).comp_proj IsProj.id.snd
  have B_pos : (0 : ℝ) < B := by positivity
  -- The true key word rarely loses a given comparison.
  have one (c : Fin h × Fin a × Guesses F) : ((voters.prod (unif _)).pr fun ω =>
      ∃ side, c.2.2 side = k c.1 c.2.1 ∧ (majority fun i => ω.1 c i (encrypt S G ω.2 k)) ≠ side) ≤
      1 / (B : ℝ) ^ 2 + 1 / (B : ℝ) ^ 2 := by
    obtain ⟨side, right⟩ | absent := em (∃ side, c.2.2 side = k c.1 c.2.1)
    · have marginal : voters.map (· c) = (vote c.1 c.2.1 c.2.2).iid (Fin (B ^ 12)) := by
        simp only [voters, Law.pi_map_apply]
      have rare := pr_majority_wrong _ _ (fun (A : _ → F2) α => A (encrypt S G α k)) side B_pos
        (favours _ _ _ k side right)
      rw [← marginal] at rare
      simp only [← right, c.2.2.injective.eq_iff, exists_eq_left, Law.pr_prod']
      exact rare
    · exact (Law.pr_eq_zero _ fun ω ⟨side, right, _⟩ => absent ⟨side, right⟩).trans_le (by positivity)
  -- Unless it loses one, the tournament finds the key.
  refine le_trans (le_trans ?_ (Law.pr_exists_le_card_mul_const _ one)) ?_
  · rw [Law.pr_prod, Law.ex_map]
    refine Law.ex_mono _ fun A => Law.pr_mono _ fun α wrong => by_contra fun none => wrong ?_
    exact funext fun y => funext fun j => wins _ _ fun guess side right =>
      by_contra fun lost => none ⟨(y, j, guess), side, right, lost⟩
  · have count : Fintype.card (Fin h × Fin a × Guesses F) ≤ B := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
      exact (Nat.mul_le_mul_left _ card_guesses_le).trans few
    calc _ ≤ (B : ℝ) * (1 / (B : ℝ) ^ 2 + 1 / (B : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 count) (by positivity)
      _ = 2 / B := by field_simp; norm_num
      _ ≤ 2 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast large)
      _ ≤ 1 / 4 := by norm_num

/-- **Lemma 17.3.** A natural property on `μ` bits finds the key of a shallow cipher in size `2 ^ O(μ)`, if the columns
have about `2 μ ^ 2` words. -/
theorem broken_of_natural_property (differ : MovesDiffer S)
    (property : NaturalProperty μ (d + 3 * t + 2 * width F + 3) (2 ^ μ))
    (shallow : ∀ α k i, HasDepth d fun x => bit i (encrypt S G α k x)) (μ_lt : μ < 2 ^ t)
    (short : len (Block F a h) ≤ 2 ^ t) (large : Fintype.card F ^ 2 + width F + 4 ≤ μ)
    (few : len (Block F a h) * Fintype.card F ^ 2 ≤ 2 ^ μ) (wide : 2 * (μ + 1) ^ 2 + μ * 12 < a) :
    Broken S G ((2 ^ μ) ^ 40) := by
  have B_large : 16 ≤ 2 ^ μ := Nat.pow_le_pow_right Nat.two_pos (by omega : 4 ≤ μ)
  have rows : μ + 1 ≤ 2 ^ μ := Nat.lt_two_pow_self
  have block : len (Block F a h) ≤ 2 ^ μ := (Nat.le_mul_of_pos_right _ (Nat.pow_pos Fintype.card_pos)).trans few
  have positions : h * a ≤ len (Block F a h) := by
    simpa [← mul_assoc] using Nat.le_mul_of_pos_right (h * a) (width_pos (F := F))
  refine broken_of_votes B_large ((Nat.mul_le_mul_right _ positions).trans few) (by omega)
    (Nat.pow_le_pow_right Nat.two_pos (by omega)) fun y j guess => ?_
  have long : 2 ^ μ * (μ + 1) * 4 ^ μ ≤ (2 ^ μ) ^ 4 :=
    calc _ ≤ 2 ^ μ * 2 ^ μ * (2 * 2) ^ μ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rows)
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨vote, size, favours⟩ :=
    exists_vote differ property shallow μ_lt short long y j (guess.injective.ne zero_ne_one)
  have room : (2 : ℝ) ^ (2 * (μ + 1) ^ 2) * ((2 ^ μ : ℕ) : ℝ) ^ 12 ≤ 2 ^ (a - 1) := by
    push_cast
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  generalize 2 ^ μ = B at B_large rows block size favours room
  refine ⟨vote, fun A mem => (size A mem).mono (by monomial_bound B_large), fun k side right => ?_⟩
  have B_pos : (0 : ℝ) < B := by positivity
  have margin : 1 / (B : ℝ) ^ 5 ≤ 1 / (16 * (B ^ 4 : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (Nat.mul_le_mul_right (B ^ 4) B_large).trans_eq (pow_succ' B 4).symm)
  refine ((Law.pr_mono _ fun α low => by linarith).trans (favours k side right)).trans ?_
  calc _ ≤ (2 : ℝ) ^ (2 * (μ + 1) ^ 2) / (2 ^ (2 * (μ + 1) ^ 2) * (B : ℝ) ^ 12) / (1 / (B : ℝ) ^ 5) ^ 2 := by gcongr
    _ = 1 / (B : ℝ) ^ 2 := by field_simp

end RandomWiring.RandomMatrix
