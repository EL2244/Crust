import WhiteBox.Ideal.Chains

/-!
# Bad transcripts are rare (Lemma 7.3)

To walk on, the adversary has to be lucky at every table. Either the address is the leaked one, which happens about half
of the time at most, or it has to guess the entry. In the ideal world nothing tells it whether a guess was right.
-/

noncomputable section
namespace WhiteBox.Ideal
open Complexity Cryptography Finset Function Real

variable {p : Params} {q w : ℕ} {ν : Law (List (Exchange p))} (c : Addresses p) (s : Entries p)

/-- Take away the adversary's redundant queries. In the ideal world, each of its answers is then uniform on at least four
fifths of all blocks. -/
theorem exists_fresh_adversary {α : Type} {A : QueryAlg (RingQuery p) (Block p) α} (few : A.AtMost q)
    (room : 5 * q ≤ 2 ^ p.n) :
    ∃ B : QueryAlg (RingQuery p) (Block p) α, (∀ φ, A.run (ringOracle φ) = B.run (ringOracle φ)) ∧
      FreshAnswers (5 / 4) q ((idealWorld p).map (B.trace ·)) := by
  have size : Fintype.card (Block p) = 2 ^ p.n := by simp
  have less : q < 2 ^ p.n := by have := Nat.two_pow_pos p.n; omega
  refine (exists_freshAnswers (size ▸ less) ?_ few).imp fun B h => ⟨fun φ => (h.1 _ (mem_support_law.2 ⟨φ, rfl⟩)).symm, h.2⟩
  rw [size, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), Nat.cast_sub less.le]
  have : 5 * (q : ℝ) ≤ (2 ^ p.n : ℕ) := by exact_mod_cast room
  linarith

/-! ## Collisions -/

theorem pr_equivalent_le (y : Block p) : (unif (Block p)).pr (Equivalent · y) ≤ 2 ^ p.b / 2 ^ p.n := by
  refine (Law.pr_mono _ fun x same => ⟨word x, ?_⟩).trans
    ((Law.pr_exists_le_card_mul_const _ fun z : Str p.b => (pr_unif_eq (withWord y z)).le).trans_eq
      (by simp [div_eq_mul_inv]))
  simpa using congrArg (withWord · (word x)) same

/-- The birthday bound, for classes of `2 ^ b` equivalent states. -/
theorem pr_collision_le (fresh : FreshAnswers (5 / 4) q ν) (two : 2 ≤ p.L) :
    (ν.pr fun τ => ¬NoCollision τ) ≤ q ^ 2 * (2 ^ p.b / 2 ^ p.n) := by
  refine (fresh.pr_not_pairwise_le (ε := 2 * (2 ^ p.b / 2 ^ p.n)) (by positivity) fun e q' =>
    mul_le_mul (by norm_num) ?_ (Law.pr_nonneg ..) zero_le_two).trans_eq (by ring)
  -- The earlier exchange has at most one state at the lookup of the new answer.
  by_cases before : member e = answerTable q'
  · exact (Law.pr_mono _ fun x h => ((not_not.1 h).resolve_right fun h => add_one_ne two _ (h.1.symm.trans before)).2).trans
      (pr_equivalent_le (output e))
  · exact (Law.pr_mono _ fun x h => ((not_not.1 h).resolve_left (before ·.1)).2).trans (pr_equivalent_le (input e))

/-! ## Walks -/

/-- The answer has the leaked address of its table. -/
def Leaked (e : Exchange p) : Prop := (cell e).2 = c (cell e).1

instance : DecidablePred (Leaked c) := fun _ => inferInstanceAs (Decidable (_ = _))

/-- **Step 2.** A walk with few leaked answers has guessed many entries, and a view contains few attempts. -/
theorem pr_few_leaked_le {τ : List (Exchange p)} (apart : NoCollision τ) (short : w ≤ p.L) :
    ((tablesGiven c s).pr fun T => ∃ f, IsWalk (onward T) τ w f ∧ 4 * #{j ∈ range w | Leaked c (f j)} ≤ 3 * w) ≤
      τ.length * exp (-w / 32) := by
  let EndsAt (e : Exchange p) (T : Tables p) : Prop :=
    ∃ f, IsWalk (onward T) τ w f ∧ 4 * #{j ∈ range w | Leaked c (f j)} ≤ 3 * w ∧ f w = e
  have attempt (e : Exchange p) : (tablesGiven c s).pr (EndsAt e) ≤ exp (-w / 32) := by
    by_cases possible : ∃ T, EndsAt e T
    swap
    · exact (Law.pr_eq_zero _ (not_exists.1 possible)).trans_le (exp_pos _).le
    obtain ⟨guess, f, walk, few, rfl⟩ := possible
    have total := card_filter_add_card_filter_not (s := range w) fun j => Leaked c (f j)
    generalize hS : {j ∈ range w | ¬Leaked c (f j)} = S at total
    have mem {j : ℕ} (hj : j ∈ S) : j < w ∧ ¬Leaked c (f j) := by simpa [← hS] using hj
    have many : (w : ℝ) ≤ 4 * #S := by rw [card_range] at total; exact_mod_cast (by omega : w ≤ 4 * #S)
    calc _ ≤ (tablesGiven c s).pr fun T => ∀ j ∈ S, uncurry T (cell (f j)) = uncurry guess (cell (f j)) := by
          refine Law.pr_mono _ fun T ⟨f', walk', _, last⟩ j hj => entry_eq_of_onward_eq ?_
          rw [← walk.follows j (mem hj).1, ← apart.walk_unique walk' walk last (mem hj).1.le,
            ← apart.walk_unique walk' walk last (j := j + 1) (mem hj).1, walk'.follows j (mem hj).1]
      _ = 1 / 2 ^ (p.b * #S) :=
          pr_guess_entries c s guess S _ ((cell_injOn walk short).mono fun _ hj => (mem hj).1) fun _ hj => (mem hj).2
      _ ≤ (1 / 2) ^ #S := by
          rw [← one_div_pow]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left _ p.positive.2.2)
      _ ≤ exp (-1 / 8) ^ #S := pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (add_one_le_exp _)) _
      _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith
  refine le_trans (Law.pr_mono _ fun T ⟨f, walk, few⟩ => ?_)
    ((Law.pr_exists_le_card_mul_const _ fun i => attempt (τ.get i)).trans_eq (by rw [Fintype.card_fin]))
  exact (List.get_of_mem (walk.mem le_rfl)).imp fun _ last => ⟨f, walk, few, last.symm⟩

/-- **Step 3.** A walk rarely has many leaked answers. -/
theorem pr_many_leaked_le (fresh : FreshAnswers (5 / 4) q ν) (T : Tables p) :
    (ν.pr fun τ => ∃ f, IsWalk (onward T) τ w f ∧ 3 * w < 4 * #{j ∈ range w | Leaked c (f j)}) ≤ q * exp (-w / 32) := by
  have rare (q' : RingQuery p) : 5 / 4 * (unif (Block p)).pr (fun x => Leaked c (q', x)) ≤ 5 / 8 := by
    let i : Fin p.a := ⟨0, p.positive.2.1⟩
    have firstBit := (Law.pr_mono _ fun x (leaked : Leaked c (q', x)) => congrFun leaked i).trans_eq
      (pr_eq_of_unif (Y := fun x : Block p => addr x i) (law_apply _) (c (answerTable q') i))
    rw [ZMod.card, Nat.cast_ofNat] at firstBit
    linarith
  -- The number 1.68 is just below `2 ^ (3 / 4)`.
  have threshold {l : ℕ} (many : 3 * w < 4 * l) : (1.68 : ℝ) ^ w ≤ 2 ^ l := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
    calc ((1.68 : ℝ) ^ w) ^ 4 = (1.68 ^ 4) ^ w := pow_right_comm ..
      _ ≤ (2 ^ 3) ^ w := pow_le_pow_left₀ (by norm_num) (by norm_num) w
      _ ≤ _ := by rw [← pow_mul, ← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)
  calc _ ≤ q * ((1 + 5 / 8) ^ w / (1.68 : ℝ) ^ w) := (Law.pr_mono _ fun τ ⟨f, walk, many⟩ => ⟨f, walk, threshold many⟩).trans
        (fresh.pr_walk_le (next := onward T) (hit := Leaked c) (by norm_num) rare w (by positivity))
    _ ≤ q * exp (-1 / 32) ^ w := by
        rw [← div_pow]
        gcongr
        exact le_trans (by norm_num) (add_one_le_exp _)
    _ = _ := by rw [← exp_nat_mul]; congr 2; ring

/-- **Lemma 7.3.** Here `ν` is the law of the adversary's queries and answers in the ideal world, given the leakage. -/
theorem bad_transcripts_are_rare (fresh : FreshAnswers (5 / 4) q ν) (two : 2 ≤ p.L) :
    ((tablesGiven c s).ex fun T => ν.pr (IsBad T)) ≤ q ^ 2 * (2 ^ p.b / 2 ^ p.n) + 2 * q * exp (-(p.L - 3) / 64) := by
  obtain ⟨w, half, rounded⟩ : ∃ w, 2 * w + 2 ≤ p.L ∧ p.L ≤ 2 * w + 3 := ⟨p.L / 2 - 1, by omega⟩
  let Guessed (T : Tables p) (τ : List (Exchange p)) : Prop :=
    NoCollision τ ∧ ∃ f, IsWalk (onward T) τ w f ∧ 4 * #{j ∈ range w | Leaked c (f j)} ≤ 3 * w
  have cases (T : Tables p) : ν.pr (IsBad T) ≤ ν.pr (Guessed T) + (q ^ 2 * (2 ^ p.b / 2 ^ p.n) + q * exp (-w / 32)) := by
    refine le_trans (ν.pr_le_add fun τ bad => ?_)
      (add_le_add le_rfl ((ν.pr_or_le _ _).trans (add_le_add (pr_collision_le fresh two) (pr_many_leaked_le c fresh T))))
    by_cases apart : NoCollision τ
    · obtain ⟨f, walk⟩ := bad.exists_walk apart half
      exact (le_or_gt _ _).imp (⟨apart, f, walk, ·⟩) (.inr ⟨f, walk, ·⟩)
    · exact .inr (.inl apart)
  have guessed : ((tablesGiven c s).ex fun T => ν.pr (Guessed T)) ≤ q * exp (-w / 32) := by
    refine (Law.ex_comm ..).trans_le
      (ν.ex_le_const_support (φ := fun τ => (tablesGiven c s).pr (Guessed · τ)) fun τ hτ => ?_)
    by_cases apart : NoCollision τ
    · exact (Law.pr_mono _ fun _ => And.right).trans ((pr_few_leaked_le c s apart (by omega)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (fresh.length_le τ hτ)) (exp_pos _).le))
    · exact (Law.pr_eq_zero _ fun _ h => apart h.1).trans_le (by positivity)
  have length : (p.L : ℝ) ≤ 2 * w + 3 := by exact_mod_cast rounded
  have weaker : q * exp (-w / 32) ≤ q * exp (-(p.L - 3) / 64) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) q.cast_nonneg
  have sum := (tablesGiven c s).ex_mono cases
  rw [Law.ex_add, Law.ex_const] at sum
  linarith

end WhiteBox.Ideal
