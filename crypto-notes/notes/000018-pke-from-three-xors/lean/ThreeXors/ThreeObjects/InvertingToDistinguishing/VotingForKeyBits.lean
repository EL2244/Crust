import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PredictorsAndVotes

/-! # Voting on the bits of the key

The file begins with a tail bound for the probability that the wrong votes are as many as the right ones
(`pr_outvoted_le`), which serves the proof of Lemma 15.15 in `KeyFromVotes`.

The main theorem does not need the second section, which treats the easy case mentioned at the start of Section 15.5:
outputs of the form q(s) + x(v), where x is the key and v is a position that enters by an XOR. Two predictions at the
same random position add up to a prediction of q(s) + q(s'), in which the key bit has canceled. By Cauchy–Schwarz, its
correlation is at least κ² if that of one prediction is κ (`sq_le_mean_xorVoteCorrelation`). So once q(s') is guessed
for a suitable s', each known output casts a vote on its x(v), and the majorities give the key
(`xor_votes_recover_key`). -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace Prediction
open Pke Finset Classical

/-- A constant factor on the right comes out of a mean. -/
theorem ex_times_constant {α : Type} (μ : Law α) (φ : α → ℝ) (c : ℝ) : (μ.ex fun a => φ a * c) = μ.ex φ * c := by
  simp only [mul_comm _ c, Law.ex_const_mul]

/-! ## Tail bounds for majorities -/

/-- The exponential moment method for n independent votes, each of which may be good (`G`), bad (`B`) or neither. Weigh
a good vote by 1/a and a bad one by a. If the good votes do not outnumber the bad ones, then the product of the weights
is at least 1, and Markov's inequality applies. It takes the place of Lemma 15.7(d). -/
theorem pr_outvoted_le {Ω : Type} [Finite Ω] [Nonempty Ω] (n : ℕ) (G B : Ω → Prop) (a : ℝ) (ha : 1 ≤ a) :
    ((unif (Fin n → Ω)).pr fun ω => #{r | G (ω r)} ≤ #{r | B (ω r)}) ≤
      ((unif Ω).ex fun o => (if G o then a⁻¹ else 1) * if B o then a else 1) ^ n := by
  -- By independence, the right side is the mean of the product of the weights.
  rw [← Fin.prod_const, ← ex_unif_prod, Law.pr_eq]
  refine Law.ex_mono _ fun ω => ?_
  rw [prod_mul_distrib, ← prod_filter, ← prod_filter, prod_const, prod_const]
  split_ifs with outvoted
  · rw [inv_pow, one_le_inv_mul₀ (by positivity)]
    exact pow_le_pow_right₀ ha outvoted
  · positivity

/-- An event of probability y is missed n times in a row with probability at most 2^-k, if ny ≥ k. -/
theorem miss_pow_le_half_pow {y : ℝ} {n k : ℕ} (y1 : y ≤ 1) (h : (k : ℝ) ≤ n * y) : (1 - y) ^ n ≤ (1 / 2) ^ k :=
  calc (1 - y) ^ n ≤ Real.exp (-y) ^ n := pow_le_pow_left₀ (sub_nonneg.2 y1) (Real.one_sub_le_exp_neg y) n
    _ ≤ Real.exp (-1) ^ k := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]; linarith
    _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le k

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {takesPart : Ω → Prop} {vote : Ω → F2} {x : F2} {β p : ℝ}

/-- Let a voter take part with probability p, and then have correlation β with the bit `x`. For a = 1 + β, the voter's
weight in `pr_outvoted_le` has mean at most 1 - pβ²/2. -/
theorem ex_voter_weight_le (β_pos : 0 < β) (turnout : (unif Ω).pr takesPart = p)
    (margin : p * β ≤ (unif Ω).ex fun o => if takesPart o then sg (vote o + x) else 0) :
    ((unif Ω).ex fun o => (if takesPart o ∧ vote o = x then (1 + β)⁻¹ else 1) *
      if takesPart o ∧ vote o = x + 1 then 1 + β else 1) ≤ 1 - p * β ^ 2 / 2 :=
  calc _ = (unif Ω).ex fun o => 1 + β ^ 2 / (2 * (1 + β)) * (if takesPart o then 1 else 0) -
          β * (2 + β) / (2 * (1 + β)) * if takesPart o then sg (vote o + x) else 0 := by
        -- The weight of a vote is an affine function of its sign.
        congr 1 with o
        by_cases part : takesPart o
        · obtain rfl | rfl := F2.eq_zero_or_one x <;> obtain h | h := F2.eq_zero_or_one (vote o) <;>
            simp [part, h, sg, CharTwo.add_self_eq_zero] <;> field
        · simp [part]
    _ ≤ 1 + β ^ 2 / (2 * (1 + β)) * p - β * (2 + β) / (2 * (1 + β)) * (p * β) := by
        rw [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul, ← Law.pr_eq, turnout]
        gcongr
    _ = 1 - p * β ^ 2 / 2 := by field

/-- The majority of n such voters is wrong with probability at most (1 - pβ²/2)^n. -/
theorem pr_voters_wrong_le (n : ℕ) (β_pos : 0 < β) (turnout : (unif Ω).pr takesPart = p)
    (margin : p * β ≤ (unif Ω).ex fun o => if takesPart o then sg (vote o + x) else 0) :
    ((unif (Fin n → Ω)).pr fun ω =>
      (if #{r | takesPart (ω r) ∧ vote (ω r) = 0} < #{r | takesPart (ω r) ∧ vote (ω r) = 1} then 1 else 0) ≠ x) ≤
      (1 - p * β ^ 2 / 2) ^ n :=
  calc _ ≤ (unif (Fin n → Ω)).pr fun ω =>
          #{r | takesPart (ω r) ∧ vote (ω r) = x} ≤ #{r | takesPart (ω r) ∧ vote (ω r) = x + 1} := by
        refine Law.pr_mono _ fun ω wrong => ?_
        obtain rfl | rfl := F2.eq_zero_or_one x
        · exact le_of_lt (by simpa using wrong)
        · simpa [CharTwo.add_self_eq_zero] using wrong
    _ ≤ ((unif Ω).ex fun o => (if takesPart o ∧ vote o = x then (1 + β)⁻¹ else 1) *
          if takesPart o ∧ vote o = x + 1 then 1 + β else 1) ^ n := by
        convert pr_outvoted_le n (fun o => takesPart o ∧ vote o = x) (fun o => takesPart o ∧ vote o = x + 1)
          (1 + β) (by linarith)
    _ ≤ (1 - p * β ^ 2 / 2) ^ n :=
        pow_le_pow_left₀ (Law.const_le_ex _ fun o => by positivity) (ex_voter_weight_le β_pos turnout margin) n

end

/-! ## Outputs of the form q(s) + x(v) -/

section
variable {S P T : Type} [Finite S] [Nonempty S] [Fintype P] [Nonempty P] [Finite T] [Nonempty T]
  (q : S → F2) (x : P → F2) (ψ : S × P → T → F2)

/-- The correlation of the prediction for the hyperedge (s, v) with q(s), over the coins of the predictor. -/
def signalAtHyperedge (s : S) (v : P) : ℝ := (unif T).ex fun t => sg (ψ (s, v) t + q s)

/-- Its mean over s. For a perfect predictor this is the sign of the key bit x(v). -/
def signalAtPosition (v : P) : ℝ := (unif S).ex fun s => signalAtHyperedge q ψ s v

/-- The error of the vote cast by a sample (s, v), under the correct guess (s', q(s')). It depends neither on v nor on
the key bit there. -/
def xorVoteError (s' s : S) (co : P × T × T) : F2 := (ψ (s, co.1) co.2.1 + q s) + (ψ (s', co.1) co.2.2 + q s')

/-- The correlation of a vote with the key bit that it is about, when the guess is (s', q(s')). -/
def xorVoteCorrelation (s' : S) : ℝ :=
  (unif S).ex fun s => (unif (P × T × T)).ex fun co => sg (xorVoteError q ψ s' s co)

theorem xorVoteCorrelation_le_one (s' : S) : xorVoteCorrelation q ψ s' ≤ 1 :=
  Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => sg_le_one _

/-- The correlation is an inner product of signals, because the two predictions in a vote are independent once their
common position is fixed. -/
theorem xorVoteCorrelation_eq (s' : S) :
    xorVoteCorrelation q ψ s' = (unif P).ex fun v => signalAtPosition q ψ v * signalAtHyperedge q ψ s' v := by
  have factors (s v t t') : sg (xorVoteError q ψ s' s (v, t, t')) = sg (ψ (s, v) t + q s) * sg (ψ (s', v) t' + q s') :=
    sg_add ..
  simp only [xorVoteCorrelation, ex_unif_pair, factors]
  rw [Law.ex_comm]
  simp only [Law.ex_const_mul, ex_times_constant, signalAtPosition, signalAtHyperedge]

/-- If the predictor has correlation κ, then the votes have correlation at least κ² on average over the correct guesses.
That average is the mean square of `signalAtPosition`, whose correlation with the key is at least κ. -/
theorem sq_le_mean_xorVoteCorrelation {κ : ℝ} (κ_pos : 0 < κ)
    (predicts : κ ≤ (unif ((S × P) × T)).ex fun w => sg (ψ w.1 w.2 + (q w.1.1 + x w.1.2))) :
    κ ^ 2 ≤ (unif S).ex (xorVoteCorrelation q ψ) := by
  have signal : κ ≤ (unif P).ex fun v => signalAtPosition q ψ v * sg (x v) := by
    rw [ex_unif_pair, ex_unif_pair, Law.ex_comm] at predicts
    simpa only [← add_assoc, sg_add _ (x _), ex_times_constant, signalAtPosition, signalAtHyperedge] using predicts
  calc κ ^ 2 ≤ ((unif P).ex fun v => signalAtPosition q ψ v * sg (x v)) ^ 2 := by gcongr
    _ ≤ (unif P).ex fun v => (signalAtPosition q ψ v * sg (x v)) ^ 2 := Law.ex_sq_le ..
    _ = (unif P).ex fun v => signalAtPosition q ψ v * signalAtPosition q ψ v := by
        congr 1 with v
        rw [mul_pow, sq, sq, sg_mul_self, mul_one]
    _ = (unif S).ex (xorVoteCorrelation q ψ) := by
        rw [funext (xorVoteCorrelation_eq q ψ), Law.ex_comm]
        simp only [Law.ex_const_mul, signalAtPosition]

/-- A sample votes on the key bit at `v` with probability 1/|P|, and independently of the error of its vote. -/
theorem ex_xorVote_margin (s' : S) (v : P) :
    ((unif ((S × P) × P × T × T)).ex fun o =>
      if o.1.2 = v then sg (xorVote ψ (s', q s') o.1 (q o.1.1 + x o.1.2) o.2 + x v) else 0) =
      1 / Fintype.card P * xorVoteCorrelation q ψ s' :=
  calc _ = (unif ((S × P) × P × T × T)).ex fun o =>
          (if o.1.2 = v then 1 else 0) * sg (xorVoteError q ψ s' o.1.1 o.2) := by
        congr 1 with o
        have cancels : ∀ q q' x p p' : F2, q + x + p + p' + q' + x = p + q + (p' + q') := by decide
        split_ifs with h <;> simp only [xorVote, xorVoteError, h, cancels, one_mul, zero_mul]
    _ = (unif S).ex fun s => (unif P).ex fun v' => (unif (P × T × T)).ex fun co =>
          (if v' = v then 1 else 0) * sg (xorVoteError q ψ s' s co) := by rw [ex_unif_pair, ex_unif_pair]
    _ = _ := by simp only [Law.ex_const_mul, ex_times_constant, ← Law.pr_eq, pr_unif_eq, xorVoteCorrelation]

/-- Under a correct guess whose votes have correlation β, enough samples give the whole key with probability 3/4. -/
theorem xorMajority_finds_key {n u : ℕ} {s' : S} {β : ℝ} (β_pos : 0 < β) (good : β ≤ xorVoteCorrelation q ψ s')
    (short : Fintype.card P ≤ 2 ^ u) (enough : 2 * 2 ^ u * (u + 2 : ℝ) ≤ n * β ^ 2) :
    3 / 4 ≤ (unif ((Fin n → S × P) × (Fin n → P × T × T))).pr fun w =>
      xorMajority ψ (s', q s') w.1 (fun r => q (w.1 r).1 + x (w.1 r).2) w.2 = x := by
  have one_le_card : (1 : ℝ) ≤ Fintype.card P := Nat.one_le_cast.2 Fintype.card_pos
  have card_le : (Fintype.card P : ℝ) ≤ 2 ^ u := mod_cast short
  have β_le_one : β ≤ 1 := good.trans (xorVoteCorrelation_le_one q ψ s')
  -- Pair each sample with its coins, to get n independent voters.
  let voters := unif (Fin n → (S × P) × P × T × T)
  let result (ω : Fin n → (S × P) × P × T × T) : P → F2 :=
    xorMajority ψ (s', q s') (fun r => (ω r).1) (fun r => q (ω r).1.1 + x (ω r).1.2) fun r => (ω r).2
  rw [← law_bijective (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => S × P) fun _ => P × T × T).bijective]
  change 3 / 4 ≤ voters.pr fun ω => result ω = x
  -- Each majority is wrong with probability at most 2^-(u + 2).
  have bit_wrong (v : P) : (voters.pr fun ω => result ω v ≠ x v) ≤ (1 / 2) ^ (u + 2) := by
    have turnout : ((unif ((S × P) × P × T × T)).pr fun o => o.1.2 = v) = 1 / Fintype.card P := by
      rw [pr_unif_fst fun z : S × P => z.2 = v, pr_unif_snd (· = v), pr_unif_eq]
    have margin := (mul_le_mul_of_nonneg_left good (by positivity)).trans (ex_xorVote_margin q x ψ s' v).ge
    refine (pr_voters_wrong_le n β_pos turnout margin).trans (miss_pow_le_half_pow ?_ ?_)
    · field_simp
      nlinarith
    · push_cast
      field_simp
      nlinarith
  -- There are at most 2^u of them.
  have key_wrong : (voters.pr fun ω => ¬result ω = x) ≤ 1 / 4 :=
    calc _ ≤ voters.pr fun ω => ∃ v, result ω v ≠ x v := Law.pr_mono _ fun ω => Function.ne_iff.1
      _ ≤ Fintype.card P * (1 / 2) ^ (u + 2) := Law.pr_exists_le_card_mul_const _ bit_wrong
      _ ≤ 2 ^ u * (1 / 2) ^ (u + 2) := by gcongr
      _ = 1 / 4 := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  rw [Law.pr_not] at key_wrong
  linarith

end

/-- A fraction κ²/2 of the s' gives votes with correlation κ²/2, which is enough for the majorities, and q(s') is
guessed with probability 1/2. -/
theorem xor_votes_recover_key : XorVotesRecoverKey := by
  intro S P T _ _ _ _ _ _ n u q x ψ κ κ_pos short enough predicts
  let Good (s' : S) : Prop := κ ^ 2 / 2 ≤ xorVoteCorrelation q ψ s'
  -- The correlations are at most 1 and have mean at least κ².
  have many : κ ^ 2 ≤ κ ^ 2 / 2 + (unif S).pr Good :=
    calc κ ^ 2 ≤ (unif S).ex (xorVoteCorrelation q ψ) := sq_le_mean_xorVoteCorrelation q x ψ κ_pos predicts
      _ ≤ (unif S).ex fun s' => κ ^ 2 / 2 + if Good s' then 1 else 0 := Law.ex_mono _ fun s' => by
          split_ifs with good
          · linarith [xorVoteCorrelation_le_one q ψ s', sq_nonneg κ]
          · linarith [not_le.1 good]
      _ = κ ^ 2 / 2 + (unif S).pr Good := by rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
  calc κ ^ 2 / 4 ≤ (unif S).pr Good / Fintype.card F2 := by rw [ZMod.card]; push_cast; linarith
    _ ≤ _ := pr_good_by_guessing (.refl (S × F2)) <| Law.pr_mono _ fun s' good =>
        ⟨q s', xorMajority_finds_key q x ψ (by positivity) good short (by linarith)⟩

/-! Other papers use this short name. -/

alias vt_pow := miss_pow_le_half_pow

end Prediction
