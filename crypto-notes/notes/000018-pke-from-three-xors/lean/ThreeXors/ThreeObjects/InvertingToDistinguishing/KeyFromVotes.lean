import ThreeXors.Background.Probability.AveragingAndRepetition
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples
import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits

/-! # From one output to the key (Section 15.5)

A predictor ψ for the outputs in one block of the key recovers all blocks (`votes_recover_key`, a form of Lemma 15.15).

Take a sample, replace its i-th position by a fixed position v and the later ones by fresh positions, and compare the
prediction for the new hyperedge with the known output. A hybrid argument finds i, and many v, for which the correlation
depends on the key bit at the position that was replaced (`exists_argument_with_signal`). So the comparison is a vote on
that bit, up to an offset that a reference sample cancels (`vote_correlation_eq`). The predictor never sees the replaced
position, which may therefore lie in any block. With enough votes, all majorities are right (`all_majorities_right`). -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke KeySearch Finset
open Function (update)
open Prediction (sg sg_add neg_one_le_sg sg_le_one sg_mul_self ex_times_constant pr_outvoted_le miss_pow_le_half_pow
  ex_le_add_mul_pr mul_le_pr_pair)

/-! ## Four facts about means -/

section
variable {α : Type} {k : ℕ}

/-- The mean of a function with values in [-1, 1] lies in [-1, 1]. -/
theorem abs_mean_at_most_one (μ : Law α) {φ : α → ℝ} (bounded : ∀ a, |φ a| ≤ 1) : |μ.ex φ| ≤ 1 := by
  simpa using μ.abs_ex_sub_const_le (φ := φ) (b := 0) (by simpa using bounded)

/-- A condition that does not depend on the random variable can be taken out of the mean. -/
theorem ex_fixed_condition (μ : Law α) (p : Prop) [Decidable p] (φ : α → ℝ) :
    (μ.ex fun a => if p then φ a else 0) = if p then μ.ex φ else 0 := by
  split_ifs <;> simp

/-- The part of a uniform mean that comes from one point. -/
theorem ex_only_at_point [Fintype α] [Nonempty α] (a₀ : α) (φ : α → ℝ) :
    ((unif α).ex fun a => if a = a₀ then φ a else 0) = 1 / Fintype.card α * φ a₀ := by
  simp [Law.ex_eq_sum, pr_unif_eq]

/-- A tuple stays uniform when one entry is drawn afresh, so we may average over that entry first. -/
theorem ex_entry_first [Finite α] [Nonempty α] (i : Fin k) (φ : (Fin k → α) → ℝ) :
    (unif (Fin k → α)).ex φ = (unif α).ex fun v => (unif (Fin k → α)).ex fun a => φ (update a i v) := by
  have exchange : Function.Involutive fun q : α × (Fin k → α) => (q.2 i, update q.2 i q.1) := fun q => by simp
  have uniform := (law_comp (law_bijective exchange.bijective) Prod.snd).trans (law_snd id)
  exact (congrArg (·.ex φ) uniform).symm.trans (ex_unif_pair fun q : α × (Fin k → α) => φ (update q.2 i q.1))

end

/-! ## Majorities of independent votes

A random o : Ω determines a vote, which has a value and falls on one bit, its target. -/

section
variable {Ω I : Type} [Finite Ω] [Nonempty Ω] {n u : ℕ} {target : Ω → I} {value : Ω → F2} {p : I} {c : F2} {β q : ℝ}

/-- The majority of those of the votes ω that fall on the bit p. -/
def majorityOnBit (target : Ω → I) (value : Ω → F2) (ω : Fin n → Ω) (p : I) : F2 :=
  if #{r | target (ω r) = p ∧ value (ω r) = 0} < #{r | target (ω r) = p ∧ value (ω r) = 1} then 1 else 0

/-- The exponential moment for the tail bound. A vote falls on p with probability q, and then has correlation β with the
right value c. A right vote is weighted by 1/(1 + β) and a wrong one by 1 + β. -/
theorem exponential_moment_of_vote (positive : 0 < β) (falls : (unif Ω).pr (target · = p) = q)
    (correlated : q * β ≤ (unif Ω).ex fun o => if target o = p then sg (value o + c) else 0) :
    ((unif Ω).ex fun o => (if target o = p ∧ value o = c then (1 + β)⁻¹ else 1) *
      if target o = p ∧ value o = c + 1 then 1 + β else 1) ≤ 1 - q * (β ^ 2 / 2) := by
  -- The weight of a vote on p is affine in its sign.
  let middle := (1 + β + (1 + β)⁻¹) / 2
  let slope := (1 + β - (1 + β)⁻¹) / 2
  have slope_nonneg : 0 ≤ slope := by
    have : (1 + β)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact div_nonneg (by linarith) two_pos.le
  calc _ = (unif Ω).ex fun o => 1 + (middle - 1) * (if target o = p then 1 else 0) -
        slope * if target o = p then sg (value o + c) else 0 := by
        congr with o
        by_cases here : target o = p
        · obtain right | wrong := (by decide : ∀ a c : F2, a = c ∨ a = c + 1) (value o) c
          · simp [here, right, CharTwo.add_self_eq_zero, sg, middle, slope]
            ring
          · simp [here, wrong, add_right_comm c 1, CharTwo.add_self_eq_zero, sg, middle, slope]
            ring
        · simp [here]
    _ ≤ 1 + (middle - 1) * q - slope * (q * β) := by
        simp only [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, falls]
        gcongr
    _ = 1 - q * (β ^ 2 / 2) := by
        simp only [middle, slope]
        field_simp
        ring

/-- So the probability that the majority on p is wrong falls exponentially with the number of votes. -/
theorem pr_majorityOnBit_wrong (positive : 0 < β) (falls : (unif Ω).pr (target · = p) = q)
    (correlated : q * β ≤ (unif Ω).ex fun o => if target o = p then sg (value o + c) else 0) :
    ((unif (Fin n → Ω)).pr fun ω => majorityOnBit target value ω p ≠ c) ≤ (1 - q * (β ^ 2 / 2)) ^ n := by
  have outvoted (ω : Fin n → Ω) (wrong : majorityOnBit target value ω p ≠ c) :
      #{r | target (ω r) = p ∧ value (ω r) = c} ≤ #{r | target (ω r) = p ∧ value (ω r) = c + 1} := by
    rcases F2.eq_zero_or_one c with rfl | rfl
    · exact le_of_lt (by simpa [majorityOnBit] using wrong)
    · simpa [majorityOnBit, CharTwo.add_self_eq_zero] using wrong
  have tail := pr_outvoted_le n (fun o => target o = p ∧ value o = c) (fun o => target o = p ∧ value o = c + 1) (1 + β)
    (by linarith)
  refine (Law.pr_mono _ fun ω wrong => by convert outvoted ω wrong).trans (tail.trans ?_)
  gcongr
  · exact Law.const_le_ex _ fun o => by positivity
  · exact le_of_eq_of_le (by congr!) (exponential_moment_of_vote positive falls correlated)

/-- Suppose that a vote falls on a uniform one of at most 2^u bits, and then has correlation β with that bit of x. With
enough independent votes, the majorities give all of x with probability 3/4. -/
theorem all_majorities_right [Fintype I] [Nonempty I] {x : I → F2} (positive : 0 < β) (at_most_one : β ≤ 1)
    (bits : Fintype.card I ≤ 2 ^ u) (votes : 2 * 2 ^ u * (u + 2 : ℝ) ≤ n * β ^ 2)
    (falls : ∀ p, (unif Ω).pr (target · = p) = 1 / Fintype.card I)
    (correlated : ∀ p, 1 / Fintype.card I * β ≤ (unif Ω).ex fun o => if target o = p then sg (value o + x p) else 0) :
    3 / 4 ≤ (unif (Fin n → Ω)).pr fun ω => ∀ p, majorityOnBit target value ω p = x p := by
  have few : (Fintype.card I : ℝ) ≤ 2 ^ u := by exact_mod_cast bits
  have each (p : I) : ((unif (Fin n → Ω)).pr fun ω => majorityOnBit target value ω p ≠ x p) ≤ (1 / 2) ^ (u + 2) := by
    refine (pr_majorityOnBit_wrong positive (falls p) (correlated p)).trans (miss_pow_le_half_pow ?_ ?_)
    · exact mul_le_one₀ (falls p ▸ Law.pr_le_one ..) (by positivity) (by nlinarith)
    · calc _ = 1 / 2 ^ u * (2 * 2 ^ u * (u + 2 : ℝ)) / 2 := by push_cast; field_simp
        _ ≤ 1 / Fintype.card I * (n * β ^ 2) / 2 := by gcongr
        _ = _ := by ring
  have union : ((unif (Fin n → Ω)).pr fun ω => ¬∀ p, majorityOnBit target value ω p = x p) ≤ 1 / 4 :=
    calc _ ≤ (Fintype.card I : ℝ) * (1 / 2) ^ (u + 2) := by
          simpa only [not_forall] using Law.pr_exists_le_card_mul_const _ each
      _ ≤ 2 ^ u * (1 / 2) ^ (u + 2) := by gcongr
      _ = 1 / 4 := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  rw [Law.pr_not] at union
  linarith

end

/-! ## The signal of a guess

In this section y is the block of the key on which the predictor ψ works. -/

section
variable {k : ℕ} {L : Type}

/-- The hyperedge whose first n positions are those of a, and whose other positions are those of a'. -/
def hybridHyperedge (n : ℕ) (a a' : Fin k → L) : Fin k → L := fun l => if l.1 < n then a l else a' l

/-- If the fresh position in argument i is v, then the hybrid with i true positions is the spliced hyperedge. -/
theorem hybridHyperedge_fresh (i : Fin k) (a a' : Fin k → L) (v : L) :
    hybridHyperedge i a (update a' i v) = spliceGuess (i, v, 0) a' a := by
  ext l
  simp [hybridHyperedge, spliceGuess, Function.update_apply]

/-- If the true position in argument i is v, then the hybrid with i + 1 true positions is the spliced hyperedge. -/
theorem hybridHyperedge_succ (i : Fin k) (a a' : Fin k → L) (v : L) :
    hybridHyperedge (i + 1) (update a i v) a' = spliceGuess (i, v, 0) a' a := by
  ext l
  simp only [hybridHyperedge, spliceGuess, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- Splicing forgets the position that argument i read. -/
theorem spliceGuess_update (i : Fin k) (v w : L) (σ : F2) (a' a : Fin k → L) :
    spliceGuess (i, v, σ) a' (update a i w) = spliceGuess (i, v, σ) a' a :=
  funext fun _ => ite_congr rfl (fun before => Function.update_of_ne (Fin.ne_of_lt before) ..) fun _ => rfl

variable {T : Type} [Fintype L] [Nonempty L] [Finite T] [Nonempty T]
  (P : V k → F2) (y : L → F2) (ψ : (Fin k → L) → T → F2) (i : Fin k) (v : L)

/-- The paper's π: the mean sign of the prediction when argument i of the hyperedge a is moved to the position v and the
later arguments are drawn afresh. -/
def meanPrediction (a : Fin k → L) : ℝ :=
  (unif (Fin k → L)).ex fun a' => (unif T).ex fun t => sg (ψ (spliceGuess (i, v, 0) a' a) t)

/-- The paper's g_{i,v}(c): the correlation of this prediction with the output, when argument i of the predicate is
given the bit c. -/
def correlationGivenBit (c : F2) : ℝ :=
  (unif (Fin k → L)).ex fun a => meanPrediction ψ i v a * sg (P (update (y ∘ a) i c))

/-- The correlation of the prediction with the true output, which is what the reference sample measures. -/
def referenceCorrelation : ℝ := (unif (Fin k → L)).ex fun a => meanPrediction ψ i v a * sg (P (y ∘ a))

/-- The paper's Δ_{i,v}: how much the correlation depends on the bit. A guess is good if this is large. -/
def voteSignal : ℝ := (correlationGivenBit P y ψ i v 0 - correlationGivenBit P y ψ i v 1) / 2

/-- The signal is half the difference of two numbers in [-1, 1]. -/
theorem abs_voteSignal_le_one : |voteSignal P y ψ i v| ≤ 1 := by
  have sign (b : F2) : |sg b| ≤ 1 := abs_le.2 ⟨neg_one_le_sg b, sg_le_one b⟩
  have bounded (c : F2) : |correlationGivenBit P y ψ i v c| ≤ 1 := abs_mean_at_most_one _ fun a => by
    rw [abs_mul]
    exact mul_le_one₀ (abs_mean_at_most_one _ fun _ => abs_mean_at_most_one _ fun _ => sign _) (abs_nonneg _) (sign _)
  rw [voteSignal, abs_div, abs_two, div_le_one two_pos]
  exact (abs_sub _ _).trans (by linarith [bounded 0, bounded 1])

/-- **The reference cancels the offset** (equation (15.2)). The correlation is an offset plus or minus the signal. In
the reference sample argument i reads a random key bit, whose mean sign is the bias. -/
theorem correlationGivenBit_sub_reference (c : F2) :
    correlationGivenBit P y ψ i v c - referenceCorrelation P y ψ i v = voteSignal P y ψ i v * (sg c - bias y) := by
  obtain ⟨offset, affine⟩ : ∃ offset, ∀ c, correlationGivenBit P y ψ i v c = offset + voteSignal P y ψ i v * sg c := by
    refine ⟨(correlationGivenBit P y ψ i v 0 + correlationGivenBit P y ψ i v 1) / 2, fun c => ?_⟩
    rcases F2.eq_zero_or_one c with rfl | rfl <;> norm_num [sg, voteSignal] <;> ring
  have reference : referenceCorrelation P y ψ i v = (unif L).ex fun w => correlationGivenBit P y ψ i v (y w) := by
    rw [referenceCorrelation, ex_entry_first i]
    simp only [correlationGivenBit, meanPrediction, spliceGuess_update, Function.comp_update]
  simp only [reference, affine, Law.ex_add, Law.ex_const, Law.ex_const_mul, bias]
  ring

/-! ## Many guesses have a signal -/

/-- The paper's Γ_n: the correlation of the output at a hyperedge with a prediction that sees only its first n
positions, and fresh ones after them. -/
def hybridCorrelation (n : ℕ) : ℝ := (unif (Fin k → L)).ex fun a =>
  ((unif (Fin k → L)).ex fun a' => (unif T).ex fun t => sg (ψ (hybridHyperedge n a a') t)) * sg (P (y ∘ a))

/-- In the first hybrid the prediction is independent of the output, so the bias of the output bounds the
correlation. -/
theorem hybridCorrelation_zero_le : hybridCorrelation P y ψ 0 ≤ |(unif (Fin k → L)).ex fun a => sg (P (y ∘ a))| := by
  have fresh (a a' : Fin k → L) : hybridHyperedge 0 a a' = a' := rfl
  simp only [hybridCorrelation, fresh, Law.ex_const_mul]
  refine (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) ?_))
  exact abs_mean_at_most_one _ fun _ => abs_mean_at_most_one _ fun _ => abs_le.2 ⟨neg_one_le_sg _, sg_le_one _⟩

/-- The last hybrid is the correlation of the predictor with the output. -/
theorem hybridCorrelation_last :
    hybridCorrelation P y ψ k = (unif ((Fin k → L) × T)).ex fun w => sg (ψ w.1 w.2 + P (y ∘ w.1)) := by
  have whole (a a' : Fin k → L) : hybridHyperedge k a a' = a := funext fun l => ite_eq_left l.2
  simp only [hybridCorrelation, whole, Law.ex_const, ex_unif_pair, sg_add, ex_times_constant]

/-- One step of the hybrids, conditioned on the position v that the predictor sees in argument i. After the step the
output reads v as well, and before it the output reads an independent position. -/
theorem hybridCorrelation_step : hybridCorrelation P y ψ (i + 1) - hybridCorrelation P y ψ i =
    (unif L).ex fun v => voteSignal P y ψ i v * (sg (y v) - bias y) := by
  have after : hybridCorrelation P y ψ (i + 1) = (unif L).ex fun v => correlationGivenBit P y ψ i v (y v) := by
    rw [hybridCorrelation, ex_entry_first i]
    simp only [correlationGivenBit, meanPrediction, hybridHyperedge_succ, Function.comp_update]
  have before : hybridCorrelation P y ψ i = (unif L).ex fun v => referenceCorrelation P y ψ i v := by
    unfold hybridCorrelation referenceCorrelation
    rw [Law.ex_comm (unif L)]
    congr with a
    rw [ex_times_constant, ex_entry_first i]
    simp only [meanPrediction, hybridHyperedge_fresh]
  simp only [after, before, ← Law.ex_sub, correlationGivenBit_sub_reference]

/-- "Good guesses" in the proof of Lemma 15.15, with κ = k η. In some argument, a fraction η/8 of the positions has a
signal of at least η/8 in absolute value. -/
theorem exists_argument_with_signal [NeZero k] {η : ℝ} (positive : 0 < η) (keyUnbiased : |bias y| ≤ 1 / 2)
    (outputUnbiased : |(unif (Fin k → L)).ex fun a => sg (P (y ∘ a))| ≤ k * η / 2)
    (predicts : k * η ≤ (unif ((Fin k → L) × T)).ex fun w => sg (ψ w.1 w.2 + P (y ∘ w.1))) :
    ∃ i : Fin k, η / 8 ≤ (unif L).pr fun v => η / 8 ≤ |voteSignal P y ψ i v| := by
  -- The k steps gain k η / 2 in all, so one of them gains η / 2.
  have total : ∑ _ : Fin k, η / 2 ≤ ∑ i : Fin k, (hybridCorrelation P y ψ (i + 1) - hybridCorrelation P y ψ i) := by
    rw [← sum_range fun i => hybridCorrelation P y ψ (i + 1) - hybridCorrelation P y ψ i, sum_range_sub,
      hybridCorrelation_last, Fin.sum_const, nsmul_eq_mul]
    linarith [hybridCorrelation_zero_le P y ψ]
  obtain ⟨i, -, gain⟩ := exists_le_of_sum_le univ_nonempty total
  -- Then the signal is large on average, and as it is at most 1, it is often large.
  have average : η / 2 ≤ ((unif L).ex fun v => |voteSignal P y ψ i v|) * 2 := by
    rw [hybridCorrelation_step] at gain
    rw [← ex_times_constant]
    refine gain.trans (Law.ex_mono _ fun v => (le_abs_self _).trans ?_)
    rw [abs_mul]
    gcongr
    linarith [abs_sub (sg (y v)) (bias y), abs_le.2 ⟨neg_one_le_sg (y v), sg_le_one (y v)⟩]
  have often := ex_le_add_mul_pr (unif L) (a := η / 8) (by positivity) (abs_voteSignal_le_one P y ψ i)
  exact ⟨i, by linarith⟩

end

/-! ## A guess with a signal recovers the key -/

section
variable {k : ℕ} {H L T W : Type} (P : V k → F2) (x : H → L → F2) (b : H) (ψ : (Fin k → L) → T → F2)
  (i : Fin k) (v : L) (σ : F2)

/-- What is drawn for one vote: a sheet, a reference hyperedge, the block that argument i reads, and other coins W. -/
abbrev VoteDraw (H L W : Type) (k : ℕ) : Type := (SheetOf H L k × (Fin k → L)) × H × W

/-- The hyperedge that a vote takes from its sheet. -/
def votingHyperedge (o : VoteDraw H L W k) : Fin k → L := o.1.1 (votePattern b i o.2.1)

/-- The key bit on which the vote falls, as a block and a position in it. -/
def votedKeyBit (o : VoteDraw H L W k) : H × L := (o.2.1, votingHyperedge b i o i)

/-- The value of `vote` on the true outputs under x, for the guess (i, v, σ). Here h is the block that argument i reads,
a is the hyperedge from the sheet, and r is the reference hyperedge. -/
def voteUnderKey (h : H) (a r : Fin k → L) : (Fin k → L) × T × F2 → F2
  | (a', t, side) =>
    if side = 0 then P (fun l => x (votePattern b i h l) (a l)) + ψ (spliceGuess (i, v, 0) a' a) t + σ
    else P (x b ∘ r) + ψ (spliceGuess (i, v, 0) a' r) t + σ + 1

variable [Fintype L] [Nonempty L] [Finite T] [Nonempty T]

/-- The correlation of a vote with the key bit on which it falls, at position w of block h, is a multiple of the
signal. -/
theorem vote_correlation_eq (h : H) (w : L) :
    ((unif (Fin k → L)).ex fun a => (unif (Fin k → L)).ex fun r => (unif ((Fin k → L) × T × F2)).ex fun coins =>
      sg (voteUnderKey P x b ψ i v σ h (update a i w) r coins + x h w)) =
    sg σ * voteSignal P (x b) ψ i v * (1 - sg (x h w) * bias (x b)) / 2 := by
  have reads (a : Fin k → L) : (fun l => x (votePattern b i h l) (update a i w l)) = update (x b ∘ a) i (x h w) := by
    ext l
    by_cases moved : l = i <;> simp [votePattern, moved]
  -- Over the fair bit, the vote is half the difference between the two samples, as in the paper.
  have difference (a r a' : Fin k → L) (t : T) :
      ((unif F2).ex fun side => sg (voteUnderKey P x b ψ i v σ h (update a i w) r (a', t, side) + x h w)) =
      sg σ * sg (x h w) / 2 * (sg (ψ (spliceGuess (i, v, 0) a' a) t) * sg (P (update (x b ∘ a) i (x h w))) -
        sg (ψ (spliceGuess (i, v, 0) a' r) t) * sg (P (x b ∘ r))) := by
    simp only [ex_unif_F2, voteUnderKey, reads, spliceGuess_update, one_ne_zero, ite_true, ite_false, sg_add,
      show sg 1 = -1 from ite_eq_right one_ne_zero]
    ring
  calc _ = sg σ * sg (x h w) / 2 *
        (correlationGivenBit P (x b) ψ i v (x h w) - referenceCorrelation P (x b) ψ i v) := by
        simp only [ex_unif_pair, difference, Law.ex_const_mul, Law.ex_sub, ex_times_constant, Law.ex_const,
          correlationGivenBit, referenceCorrelation, meanPrediction]
    _ = _ := by
        rw [correlationGivenBit_sub_reference]
        linear_combination sg σ * voteSignal P (x b) ψ i v / 2 * sg_mul_self (x h w)

variable [Fintype H] [Nonempty H]

/-- A vote falls on each key bit with the same probability. Given that it falls on position w of block h, its hyperedge
reads w in argument i, and the other positions, the reference hyperedge and the other coins are still uniform. -/
theorem ex_given_vote_on_bit [Finite W] [Nonempty W] (h : H) (w : L) (φ : H → (Fin k → L) → (Fin k → L) → W → ℝ) :
    ((unif (VoteDraw H L W k)).ex fun o =>
      if votedKeyBit b i o = (h, w) then φ o.2.1 (votingHyperedge b i o) o.1.2 o.2.2 else 0) =
    1 / Fintype.card (H × L) *
      (unif (Fin k → L)).ex fun a => (unif (Fin k → L)).ex fun r => (unif W).ex (φ h (update a i w) r) := by
  let given (a : Fin k → L) : ℝ := if a i = w then (unif (Fin k → L)).ex fun r => (unif W).ex (φ h a r) else 0
  -- Condition on the block, forget the rest of the sheet, and condition on the position.
  calc _ = 1 / Fintype.card H * (law fun ξ : SheetOf H L k => ξ (votePattern b i h)).ex given := by
        simp only [ex_unif_pair, votedKeyBit, votingHyperedge, Prod.mk.injEq, ite_and, ex_fixed_condition,
          ex_only_at_point, Law.ex_const_mul]
        rfl
    _ = 1 / Fintype.card H * (unif (Fin k → L)).ex given := by rw [law_apply (K := fun _ => Fin k → L)]
    _ = _ := by
        rw [ex_entry_first i given]
        simp only [given, Function.update_self, ex_fixed_condition, ex_only_at_point, Fintype.card_prod, Nat.cast_mul]
        ring

/-- If the signal of a guess is at least 4γ and has the guessed sign, then each vote has correlation γ with its bit, and
the majorities give the key with probability 3/4. -/
theorem good_guess_recovers_key {n u : ℕ} {γ : ℝ} (positive : 0 < γ) (at_most_one : γ ≤ 1)
    (bits : Fintype.card H * Fintype.card L ≤ 2 ^ u) (votes : 2 * 2 ^ u * (u + 2 : ℝ) ≤ n * γ ^ 2)
    (unbiased : |bias (x b)| ≤ 1 / 2) (signal : 4 * γ ≤ sg σ * voteSignal P (x b) ψ i v) :
    3 / 4 ≤ (unif ((Fin n → SheetOf H L k × (Fin k → L)) × (Fin n → H × (Fin k → L) × T × F2))).pr fun ω =>
      majorityKey b ψ (i, v, σ) ω.1 (fun r => (sheetOutputs P x (ω.1 r).1, P (x b ∘ (ω.1 r).2))) ω.2 = x := by
  rw [← law_bijective (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => _) fun _ => _).bijective, pr_law]
  refine (all_majorities_right (n := n) (target := votedKeyBit b i) (x := fun p => x p.1 p.2)
    (value := fun o => voteUnderKey P x b ψ i v σ o.2.1 (votingHyperedge b i o) o.1.2 o.2.2)
    positive at_most_one (by rwa [Fintype.card_prod]) votes ?falls ?correlated).trans (Law.pr_mono _ ?same)
  case falls =>
    rintro ⟨h, w⟩
    rw [Law.pr_eq, ex_given_vote_on_bit b i h w fun _ _ _ _ => 1]
    simp only [Law.ex_const, mul_one]
  case correlated =>
    rintro ⟨h, w⟩
    have given := ex_given_vote_on_bit b i h w fun h' a r coins => sg (voteUnderKey P x b ψ i v σ h' a r coins + x h w)
    rw [vote_correlation_eq] at given
    have half : 1 / 2 ≤ 1 - sg (x h w) * bias (x b) := by
      obtain ⟨lower, upper⟩ := abs_le.1 unbiased
      unfold sg
      split_ifs <;> linarith
    refine le_of_le_of_eq ?_ (Eq.trans given.symm (by congr!))
    gcongr
    nlinarith
  case same =>
    intro ω right
    ext h w
    rw [← right (h, w)]
    simp only [majorityOnBit, votedKeyBit, Prod.mk.injEq]
    rfl

end

/-- **The votes recover the key.** A random guess has the right argument, a position with a large signal, and the sign
of that signal with probability 1/k · κ/(8k) · 1/2. -/
theorem votes_recover_key : VotesRecoverKey := by
  intro H L T _ _ _ _ _ _ k n u _ P x b ψ κ κ_pos bits votes keyUnbiased outputUnbiased predicts
  have k_pos : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  obtain ⟨η, η_pos, rfl⟩ : ∃ η > 0, κ = k * η := ⟨κ / k, by positivity, by field_simp⟩
  have enough : 2 * 2 ^ u * (u + 2 : ℝ) ≤ n * (η / 32) ^ 2 :=
    le_of_mul_le_mul_left (by linarith) (show (0 : ℝ) < 2 ^ 10 * k ^ 2 by positivity)
  rw [show k * η / (16 * k ^ 2) = 1 / k * (η / 8 * (1 / 2)) by field_simp; ring]
  -- Guess the argument.
  obtain ⟨i, manyPositions⟩ := exists_argument_with_signal P (x b) ψ η_pos keyUnbiased outputUnbiased predicts
  refine mul_le_pr_pair (G := (· = i)) (by positivity) (by simp [pr_unif_eq]) ?_
  rintro i rfl
  -- Guess the position.
  refine mul_le_pr_pair (by norm_num) manyPositions fun v large => ?_
  have small := abs_voteSignal_le_one P (x b) ψ i v
  -- Guess the sign.
  obtain ⟨σ, sign⟩ : ∃ σ, sg σ * voteSignal P (x b) ψ i v = |voteSignal P (x b) ψ i v| := by
    obtain same | opposite := abs_choice (voteSignal P (x b) ψ i v)
    exacts [⟨0, by simp [sg, same]⟩, ⟨1, by simp [sg, opposite]⟩]
  refine le_trans (by simp [pr_unif_eq]) (Law.pr_mono _ (E := (· = σ)) ?_)
  rintro σ rfl
  exact good_guess_recovers_key P x b ψ i v σ (by positivity) (by linarith) bits enough keyUnbiased (by linarith)

end AnyPredicate
