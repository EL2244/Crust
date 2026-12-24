import ThreeXors.ThreeObjects.InvertingToDistinguishing.DistinguisherToPredictor
import ThreeXors.ThreeObjects.InvertingToDistinguishing.NestedAveraging
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PredictingOneSummand
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # One good block gives the whole key (Section 15.6)

Call a block of the key good if the distinguisher for sums of outputs works on it, and it is nearly unbiased. Many
blocks are good (`many_blocks_are_good`).

An attempt that picks a good block predicts a sum (Lemma 15.13), then one output (Lemma 15.14), and then lets the
samples vote (Lemma 15.15). Often it finds the whole key (`candidate_right_of_good_block`). Samples are scarce and coins
are cheap, so "often" comes with two probabilities, of which only the one for the samples has to be large. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke KeySearch Finset Pke.Keys
open Prediction (mul_le_pr_pair)
variable {u j k c m n ρ E R Λ : ℕ} {δ : ℝ}

/-- An event holds (p, q)-often (Section 15.2): for a fraction p of the samples y, it holds for a fraction q of the
coins. -/
def HoldsOftenOver {Y C : Type} [Finite Y] [Nonempty Y] [Finite C] [Nonempty C] (p q : ℝ)
    (event : Y → C → Prop) : Prop :=
  p ≤ (unif Y).pr fun y => q ≤ (unif C).pr (event y)

/-! ## Good blocks -/

/-- The advantage of the distinguisher A on m sums of c outputs, when the key is fixed to y. -/
def advantageOnBlock (P : V k → F2) (A : (Fin m → Fin c → Hyperedge u k) × V m → F2) (y : Key u) : ℝ :=
  |((unif (Fin m → Fin c → Hyperedge u k)).pr fun W => A (W, fun l => ∑ i, edgeOutput P y (W l i)) = 1) -
    (unif ((Fin m → Fin c → Hyperedge u k) × V m)).pr fun ω => A ω = 1|

/-- A block is good if A keeps half of its advantage δ on it, and its bias is at most κ/(2k). Here κ = 1/(32Λ) is the
correlation that the XOR lemma will give. -/
def IsGoodKeyBlock (P : V k → F2) (A : (Fin m → Fin c → Hyperedge u k) × V m → F2) (δ : ℝ) (Λ : ℕ) (y : Key u) : Prop :=
  δ / 2 ≤ advantageOnBlock P A y ∧ |bias y| ≤ 1 / (64 * k * Λ)

/-- A fraction δ/4 of the blocks is good: A works on a fraction δ/2, and at most δ/4 are too biased. -/
theorem many_blocks_are_good [NeZero k] [NeZero Λ] (biasBounds : BiasBounds) {P : V k → F2}
    {A : (Fin m → Fin c → Hyperedge u k) × V m → F2} (δ_pos : 0 < δ) (long : 2 ^ 14 * k ^ 2 * Λ ^ 2 ≤ δ * 2 ^ u)
    (distinguishes : δ ≤
      |((unif ((Fin m → Fin c → Hyperedge u k) × Key u)).pr fun ω =>
          A (ω.1, fun l => ∑ i, edgeOutput P ω.2 (ω.1 l i)) = 1) -
        (unif ((Fin m → Fin c → Hyperedge u k) × V m)).pr fun ω => A ω = 1|) :
    δ / 4 ≤ (unif (Key u)).pr (IsGoodKeyBlock P A δ Λ) := by
  have k_pos := NeZero.pos k
  have Λ_pos := NeZero.pos Λ
  have works : δ / 2 ≤ (unif (Key u)).pr fun y => δ / 2 ≤ advantageOnBlock P A y :=
    Prediction.advantage_on_many_keys _ (Law.pr_nonneg ..) (Law.pr_le_one ..) δ_pos distinguishes
  have biased : ((unif (Key u)).pr fun y => 1 / (64 * k * Λ) < |bias y|) ≤ δ / 4 :=
    calc _ ≤ 1 / (2 ^ u * (1 / (64 * k * Λ : ℝ)) ^ 2) := biasBounds.1 u _ (by positivity)
      _ = 2 ^ 14 * k ^ 2 * Λ ^ 2 / 2 ^ u / 4 := by field_simp; norm_num
      _ ≤ δ / 4 := by gcongr; rwa [div_le_iff₀ (by positivity)]
  have split : ((unif (Key u)).pr fun y => δ / 2 ≤ advantageOnBlock P A y) ≤
      (unif (Key u)).pr (IsGoodKeyBlock P A δ Λ) + (unif (Key u)).pr fun y => 1 / (64 * k * Λ) < |bias y| :=
    (Law.pr_mono _ fun y large => (le_or_gt ..).imp_left (And.intro large)).trans (Law.pr_or_le ..)
  linarith

/-! ## One attempt -/

/-- The outputs under the key x at the hyperedges of a batch. All but those of the sheets are read in the block b. -/
def outputsOfBatch {M : ℕ} (P : V k → F2) (x : V j → Key u) (b : V j) (batch : BatchHyperedges u j k c m M n) :
    BatchOutputs j k c m M n :=
  (fun l i => edgeOutput P (x b) (batch.1 l i), fun i l => edgeOutput P (x b) (batch.2.1 i l),
    fun r => (sheetOutputs P x (batch.2.2 r).1, edgeOutput P (x b) (batch.2.2 r).2))

/-- The conditions on the sizes of one attempt, for a distinguisher with advantage δ on m sums of c outputs. The numbers
ρ², E and n are the paper's r, η₀ and N. -/
structure SizesOfAttempt (u j k c m n ρ E R Λ : ℕ) (δ : ℝ) : Prop where
  /-- Λ measures what the XOR lemma loses. -/
  loss : 2 ^ c * ρ ^ 2 = Λ
  /-- Its lists are long enough for the correlation δ/(4m). -/
  lists : 4 * m < δ * ρ ^ c
  /-- It has enough scales for rounding. -/
  scales : 128 * Λ * m ^ 2 ≤ δ ^ 2 * 4 ^ E
  /-- It has enough thresholds for rounding. -/
  thresholds : 64 * Λ ≤ R
  /-- There are enough votes for the correlation 1/(32Λ). -/
  votes : 2 ^ 21 * k ^ 2 * 2 ^ (u + j) * (u + j + 2) * Λ ^ 2 ≤ n

/-- The fraction of the coins with which an attempt succeeds on a useful batch. All that matters is that it is an
inverse polynomial. -/
def winningCoinFraction (k c m E Λ : ℕ) (δ : ℝ) : ℝ := δ ^ 3 / (2 ^ 27 * m ^ 4 * Λ ^ 3 * 2 ^ c * c * E * k ^ 2)

/-- **The success probability of one attempt.** If the block b of the key x is good, then a fraction δ/(256Λ) of the
batches is useful: with an inverse polynomial fraction of the coins, its candidate is the whole key. -/
theorem candidate_right_of_good_block [NeZero k] [NeZero c] [NeZero m] [NeZero ρ] [NeZero E] [NeZero R] [NeZero Λ]
    (biasBounds : BiasBounds) (votesRecover : VotesRecoverKey) {P : V k → F2} (balanced : BalancedPredicate P)
    (δ_pos : 0 < δ) (sizes : SizesOfAttempt u j k c m n ρ E R Λ δ)
    {A : (Fin m → Fin c → Hyperedge u k) × V m → F2} {x : V j → Key u} {b : V j} (good : IsGoodKeyBlock P A δ Λ (x b)) :
    HoldsOftenOver (δ / (256 * Λ)) (winningCoinFraction k c m E Λ δ)
      fun (batch : BatchHyperedges u j k c m (ρ ^ 2) n) (coins : AttemptCoins u j k c m n E R) =>
        candidateOfBatch Λ A b coins (batch, outputsOfBatch P x b batch) = x := by
  obtain ⟨works, unbiased⟩ := good
  have k_pos := NeZero.pos k
  have c_pos := NeZero.pos c
  have m_pos := NeZero.pos m
  have E_pos := NeZero.pos E
  have Λ_pos := NeZero.pos Λ
  -- Step 1. The distinguisher often gives a predictor for a sum, with correlation δ/(4m).
  have predictSum := Prediction.distinguisher_gives_predictor (Fin c → Hyperedge u k) m
    (fun a => ∑ i, edgeOutput P (x b) (a i)) A (δ / 2) (by positivity) works
  -- Step 2. Any such predictor h often gives a predictor for one output, with correlation 1/(32Λ).
  have loss : (2 ^ c * ρ ^ 2 : ℝ) = Λ := by exact_mod_cast sizes.loss
  have lists : 1 < δ / 2 / (2 * m) * ρ ^ c := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith [sizes.lists]
  have scales : 8 * Λ ≤ (δ / 2 / (2 * m)) ^ 2 * 4 ^ E := Prediction.enough_rounding_scales (by positivity) sizes.scales
  have predictOutput (h) := Prediction.xor_lemma_with_few_samples (Hyperedge u k) c ρ E R (edgeOutput P (x b)) h
    (δ / 2 / (2 * m)) (NeZero.pos ρ) (by positivity) lists (loss ▸ scales) (sizes.loss ▸ sizes.thresholds)
  rw [loss, sizes.loss] at predictOutput
  -- Step 3. Any such predictor ψ often gives the key. Only here do we use that the predicate is balanced.
  have keyUnbiased : |bias (x b)| ≤ 1 / 2 :=
    unbiased.trans (one_div_le_one_div_of_le two_pos (by norm_cast; nlinarith))
  have outputUnbiased : |(unif (Hyperedge u k)).ex fun a => Prediction.sg (edgeOutput P (x b) a)| ≤ 1 / (32 * Λ) / 2 :=
    calc _ ≤ k * |bias (x b)| := biasBounds.2.1 u k P (x b) balanced
      _ ≤ k * (1 / (64 * k * Λ)) := by gcongr
      _ = _ := by field_simp; norm_num
  have votes : 2 ^ 11 * k ^ 2 * 2 ^ (u + j) * ((u + j : ℕ) + 2 : ℝ) ≤ n * (1 / (32 * Λ)) ^ 2 :=
    calc _ = (2 ^ 21 * k ^ 2 * 2 ^ (u + j) * (u + j + 2) * Λ ^ 2 : ℕ) * (1 / (32 * Λ) : ℝ) ^ 2 := by
          push_cast; field_simp; norm_num
      _ ≤ _ := by gcongr; exact sizes.votes
  have electKey (ψ) := votesRecover (V j) (V u) (Fin R) k n (u + j) P x b ψ (1 / (32 * Λ)) (by positivity)
    (by simp [pow_add, mul_comm]) votes keyUnbiased outputUnbiased
  -- The steps use separate samples and coins, so their probabilities multiply, up to small losses.
  have coinFraction : winningCoinFraction k c m E Λ δ = δ / 2 / (4 * m ^ 2) * (1 / (8 * Λ)) / 2 *
      ((δ / 2 / (2 * m)) ^ 2 / (16 * Λ * 2 ^ c * c * E) * (1 / (32 * Λ) / (16 * k ^ 2))) / 4 * (1 / 2) := by
    rw [winningCoinFraction]; field_simp; norm_num
  rw [coinFraction, Prediction.useful_batch_fraction_eq (by positivity)]
  refine mul_le_pr_pair (by positivity) predictSum fun W useful => ?_
  let h := Prediction.hybridPredictor A W fun l => ∑ i, edgeOutput P (x b) (W l i)
  refine Prediction.often_through_stages _ _
    (fun rest coins => candidateOfBatch Λ A b coins ((W, rest), outputsOfBatch P x b (W, rest)) = x)
    (by positivity) (by positivity) (by positivity) (by positivity)
    useful (fun ω₁ => predictOutput (h ω₁)) fun ω₁ y ω₂ predicts => ?_
  have elected := electKey (Prediction.summandPredictor Λ (h ω₁) y (fun i l => edgeOutput P (x b) (y i l)) ω₂) predicts
  exact elected

end AnyPredicate
