import ThreeXors.Background.Probability.AveragingOverSecondComponent
import ThreeXors.Background.Probability.UniformPairsAndRestrictions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples
import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits

/-! # Labels from neighboring positions

This is the construction of Section 3, in the form that Lemma 16.3 gives it for any predicate. We want hidden bits with
two labels each. The label that a bit selects should be a known function of the hidden bits, and the other one uniform.

A hidden bit c is the difference of two neighboring key bits. A secret coin σ decides which of the two an output of
Goldreich's function reads, so the output is y = p + R σ c. Here p is its value at the first of the two positions, and R
says whether the predicate is sensitive to this argument. Both are known functions of the key. In Section 3 the argument
enters by an XOR, so R = 1 and one output suffices. In general we set aside g outputs for each bit of each label, enough
for one of them to have R = 1.

* A bit of the label for 0 is the sum of its outputs. If c = 0 this is the sum of the p, and if c = 1 a coin masks it.
* A bit of the label for 1 is a fresh bit μ, and we publish h = μ + y + σ for each of its outputs. If c = 0 the coins
  hide μ. If c = 1 the coin cancels wherever R = 1, and then μ = h + p.

This file has Steps 1 and 2 of the lemma's proof, and `HardnessOfHiddenBits` has the rest. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke KeySearch SampleTests Finset Pke.Keys

/-! ## Labels from outputs of the form p + R σ c

The hidden bits are indexed by I, and the bits of a label by J. -/

/-- (i, j, b, t) stands for output t of those set aside for bit j of the label that hidden bit i has for the value b. -/
abbrev LabelOutput (I J : Type) (g : ℕ) : Type := I × J × F2 × Fin g

/-- The secret coins: σ for each output, and μ for each bit of each label for 1. -/
abbrev LabelCoins (I J : Type) (g : ℕ) : Type := (LabelOutput I J g → F2) × (I × J → F2)

section
variable {I J : Type} {g : ℕ}

/-- The outputs y, after the coins σ have moved some of them to the neighboring position. -/
def movedOutputs (p R : LabelOutput I J g → F2) (c : I → F2) (σ : LabelOutput I J g → F2) : LabelOutput I J g → F2 :=
  fun r => p r + R r * (σ r * c r.1)

/-- The two labels of each hidden bit: the sum of the outputs for b = 0, and μ for b = 1. They are made without knowing
which of them is selected. -/
def bothLabels (y : LabelOutput I J g → F2) (coins : LabelCoins I J g) : I → F2 → J → F2 :=
  fun i b j => (b + 1) * (∑ t, y (i, j, 0, t)) + b * coins.2 (i, j)

/-- The public bits h = μ + y + σ. -/
def maskedLabelBits (y : LabelOutput I J g → F2) (coins : LabelCoins I J g) : I × J × Fin g → F2 :=
  fun q => coins.2 (q.1, q.2.1) + y (q.1, q.2.1, 1, q.2.2) + coins.1 (q.1, q.2.1, 1, q.2.2)

/-- The selected labels, computed without the coins: the sum of the p if c = 0, and the OR of the bits R (h + p) if
c = 1. -/
def selectedLabels (p R : LabelOutput I J g → F2) (h : I × J × Fin g → F2) (c : I → F2) : I → J → F2 :=
  fun i j => (c i + 1) * (∑ t, p (i, j, 0, t)) +
    c i * (1 + ∏ t, (1 + R (i, j, 1, t) * (h (i, j, t) + p (i, j, 1, t))))

/-- Each bit of each label has an output that is sensitive to its coin. -/
abbrev HasSensitiveOutputs (R : LabelOutput I J g → F2) : Prop := ∀ i j b, ∃ t, R (i, j, b, t) = 1

/-- **The selected label is a known function of the hidden bits.** -/
theorem bothLabels_selected {p R : LabelOutput I J g → F2} {c : I → F2} (sensitive : HasSensitiveOutputs R)
    (coins : LabelCoins I J g) (i : I) :
    bothLabels (movedOutputs p R c coins.1) coins i (c i) =
      selectedLabels p R (maskedLabelBits (movedOutputs p R c coins.1) coins) c i := by
  funext j
  obtain hc | hc := F2.eq_zero_or_one (c i)
  · -- The two key bits are equal, so the coins have no effect.
    simp [bothLabels, selectedLabels, movedOutputs, hc]
  · -- They differ, so the coin in a sensitive output cancels the coin in h.
    have cancels (t : Fin g) :
        R (i, j, 1, t) * (maskedLabelBits (movedOutputs p R c coins.1) coins (i, j, t) + p (i, j, 1, t)) =
          R (i, j, 1, t) * coins.2 (i, j) := by
      have : ∀ R μ p σ : F2, R * (μ + (p + R * σ) + σ + p) = R * μ := by decide
      simp only [maskedLabelBits, movedOutputs, hc, mul_one, this]
    -- Some output is sensitive, so the OR is μ.
    have or_eq : 1 + ∏ t, (1 + R (i, j, 1, t) * coins.2 (i, j)) = coins.2 (i, j) := by
      obtain ⟨t, ht⟩ := sensitive i j 1
      obtain hμ | hμ := F2.eq_zero_or_one (coins.2 (i, j))
      · simp [hμ, CharTwo.add_self_eq_zero]
      · rw [prod_eq_zero (mem_univ t) (by rw [ht, hμ]; rfl), hμ, add_zero]
    simp only [bothLabels, selectedLabels, hc, cancels, or_eq, CharTwo.add_self_eq_zero, zero_mul]

/-- A change of the coins that adds d to the labels that are not selected. If c = 0 it adds d to μ and to the coins that
mask μ. If c = 1 it adds d to the coin of one output τ of the label for 0. -/
def coinShift (c : I → F2) (τ : I → J → Fin g) (d : I → J → F2) : LabelCoins I J g :=
  (fun (i, j, b, t) => if c i = 0 then b * d i j else if b = 0 ∧ t = τ i j then d i j else 0,
    fun (i, j) => if c i = 0 then d i j else 0)

/-- This change does not show in the public bits. -/
theorem maskedLabelBits_coinShift (p R : LabelOutput I J g → F2) (c : I → F2) (τ : I → J → Fin g)
    (coins : LabelCoins I J g) (d : I → J → F2) :
    maskedLabelBits (movedOutputs p R c (coins + coinShift c τ d).1) (coins + coinShift c τ d) =
      maskedLabelBits (movedOutputs p R c coins.1) coins := by
  funext ⟨i, j, t⟩
  obtain hc | hc := F2.eq_zero_or_one (c i)
  · have : ∀ μ p σ d : F2, μ + d + p + (σ + d) = μ + p + σ := by decide
    simp [maskedLabelBits, movedOutputs, coinShift, hc, this]
  · simp [maskedLabelBits, movedOutputs, coinShift, hc]

/-- If the outputs τ are sensitive, then it adds d to the labels that are not selected and keeps the others. -/
theorem bothLabels_coinShift (p : LabelOutput I J g → F2) {R : LabelOutput I J g → F2} (c : I → F2)
    {τ : I → J → Fin g} (sensitive : ∀ i j, R (i, j, 0, τ i j) = 1) (coins : LabelCoins I J g) (d : I → J → F2)
    (i : I) (b : F2) :
    bothLabels (movedOutputs p R c (coins + coinShift c τ d).1) (coins + coinShift c τ d) i b =
      bothLabels (movedOutputs p R c coins.1) coins i b + if b = c i then 0 else d i := by
  funext j
  have outputs (t : Fin g) : movedOutputs p R c (coins + coinShift c τ d).1 (i, j, 0, t) =
      movedOutputs p R c coins.1 (i, j, 0, t) + if t = τ i j then c i * d i j else 0 := by
    obtain hc | hc := F2.eq_zero_or_one (c i) <;> by_cases ht : t = τ i j <;>
      simp [movedOutputs, coinShift, hc, ht, sensitive, add_assoc]
  simp only [Pi.add_apply, bothLabels, outputs, sum_add_distrib]
  obtain hc | hc := F2.eq_zero_or_one (c i) <;> obtain rfl | rfl := F2.eq_zero_or_one b <;>
    simp [coinShift, hc, CharTwo.add_self_eq_zero]

/-- **Step 1: the other label is uniform,** even given the public bits. In `plant₂ G c Z` the labels that c selects are
G, and the others are taken from Z. -/
theorem bothLabels_planted [Finite I] [Finite J] {p R : LabelOutput I J g → F2} {c : I → F2}
    (sensitive : HasSensitiveOutputs R) :
    (law fun coins : LabelCoins I J g =>
      letI y := movedOutputs p R c coins.1
      (maskedLabelBits y coins, bothLabels y coins)) =
    law fun q : LabelCoins I J g × (I → F2 → J → F2) =>
      letI h := maskedLabelBits (movedOutputs p R c q.1.1) q.1
      (h, plant₂ (selectedLabels p R h c) c q.2) := by
  choose τ hτ using fun i j => sensitive i j 0
  -- Uniform coins stay uniform under a shift, and a shift moves the other labels anywhere.
  have planted := law_plant₂_of_shift (Ω := LabelCoins I J g) (x := c)
    (F := fun coins => maskedLabelBits (movedOutputs p R c coins.1) coins)
    (Y := fun coins => bothLabels (movedOutputs p R c coins.1) coins)
    (coinShift c τ) (maskedLabelBits_coinShift p R c τ) (bothLabels_coinShift p c hτ)
  simpa only [bothLabels_selected sensitive] using planted

end

/-! ## Goldreich's function has such outputs

Q is the predicate, with the argument that the coin moves written last. The key is x, its positions are numbered by e,
and a lists the other positions of each output. -/

variable {u k g G : ℕ} {J : Type}

/-- The neighbor of a position, cyclically. -/
def nextPosition (i : Fin (2 ^ u)) : Fin (2 ^ u) := ⟨(i.1 + 1) % 2 ^ u, Nat.mod_lt _ (Nat.two_pow_pos u)⟩

/-- Different positions have different neighbors. -/
theorem nextPosition_injective : Function.Injective (nextPosition (u := u)) := fun i i' h =>
  Fin.ext ((Nat.ModEq.add_right_cancel' 1 (congrArg Fin.val h)).eq_of_lt_of_lt i.2 i'.2)

/-- For each output, the k positions that the coin does not move. -/
abbrev OtherPositions (u k : ℕ) (J : Type) (g : ℕ) : Type := LabelOutput (Fin (2 ^ u)) J g → Hyperedge u k

/-- The bits p: the outputs if no coin moves them. -/
def unmovedOutputs (Q : V k → F2 → F2) (e : Fin (2 ^ u) ≃ V u) (x : Key u) (a : OtherPositions u k J g) :
    LabelOutput (Fin (2 ^ u)) J g → F2 :=
  fun r => Q (fun l => x (a r l)) (x (e r.1))

/-- The bits R: whether flipping the last argument flips the output. -/
def outputSensitivity (Q : V k → F2 → F2) (x : Key u) (a : OtherPositions u k J g) :
    LabelOutput (Fin (2 ^ u)) J g → F2 :=
  fun r => Q (fun l => x (a r l)) 0 + Q (fun l => x (a r l)) 1

/-- The published outputs are sorted by their last position, with G for each. For the hidden bit i we take one at the
position i + σ, and ι sees to it that it is unused. -/
def chosenOutput (e : Fin (2 ^ u) ≃ V u) (ι : F2 × J × F2 × Fin g ↪ Fin G) (σ : LabelOutput (Fin (2 ^ u)) J g → F2)
    (r : LabelOutput (Fin (2 ^ u)) J g) : V u × Fin G :=
  (e (if σ r = 0 then r.1 else nextPosition r.1), ι (σ r, r.2))

/-- No output is chosen twice. So the other positions of the chosen outputs are uniform, whatever the coins. -/
theorem chosenOutput_injective (e : Fin (2 ^ u) ≃ V u) (ι : F2 × J × F2 × Fin g ↪ Fin G)
    (σ : LabelOutput (Fin (2 ^ u)) J g → F2) : Function.Injective (chosenOutput e ι σ) := by
  intro r r' h
  simp only [chosenOutput, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨position, coin, number⟩ := h
  refine Prod.ext ?_ number
  rw [coin] at position
  split_ifs at position
  exacts [position, nextPosition_injective position]

/-- A function of one bit is affine. -/
theorem affine_in_one_bit (φ : F2 → F2) (b : F2) : φ b = φ 0 + (φ 0 + φ 1) * b := by
  obtain rfl | rfl := F2.eq_zero_or_one b <;> simp [CharTwo.add_cancel_left]

/-- **The chosen outputs are y = p + R σ c,** where c is the difference of the two neighboring key bits. -/
theorem chosenOutput_eq_moved (Q : V k → F2 → F2) (e : Fin (2 ^ u) ≃ V u) (ι : F2 × J × F2 × Fin g ↪ Fin G)
    (σ : LabelOutput (Fin (2 ^ u)) J g → F2) (x : Key u) (a : OtherPositions u k J g) :
    (fun r => Q (fun l => x (a r l)) (x (chosenOutput e ι σ r).1)) =
      movedOutputs (unmovedOutputs Q e x a) (outputSensitivity Q x a) (keyDifferences e x) σ := by
  funext r
  obtain hσ | hσ := F2.eq_zero_or_one (σ r)
  · simp [chosenOutput, movedOutputs, unmovedOutputs, hσ]
  · have move (φ : F2 → F2) (b b' : F2) : φ b' = φ b + (φ 0 + φ 1) * (b + b') := by
      rw [affine_in_one_bit φ b, affine_in_one_bit φ b', mul_add, add_assoc, CharTwo.add_cancel_left]
    simp only [chosenOutput, movedOutputs, hσ, one_ne_zero, ite_false, one_mul]
    exact move (Q fun l => x (a r l)) _ _

/-! ## Sensitive outputs are plentiful

Q is sensitive to its last argument when the others have the values w. -/

/-- Under a key that is not too biased, an output reads w with probability at least 4^-k. So g outputs all miss w with
probability at most 2^-B. -/
theorem pr_all_miss_pattern (hB : BiasBounds) [Fintype J] {B : ℕ} (w : V k) (hg : 4 ^ k * B ≤ g) {x : Key u}
    (hx : |bias x| ≤ 1 / 2) (i : Fin (2 ^ u)) (j : J) (b : F2) :
    ((unif (OtherPositions u k J g)).pr fun a => ∀ t, (fun l => x (a (i, j, b, t) l)) ≠ w) ≤ (1 / 2) ^ B := by
  have distinct : Function.Injective fun t : Fin g => (i, j, b, t) := fun _ _ h => by simpa using h
  suffices ((unif (Fin g → Hyperedge u k)).pr fun a => ∀ t, (fun l => x (a t l)) ≠ w) ≤ (1 / 2) ^ B by
    rwa [← law_restrict distinct, pr_law] at this
  rw [pr_unif_forall fun a : Hyperedge u k => (fun l => x (a l)) ≠ w, Law.pr_not, Fintype.card_fin]
  refine Prediction.miss_pow_le_half_pow (Law.pr_le_one _ _) ?_
  calc (B : ℝ) = 4 ^ k * B * (1 / 4 ^ k) := by field_simp
    _ ≤ _ := mul_le_mul (mod_cast hg) (hB.2.2 u k x w hx) (by positivity) g.cast_nonneg

/-- **Step 2.** With probability at least 7/8, each bit of each label has a sensitive output. -/
theorem pr_not_hasSensitiveOutputs (hB : BiasBounds) [Fintype J] {B : ℕ} (Q : V k → F2 → F2) (w : V k)
    (hw : Q w 0 ≠ Q w 1) (hu : 7 ≤ u) (hg : 4 ^ k * B ≤ g) (hJ : 32 * (2 ^ u * Fintype.card J) ≤ 2 ^ B) :
    ((unif (OtherPositions u k J g × Key u)).pr fun ω => ¬HasSensitiveOutputs (outputSensitivity Q ω.2 ω.1)) ≤
      1 / 8 := by
  -- Few keys are biased.
  have biased : ((unif (Key u)).pr fun x => 1 / 2 < |bias x|) ≤ 1 / 16 :=
    calc _ ≤ (1 / (2 ^ u * (1 / 2) ^ 2) : ℝ) := hB.1 u (1 / 2) (by norm_num)
      _ ≤ 1 / (2 ^ 7 * (1 / 2) ^ 2) := by gcongr; norm_num
      _ ≤ _ := by norm_num
  -- For any other key, take a union bound over the bits of all labels.
  have unbiased (x : Key u) (hx : ¬1 / 2 < |bias x|) :
      ((unif (OtherPositions u k J g)).pr fun a => ¬HasSensitiveOutputs (outputSensitivity Q x a)) ≤ 1 / 16 :=
    calc _ ≤ (unif (OtherPositions u k J g)).pr fun a =>
            ∃ q : Fin (2 ^ u) × J × F2, ∀ t, (fun l => x (a (q.1, q.2.1, q.2.2, t) l)) ≠ w := by
          refine Law.pr_mono _ fun a missing => ?_
          contrapose! missing
          have flips : Q w 0 + Q w 1 = 1 := F2.eq_one_of_ne_zero (mt CharTwo.add_eq_zero.1 hw)
          exact fun i j b => (missing (i, j, b)).imp fun t reads => by rw [outputSensitivity, reads, flips]
      _ ≤ Fintype.card (Fin (2 ^ u) × J × F2) * (1 / 2) ^ B :=
          Law.pr_exists_le_card_mul_const _ fun q => pr_all_miss_pattern hB w hg (not_lt.1 hx) q.1 q.2.1 q.2.2
      _ ≤ 1 / 16 := by
          have : (32 : ℝ) * (2 ^ u * Fintype.card J) ≤ 2 ^ B := mod_cast hJ
          rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
          simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
          push_cast
          linarith
  rw [pr_pair_eq_ex_snd]
  exact (Law.ex_le_add_pr _ (by norm_num) (fun _ => Law.pr_le_one _ _) unbiased).trans (by linarith)

/-- If two experiments succeed equally often whenever their common data x is not bad, then a bound for one of them holds
for the other, up to the probability of bad data. -/
theorem pr_le_add_pr_bad_data {X C U : Type} [Finite X] [Nonempty X] [Finite C] [Nonempty C] [Finite U] [Nonempty U]
    (E : (X × C) × U → Prop) (F : X × C → Prop) (bad : X → Prop) {a : ℝ}
    (h : ∀ x, ¬bad x → ((unif (C × U)).pr fun q => E ((x, q.1), q.2)) = (unif C).pr fun c => F (x, c))
    (hF : ∀ c, ((unif X).pr fun x => F (x, c)) ≤ a) : (unif ((X × C) × U)).pr E ≤ a + (unif X).pr bad :=
  calc (unif ((X × C) × U)).pr E
      = (unif X).ex fun x => (unif (C × U)).pr fun q => E ((x, q.1), q.2) := by simp only [pr_unif_prod, ex_unif_pair]
    _ ≤ (unif X).ex fun x => ((unif C).pr fun c => F (x, c)) + if bad x then 1 else 0 := by
        refine Law.ex_mono _ fun x => ?_
        split_ifs with hx
        · exact le_add_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _)
        · rw [h x hx, add_zero]
    _ = (unif (X × C)).pr F + (unif X).pr bad := by rw [Law.ex_add, ← Law.pr_eq, pr_unif_prod]
    _ ≤ a + (unif X).pr bad := by rw [pr_pair_eq_ex_snd]; exact add_le_add (Law.ex_le_const _ hF) le_rfl

/-! The project `block-ciphers` uses these short names. -/

alias lk_q1 := affine_in_one_bit
@[reducible] alias LkIx := LabelOutput
@[reducible] alias LkCn := LabelCoins
@[reducible] alias lkS := maskedLabelBits
@[reducible] alias lkT := bothLabels
@[reducible] alias lkY := movedOutputs
@[reducible] alias lkF := selectedLabels
alias lk_plant := bothLabels_planted
alias lk_mix := pr_le_add_pr_bad_data

end AnyPredicate
