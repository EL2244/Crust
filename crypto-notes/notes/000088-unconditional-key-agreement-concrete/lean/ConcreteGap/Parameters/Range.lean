import ConcreteGap.Parameters.Scaling
import ConcreteGap.Parameters.Gap
import ConcreteGap.Extraction.Code.RowLoss
import ConcreteGap.Extraction.Irreducible

/-!
# One check for a range of sizes

`Range.Passes` lists the inequalities that a set of parameters has to satisfy at the two ends of its range. They are
inequalities between rational numbers, and the kernel decides them.
-/

noncomputable section
namespace ConcreteGap
open Complexity Circuit Layout Parameters Finset

/-- The modulus is `X²ᵈ + Xᵈ + 1` for a power of three `d`, or passes Rabin's test. -/
def Modulus.Certified (P : Modulus) : Prop := (∃ h < 14, P = .cyclotomic (3 ^ h)) ∨ P.check = true

instance (P : Modulus) : Decidable P.Certified := by unfold Modulus.Certified; infer_instance

theorem Modulus.Certified.isField {P : Modulus} (h : P.Certified) : P.IsField :=
  h.elim (fun ⟨h, _, same⟩ => same ▸ Modulus.isField_cyclotomic h) Modulus.isField_of_check

instance (L : Layout) : Decidable L.Valid :=
  decidable_of_iff ((∀ j < L.K, 0 < L.depth j ∧ 2 ^ L.depth j ∣ L.columns ∧ (L.label j).length ≤ 2) ∧
      (∀ y ∈ L.classes, ∀ z ∈ L.classes, y <:+ z → y = z) ∧ ∀ j < L.K, ∀ k < j, L.word k = L.word j →
        ∃ l < (L.label j).length, l < (L.label k).length ∧ (L.label j).getD l 0 ≠ (L.label k).getD l 0) <| by
    simp only [classes, forall_mem_image, mem_range]
    exact ⟨fun ⟨h, leaves, labels⟩ => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2.1, fun j hj => (h j hj).2.2, leaves, labels⟩,
      fun h => ⟨fun j hj => ⟨h.1 j hj, h.2 j hj, h.3 j hj⟩, h.4, h.5⟩⟩

instance (L : Layout) : Decidable L.Wired := by unfold Wired; infer_instance

/-- Parameters for the sizes from `low` to `high`, with the numbers that their analysis uses. -/
structure Range where
  (low high : ℕ)
  gap : ℚ
  /-- The parameters, apart from the number of columns. -/
  base : Parameters
  /-- The number of runs of columns at the size `low`. -/
  runs : ℕ
  /-- The constants of the code. -/
  (e : ℕ) (Υ : ℚ)
  /-- The constants of the cut. -/
  (c Λ : ℚ)
  /-- Bounds on `Λ` and on the adversary's gates, divided by the length of the string. -/
  (variance S : ℚ)
  /-- A stage expects to sample `ν` symbols' worth of entropy, at `χ` bits each. It needs a fraction `E` of the string hidden. -/
  (ν χ E : ℕ → ℚ)
  hints : Criterion.Hints

namespace Range
variable (R : Range)

/-- The number of runs at the size `n`. -/
def runsAt (n : ℕ) : ℕ := R.runs * max R.low (min n R.high) / R.low

/-- The parameters at the size `n`. Outside the range they stay as they are at its ends. -/
abbrev atSize (n : ℕ) : Parameters := R.base.withRuns (R.runsAt n)

/-- The parameters of the range, followed by others for the larger sizes. -/
def andThen (larger : ℕ → Parameters) (n : ℕ) : Parameters := if n < R.high then R.atSize n else larger n

/-- The parameters at the start of the range. -/
abbrev first : Parameters := R.base.withRuns R.runs

/-- The parameters at its end. -/
abbrev last : Parameters := R.base.withRuns (R.runsAt R.high)

/-- The criterion at the start of the range. -/
def criterion : Criterion :=
  { c := R.c, Λ := R.variance, S := R.S, ε := 1e-8, K := R.base.K, δ := R.base.excludedShare, E := R.E, hints := R.hints }

/-- The entropy of a row that does not show in its symbols. -/
def loss (j : ℕ) : ℚ := R.base.lam * R.Υ + rowLoss R.base.code.r R.e R.base.lam (R.base.hullSize (R.base.word j) j) (R.χ j)

/-- A bound on the rows that stage `j` samples. -/
def sample (j : ℕ) : ℚ := if j < R.base.K then R.first.windowsBound j * 2 ^ (R.base.stage j).κ else 0

/-- What is left of the hidden bits for the fluctuation of the excluded rows. -/
def slack (j : ℕ) : ℚ :=
  R.E j * R.first.q - (R.ν j * R.χ j * 2 ^ R.base.talkLength j + 180) - R.loss j * (R.first.columns * 2 ^ R.base.a) -
    R.sample (j + 1) * (R.base.lam * R.base.code.blockLength)

/-- The error of stage `j`, apart from overflows. -/
def error (j : ℕ) : ℚ :=
  stageError (R.base.stage j).hash (R.base.stage j).θ (R.ν j) (R.χ j)
    ((R.base.stage j).hash.threshold (R.base.seedLength (j + 1)) (R.base.tolerance j))

/-- The conditions on one stage: its masks and its hash function fit the largest size, and its hidden bits cover its needs. -/
def StagePasses (j : ℕ) : Prop :=
  let s := R.base.stage j
  (2 < s.θ ∧ 0 < s.μ ∧ R.base.talkLength j ≤ s.maskField.degree ∧ R.last.buckets j ≤ 2 ^ s.maskField.degree) ∧
    s.hash.Fits (R.last.arrayLength j) (R.base.seedLength (j + 1)) ∧ 0 ≤ R.ν j ∧ 0 < R.χ j ∧ 0 ≤ R.slack j ∧
    (19 * ∑ k ∈ range R.base.K, R.first.buckets k * R.base.spoils j k ^ 2 : ℕ) * (R.base.lam * R.base.code.blockLength : ℚ) ^ 2 ≤
      R.slack j ^ 2

instance (j : ℕ) : Decidable (R.StagePasses j) := by unfold StagePasses; infer_instance

/-- All conditions. -/
structure Passes : Prop where
  valid : R.first.Valid
  wired : R.base.Wired
  positions : R.base.a = R.base.code.r
  positive : 0 < R.base.lam ∧ 0 < R.runs ∧ 0 < R.low ∧ 0 < R.base.K ∧ 0 ≤ R.gap ∧ 0 ≤ R.variance
  /-- All moduli are irreducible. -/
  fields : ∀ P ∈ (range R.base.K).biUnion fun j =>
    {(R.base.stage j).maskField, (R.base.stage j).hash.F, (R.base.stage j).hash.V}, Modulus.Certified P
  stages : ∀ j < R.base.K, R.StagePasses j
  /-- The errors add up to the advantage that is allowed. -/
  errors : 33 / 32 * (1 / 2 ^ 46 + ∑ j ∈ range R.base.K,
      (R.error j + R.last.overflowError j + R.last.overflowError (j + 1) + 1 / 2 ^ 53)) +
    2 * ((∑ y ∈ R.base.classes, R.last.columns / 2 ^ y.length : ℕ) * (R.base.a / 2 ^ R.base.W : ℚ)) ≤ 1 / 2 ^ 40
  /-- The parties stay within their budget. -/
  size : (R.base.seedLength 0 + R.first.gridCost : ℚ) +
    2 * ∑ j ∈ range R.base.K, (R.first.masksBound j (R.last.buckets j) + R.first.digestBound j) ≤ R.low
  /-- The string is long compared with the fluctuations of the cut, and with the seed. -/
  long : R.Λ ≤ R.variance * R.first.q ∧ (R.base.seedLength 0 + 100 : ℚ) ≤ 1e-8 * R.first.q
  /-- Circuits with `S` gates for each bit of the string take turns. -/
  criterion : R.criterion.Holds
  /-- That many gates exceed the budget by the gap, even when the number of runs is rounded down. -/
  gap : R.gap * R.low * (R.runs + 1) ≤ R.S * R.first.q * R.runs

variable {R}

theorem andThen_of_le {larger : ℕ → Parameters} {n : ℕ} (h : R.high ≤ n) : R.andThen larger n = larger n := ite_eq_right (not_lt.2 h)

theorem runsAt_le (n : ℕ) : R.runsAt n ≤ R.runsAt R.high := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

theorem Passes.isField (h : R.Passes) {j : ℕ} (hj : j < R.base.K) :
    (R.base.stage j).maskField.IsField ∧ (R.base.stage j).hash.F.IsField ∧ (R.base.stage j).hash.V.IsField := by
  refine ⟨?_, ?_, ?_⟩ <;> exact (h.fields _ (mem_biUnion.2 ⟨j, mem_range.2 hj, by simp⟩)).isField

/-- The parameters of a range that passes are fit for building the parties' circuits. -/
def Passes.family (h : R.Passes) : Family where
  p := R.atSize
  S := R.base
  K_eq _ := rfl
  word_eq _ := rfl
  label_eq _ := rfl
  code_eq _ := rfl
  θ_eq _ _ := rfl
  κ_eq _ _ := rfl
  fixed_masks _ _ _ := ⟨rfl, rfl⟩
  numbers := by dsimp only [atSize, withRuns, runsAt]; ptime
  μ j := PTime.const (R.base.stage j).μ
  maskField j := ⟨PTime.const (R.base.stage j).maskField.degree, PTime.const (R.base.stage j).maskField.lower⟩
  hash j := show PrintedHash enc fun _ => (R.base.stage j).hash from
    ⟨⟨.const _, .const _⟩, ⟨.const _, .const _⟩, .const _, .const _, .const _⟩
  valid _ := { h.valid with dvd_columns := fun _ hj => (Nat.pow_dvd_pow 2 (h.wired.depth_le hj)).mul_left _ }
  wired := h.wired
  rows_fit _ := ⟨h.positions.ge, h.positive.1⟩
  masks_fit n j hj :=
    have ⟨θ, μ, long, many⟩ := (h.stages j hj).1
    ⟨(h.isField hj).1, Nat.zero_lt_of_lt θ, μ, long, (buckets_mono h.wired hj (runsAt_le n)).trans many⟩
  hash_fits n j hj :=
    have ⟨logC, array, rest⟩ := (h.stages j hj).2.1
    ⟨(h.isField hj).2.1, (h.isField hj).2.2, logC, le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.div_le_div_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (windows_mono h.wired hj (runsAt_le n))))))) array, rest⟩

section Scaled
variable (h : R.Passes) {u j : ℕ} {r : ℚ} (factor : (u : ℚ) = r * R.runs) (grows : 1 ≤ r) (within : u ≤ R.runsAt R.high)

include factor in
theorem columns_scale : ((R.base.withRuns u).columns : ℚ) = r * R.first.columns := by
  simp only [withRuns, Nat.cast_mul, factor, mul_assoc]

include factor in
theorem q_scale : ((R.base.withRuns u).q : ℚ) = r * R.first.q := by simp only [q, withRuns, Nat.cast_mul, factor, mul_assoc]

include h within in
theorem Passes.overflow_le (j : ℕ) : (R.base.withRuns u).overflowError j ≤ R.last.overflowError j := by
  by_cases may : j < R.base.K ∧ (R.base.stage j).μ ≠ 1
  · exact ((ite_eq_left may).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (windows_mono h.wired may.1 within))
      (tailBound_nonneg ..))).trans_eq (ite_eq_left may).symm
  · exact ((ite_eq_right may).trans (ite_eq_right may).symm).le

include h factor grows within

/-- A longer string still meets the needs of each stage, since none grows faster than the string. -/
theorem Passes.stageNeeds (good : R.base.code.IsGood R.e R.Υ) (hj : j < R.base.K) :
    (R.base.withRuns u).StageNeeds j (R.E j * (R.base.withRuns u).q)
      (R.error j + R.last.overflowError j + R.last.overflowError (j + 1) + 1 / 2 ^ 53) := by
  have wired := h.wired
  obtain ⟨-, -, ν0, χ0, slack0, deviation⟩ := h.stages j hj
  have hull : (R.base.withRuns u).hullSize = R.base.hullSize := hullSize_congr rfl
  have spoils (k) : (R.base.withRuns u).spoils j k = R.base.spoils j k := by simp only [Layout.spoils, hull]; rfl
  have sample : ((R.base.withRuns u).sampleBound (j + 1) : ℚ) ≤ r * R.sample (j + 1) := by
    change ((if j + 1 < R.base.K then _ * 2 ^ (R.base.stage (j + 1)).κ else 0 : ℕ) : ℚ) ≤ r * ite _ _ _
    split_ifs with next
    · push_cast; rw [← mul_assoc]; gcongr; exact windows_scale wired next factor grows
    · simp
  have spread : 19 * ∑ k ∈ range R.base.K,
      (R.base.withRuns u).buckets k * (R.base.spoils j k * (R.base.lam * R.base.code.blockLength) : ℚ) ^ 2 ≤
        (r * R.slack j) ^ 2 := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left deviation (zero_le_one.trans grows)).trans ?_)
    · push_cast
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl fun k hk => by rw [buckets_scale wired (mem_range.1 hk) factor]; ring
    · rw [mul_pow]; gcongr; exact le_self_pow₀ grows two_ne_zero
  have entropy : R.ν j * R.χ j * 2 ^ R.base.talkLength j + R.loss j * ((R.base.withRuns u).columns * 2 ^ R.base.a) + 180 +
      r * R.slack j + (R.base.withRuns u).sampleBound (j + 1) * (R.base.lam * R.base.code.blockLength) ≤
        R.E j * (R.base.withRuns u).q := by
    rw [q_scale factor, columns_scale factor, slack]
    linarith [mul_le_mul_of_nonneg_right sample (by positivity : (0 : ℚ) ≤ R.base.lam * R.base.code.blockLength),
      le_mul_of_one_le_left (by positivity : 0 ≤ R.ν j * R.χ j * 2 ^ R.base.talkLength j + 180) grows]
  refine ⟨R.ν j, R.χ j, R.loss j, (r * R.slack j : ℚ), χ0, by exact_mod_cast mul_nonneg (zero_le_one.trans grows) slack0,
    hull ▸ good.showsEntropy h.positions _ _ χ0.le, by simp only [spoils]; exact_mod_cast spread, by exact_mod_cast entropy, ?_⟩
  exact add_le_add (add_le_add (add_le_add le_rfl (Rat.cast_le.2 (h.overflow_le within j)))
    (Rat.cast_le.2 (h.overflow_le within _))) le_rfl

/-- Nor does the size grow faster. -/
theorem Passes.size_le : ((R.base.withRuns u).size : ℚ) ≤ r * R.low := by
  have wired := h.wired
  obtain ⟨-, runs, -⟩ := h.positive
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.size (zero_le_one.trans grows))
  have grid : ((R.base.withRuns u).gridCost : ℚ) ≤ r * R.first.gridCost := by
    have : (R.runs * (R.base.withRuns u).gridCost : ℚ) ≤ u * R.first.gridCost := by exact_mod_cast gridCost_le wired
    exact le_of_mul_le_mul_left (by rw [factor] at this; linarith) (Nat.cast_pos.2 runs : (0 : ℚ) < R.runs)
  rw [size_eq, mul_add r, mul_add r, mul_left_comm r, mul_sum _ _ r]
  push_cast
  refine add_le_add (add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) grows) grid)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) zero_le_two)
  rw [mem_range] at hj
  rw [mul_add]
  exact add_le_add (masksCost_scale wired hj factor grows (h.stages j hj).1.1.ne' within) (digestCost_scale wired hj factor grows)

end Scaled

theorem _root_.ConcreteGap.Layout.card_allBuckets_le (L : Layout) : #L.allBuckets ≤ ∑ y ∈ L.classes, L.columns / 2 ^ y.length := by
  rw [allBuckets, card_filter, sum_product]
  refine sum_le_sum fun y _ => ?_
  rw [← card_filter]
  exact (card_le_card (t := range _) fun β h => by simp_all).trans (card_range (L.columns / 2 ^ y.length)).le

/-- **A range that passes has its gap throughout.** -/
theorem Passes.gapOn (h : R.Passes) (good : R.base.code.IsGood R.e R.Υ) (cuts : RandomCuts R.c R.Λ) :
    GapOn R.atSize R.gap fun n => R.low ≤ n ∧ n < R.high := by
  refine h.family.gapOn h.criterion cuts fun n ⟨above, below⟩ => ?_
  obtain ⟨lam, runs, low, K, gap0, variance0⟩ := h.positive
  have rounded : R.runsAt n = R.runs * n / R.low := by rw [runsAt, min_eq_left below.le, max_eq_right above]
  have runs' : (0 : ℚ) < R.runs := Nat.cast_pos.2 runs
  obtain ⟨r, factor⟩ : ∃ r : ℚ, (R.runsAt n : ℚ) = r * R.runs := ⟨_, (div_mul_cancel₀ _ runs'.ne').symm⟩
  have grows : 1 ≤ r := le_of_mul_le_mul_right (by
    rw [← factor, one_mul, rounded]; exact Nat.cast_le.2 ((Nat.le_div_iff_mul_le low).2 (Nat.mul_le_mul_left _ above))) runs'
  have under : (R.runsAt n * R.low : ℚ) ≤ R.runs * n := by rw [rounded]; exact_mod_cast Nat.div_mul_le_self _ _
  have beyond : (R.runs * n : ℚ) ≤ R.low * (R.runsAt n + 1) := by rw [rounded]; exact_mod_cast (Nat.lt_mul_div_succ _ low).le
  rw [factor] at under beyond
  have longer : (R.first.q : ℚ) ≤ (h.family.p n).q := (le_mul_of_one_le_left (Nat.cast_nonneg _) grows).trans (q_scale factor).ge
  have errors : 33 / 32 * (1 / 2 ^ 46 + ∑ j ∈ range R.base.K,
      (R.error j + R.last.overflowError j + R.last.overflowError (j + 1) + 1 / 2 ^ 53)) +
      2 * (#(h.family.p n).allBuckets * (R.base.a / 2 ^ R.base.W : ℚ)) ≤ 1 / 2 ^ 40 := by
    refine le_trans ?_ h.errors
    gcongr
    exact (card_allBuckets_le _).trans (sum_le_sum fun y _ => Nat.div_le_div_right (Nat.mul_le_mul_right _ (runsAt_le n)))
  have variance : R.Λ ≤ R.criterion.Λ * (h.family.p n).q :=
    h.long.1.trans (mul_le_mul_of_nonneg_left longer variance0)
  have short : ((h.family.p n).seedLength 0 + 100 : ℚ) ≤ R.criterion.ε * (h.family.p n).q :=
    h.long.2.trans (mul_le_mul_of_nonneg_left longer (by norm_num))
  have small : ((h.family.p n).size : ℚ) ≤ n :=
    (h.size_le factor grows (runsAt_le n)).trans (le_of_mul_le_mul_right (by linarith) runs')
  have secure : R.gap * n ≤ R.criterion.S * (h.family.p n).q := by
    change _ ≤ R.S * (R.base.withRuns (R.runsAt n)).q
    rw [q_scale factor]
    refine le_of_mul_le_mul_right ?_ runs'
    linarith [mul_le_mul_of_nonneg_left beyond gap0, mul_le_mul_of_nonneg_left h.gap (zero_le_one.trans grows),
      le_mul_of_one_le_left (by positivity : 0 ≤ R.gap * R.low) grows]
  replace errors := (Rat.cast_le (K := ℝ)).2 errors
  push_cast at errors
  refine ⟨?_, by exact_mod_cast small, by exact_mod_cast secure⟩
  exact
    { stages := ⟨rfl, fun j _ => le_of_eq <| by
        simp only [Range.criterion, excludedShare, hullSize_congr (L := (h.family.p n).toLayout) (L' := R.base.toLayout) rfl]; rfl⟩
      needs := ⟨h.family.valid n,
        ⟨K, Nat.mul_pos (Nat.cast_pos.1 (factor ▸ by positivity : (0 : ℚ) < R.runsAt n)) (Nat.two_pow_pos _), lam⟩,
        h.family.masks_fit n, h.family.hash_fits n, _, fun j hj => h.stageNeeds factor grows (runsAt_le n) good hj, errors⟩
      long := ⟨by exact_mod_cast variance, by exact_mod_cast short⟩ }

end Range
end ConcreteGap
