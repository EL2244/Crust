import ThreeXors.Background.Arithmetic.SixthPowerBelowExponential
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # The parameters for Theorem 15.3 (Section 15.6)

The reduction from inverting to distinguishing has to get by with n^(1 + 1/d) samples, where n = 2^u. We measure
everything in powers of X, which is about n^(1/(20d)) and is the paper's 2^λ. So there are n X^20 samples, and once n is
large, every constant and every logarithm is at most X.

For sums of 60d outputs, the XOR lemma needs lists of only (2X)² samples, and loses a factor Λ ≤ X³. Then n X^11 votes
settle the key, and X^5 batches are enough. So the samples suffice (`samples_needed_le`), and the number of attempts and
their size are polynomial in n. This gives Theorem 15.3 (`one_way_gives_pseudorandom_sums`) and Remark 15.16
(`sums_pseudorandom`). -/

open scoped Classical

namespace AnyPredicate
open Pke KeySearch

/-! ## What the inverter needs, for m sums of c outputs and the advantage 1/e -/

/-- The paper's Λ, for lists of (2X)² samples. -/
def lossOfXorLemma (c X : ℕ) : ℕ := 2 ^ c * (2 * X) ^ 2

/-- The number of votes in one attempt, for a key of 2^j blocks of 2^u bits. -/
def votesPerAttempt (u j k c X : ℕ) : ℕ := 2 ^ 21 * k ^ 2 * 2 ^ (u + j) * (u + j + 2) * lossOfXorLemma c X ^ 2

/-- The number of batches times the number of sheets in each. -/
def sheetsOfInverter (u j k c m e X : ℕ) : ℕ :=
  4096 * lossOfXorLemma c X * e * (m * c + c * (2 * X) ^ 2 + 2 * votesPerAttempt u j k c X)

/-- The number of coin strings that are tried on each batch, when the XOR lemma has 4u scales for rounding. -/
def coinStringsPerBatch (u j k c m e X : ℕ) : ℕ :=
  2 ^ 31 * m ^ 4 * lossOfXorLemma c X ^ 3 * 2 ^ c * c * (4 * u) * k ^ 2 * 2 ^ j * e ^ 3

/-- What the reduction asks of its parameters. For constant j, k, c and e, most of it says that u is large. -/
structure InverterParametersFit (u j k c m e X : ℕ) : Prop where
  c_pos : 0 < c
  m_pos : 0 < m
  e_pos : 0 < e
  /-- There are enough blocks for one to be good. -/
  blocks : 32 * e ≤ 2 ^ j
  /-- The constants in the exponents are at most u. -/
  exponents : j + 2 + k + j * k + c ≤ u
  /-- The constant and logarithmic factors are at most X. -/
  factors : 2 ^ 31 ≤ X ∧ 4 * 2 ^ c ≤ X ∧ e ≤ X ∧ 2 ^ j ≤ X ∧ 2 ^ (j * k) ≤ X ∧ 4 * u ≤ X
  /-- X is a small power of the length of a block. -/
  small : X ^ 20 ≤ 2 ^ u
  /-- There are not many more sums than key bits. -/
  sums : m ≤ 2 ^ u * X ^ 6
  /-- The lists of the XOR lemma have enough combinations. -/
  many : (2 ^ u) ^ 2 < (2 * X) ^ c
  /-- But they have only polynomially many. -/
  few : ((2 * X) ^ 2) ^ c ≤ 2 ^ (20 * u)

/-! ## The estimates -/

namespace InverterParametersFit
variable {u j k c m e X : ℕ} (fit : InverterParametersFit u j k c m e X)
include fit

/-- Twenty factors X make at most one factor 2^u. -/
theorem absorb (a b t : ℕ) (h : 20 * a + b ≤ 20 * t := by decide) : (2 ^ u) ^ a * X ^ b ≤ (2 ^ u) ^ t := by
  have factors := fit.factors
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ t by omega)
  calc _ ≤ (2 ^ u) ^ a * (X ^ 20) ^ t := by rw [← pow_mul X]; gcongr <;> omega
    _ ≤ _ := by grw [fit.small, pow_add]

/-- The XOR lemma loses little. -/
theorem loss_le : lossOfXorLemma c X ≤ X ^ 3 := by
  have factors := fit.factors
  calc _ = 4 * 2 ^ c * X ^ 2 := by rw [lossOfXorLemma]; ring
    _ ≤ X * X ^ 2 := by gcongr; omega
    _ = _ := by ring

/-- So each bit of the key needs few votes. -/
theorem votes_le : votesPerAttempt u j k c X ≤ 2 ^ u * X ^ 11 := by
  have { exponents, factors, .. } := fit
  have loss := fit.loss_le
  calc _ ≤ X * X ^ 2 * (2 ^ u * X) * X * (X ^ 3) ^ 2 := by rw [votesPerAttempt, pow_add 2 u]; gcongr <;> omega
    _ = _ := by ring

/-- **The samples suffice** (a form of inequality (15.3)). Sorting takes 2^(j k) · 3u samples for each sheet. -/
theorem samples_needed_le : sheetsOfInverter u j k c m e X * (2 ^ (j * k) * (3 * u)) ≤ 2 ^ u * X ^ 20 := by
  have { exponents, factors, sums, .. } := fit
  have loss := fit.loss_le
  have votes := fit.votes_le
  have positive := Nat.two_pow_pos u
  have batch : m * c + c * (2 * X) ^ 2 + 2 * votesPerAttempt u j k c X ≤ X * (2 ^ u * X ^ 11) :=
    calc _ = m * c + 1 * (4 * c * X ^ 2) + 2 * votesPerAttempt u j k c X := by ring
      _ ≤ 2 ^ u * X ^ 6 * X + 2 ^ u * (X * X ^ 2) + 2 * (2 ^ u * X ^ 11) := by gcongr <;> omega
      _ = 2 ^ u * (X ^ 7 + X ^ 3 + 2 * X ^ 11) := by ring
      _ ≤ 2 ^ u * (X ^ 11 + X ^ 11 + 2 * X ^ 11) := by gcongr <;> omega
      _ = 4 * (2 ^ u * X ^ 11) := by ring
      _ ≤ _ := by gcongr; omega
  calc _ ≤ X * X ^ 3 * X * (X * (2 ^ u * X ^ 11)) * (X * X) := by rw [sheetsOfInverter]; gcongr <;> omega
    _ = 2 ^ u * X ^ 19 := by ring
    _ ≤ _ := by gcongr <;> omega

/-- With that many samples, sorting is unlikely to miss a pattern in any sheet. -/
theorem sorting_succeeds : 8 * (2 ^ (j * k) * sheetsOfInverter u j k c m e X) ≤ 2 ^ (3 * u) := by
  have { exponents, factors, .. } := fit
  calc _ = 8 * (sheetsOfInverter u j k c m e X * (2 ^ (j * k) * 1)) := by ring
    _ ≤ X * (sheetsOfInverter u j k c m e X * (2 ^ (j * k) * (3 * u))) := by gcongr <;> omega
    _ ≤ X * (2 ^ u * X ^ 20) := by grw [fit.samples_needed_le]
    _ ≤ _ := by convert fit.absorb 1 21 3 using 1 <;> ring

/-- The lists of the XOR lemma are long enough for the correlation 1/(4 m e). -/
theorem lists_long_enough : 4 * m * e < (2 * X) ^ c := by
  have { factors, sums, .. } := fit
  calc _ ≤ X * (2 ^ u * X ^ 6) * X := by gcongr <;> omega
    _ = (2 ^ u) ^ 1 * X ^ 8 := by ring
    _ < _ := (fit.absorb 1 8 2).trans_lt fit.many

/-- For this correlation, 4u scales for rounding are enough. -/
theorem enough_scales : 128 * lossOfXorLemma c X * m ^ 2 * e ^ 2 ≤ 4 ^ (4 * u) := by
  have { factors, sums, .. } := fit
  have loss := fit.loss_le
  calc _ ≤ X * X ^ 3 * (2 ^ u * X ^ 6) ^ 2 * X ^ 2 := by gcongr <;> omega
    _ = (2 ^ u) ^ 2 * X ^ 18 := by ring
    _ ≤ (2 ^ u) ^ 4 := fit.absorb 2 18 4
    _ ≤ _ := by rw [← pow_mul']; gcongr; omega

/-- A block is long enough for its bias to be much smaller than 1/Λ. -/
theorem blocks_long_enough : 2 ^ 14 * k ^ 2 * lossOfXorLemma c X ^ 2 * e ≤ 2 ^ u := by
  have { exponents, factors, .. } := fit
  have loss := fit.loss_le
  calc _ ≤ X * X ^ 2 * (X ^ 3) ^ 2 * X := by gcongr <;> omega
    _ = X ^ 10 := by ring
    _ ≤ _ := by simpa using fit.absorb 0 10 1

/-- The number of coin strings is polynomial. -/
theorem coinStrings_le : coinStringsPerBatch u j k c m e X ≤ 2 ^ (20 * u) := by
  have { exponents, factors, sums, .. } := fit
  have loss := fit.loss_le
  calc _ ≤ X * (2 ^ u * X ^ 6) ^ 4 * (X ^ 3) ^ 3 * X * X * X * X ^ 2 * X * X ^ 3 := by
        rw [coinStringsPerBatch]; gcongr <;> omega
    _ = (2 ^ u) ^ 4 * X ^ 43 := by ring
    _ ≤ (2 ^ u) ^ 20 := fit.absorb 4 43 20
    _ = _ := by ring

end InverterParametersFit

/-- For sums of 60d outputs and all large u, the parameters fit with X = 2^⌊u/(20d)⌋. -/
theorem inverterParametersFit_of_large (k : ℕ) {d e : ℕ} (d_pos : 0 < d) (e_pos : 0 < e) : ∃ N, ∀ u ≥ N,
    InverterParametersFit u (e + 5) k (60 * d) (2 ^ (u + u / (4 * d))) e (2 ^ (u / (20 * d))) := by
  have blocks : 32 * e ≤ 2 ^ (e + 5) := by rw [pow_add]; linarith [e.lt_two_pow_self]
  generalize e + 5 = j at blocks
  obtain ⟨Z, constants⟩ := Finset.exists_le ({2 ^ 31, 4 * 2 ^ (60 * d), e, 2 ^ j, 2 ^ (j * k)} : Finset ℕ)
  refine ⟨max (20 * d * (600 + (Z + 4) * (2 * (20 * d)) ^ 6)) (j + 2 + k + j * k + 80 * d), fun u hu => ?_⟩
  obtain ⟨huge, large⟩ := max_le_iff.1 hu
  have beats_polynomial := FewSamples.sixth_power_le_two_pow (by omega) huge
  -- What we use of w = ⌊u/(20d)⌋.
  have below : 20 * d * (u / (20 * d)) ≤ u := Nat.mul_div_le ..
  have above : u < 20 * d * (u / (20 * d) + 1) := Nat.lt_mul_div_succ u (by omega)
  have four : 4 ≤ u / (20 * d) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  generalize u / (20 * d) = w at *
  have stretch : u / (4 * d) < 5 * (w + 1) := Nat.div_lt_of_lt_mul (by linarith)
  refine ⟨by omega, by positivity, e_pos, blocks, by omega, ?factors, ?small, ?sums, ?many, ?few⟩
  case factors =>
    have room : Z * 1 + 4 * u ≤ 2 ^ w :=
      calc _ ≤ (Z + 4) * u := by rw [add_mul]; gcongr; omega
        _ ≤ (Z + 4) * u ^ 6 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) u)
        _ ≤ _ := beats_polynomial
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at constants
    omega
  -- The other conditions compare exponents of 2.
  case small => rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith only [below, d_pos])
  case sums => rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  case many => rw [← pow_succ', ← pow_mul, ← pow_mul]; exact Nat.pow_lt_pow_right one_lt_two (by linarith)
  case few =>
    rw [← pow_succ', ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by linarith [(j * k).zero_le])

/-! ## The theorem -/

/-- The size of the inverter. Listing the candidates and sorting the samples, which have the exponents C and C', lose a
fixed power of 2^u against a distinguisher of size 2^i. -/
theorem listing_and_sorting_size_le (i C C' α : ℕ) {u : ℕ} (u_pos : 0 < u) :
    (2 ^ i + 1) * 2 ^ (C * (20 * u) + C) + 2 ^ (C' * (2 * (20 * u) + α * u) + C') ≤
      2 ^ (i + (21 * C + 41 * C' + C' * α + 2) * u) := by
  obtain ⟨t, ht⟩ : ∃ t, t = i + (21 * C + 41 * C' + C' * α) * u := ⟨_, rfl⟩
  calc _ = 2 ^ (i + C * (20 * u) + C) + 2 ^ (C * (20 * u) + C) + 2 ^ (C' * (2 * (20 * u) + α * u) + C') := by ring
    _ ≤ 2 ^ t + 2 ^ t + 2 ^ t := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_one.2 u_pos
        gcongr <;> first | decide | (rw [ht]; ring_nf; omega)
    _ ≤ 2 ^ (t + 2) := by rw [pow_add]; linarith [Nat.two_pow_pos t]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by linarith)

/-- The two halves of Theorem 15.3 put together, for parameters that fit and any polynomial number M ≥ 2^u X^20 of
outputs. -/
theorem sums_pseudorandom_at (listing : HiddenKeyGivesPseudorandomSums) (sorting : SortingByBlocks) (α : ℕ) :
    ∃ C, ∀ (u j k c m e X M i : ℕ) (P : V k → F2), BalancedPredicate P → InverterParametersFit u j k c m e X →
      2 ^ u * X ^ 20 ≤ M → M ≤ 2 ^ (α * u) →
      Inv P (u + j) M (2 ^ (i + C * u)) → PseudorandomOutputSums P u c m (2 ^ i) (1 / e) := by
  obtain ⟨C, listing⟩ := listing
  obtain ⟨C', sorting⟩ := sorting
  refine ⟨21 * C + 41 * C' + C' * α + 2, fun u j k c m e X M i P balanced fit many few oneWay => ?_⟩
  have { c_pos, m_pos, e_pos, exponents, factors, .. } := fit
  -- The key stays hidden given the sheets.
  have hidden := sorting u j k (sheetsOfInverter u j k c m e X) (3 * u) M _ (2 * (20 * u) + α * u) P
    (by omega) (by omega) (by omega) (few.trans (Nat.pow_le_pow_right two_pos (by omega)))
    (fit.samples_needed_le.trans many) fit.sorting_succeeds
    fun A small => oneWay A (small.mono (listing_and_sorting_size_le i C C' α (by omega)))
  have fewSheets : sheetsOfInverter u j k c m e X ≤ 2 ^ (20 * u) :=
    calc _ ≤ 2 ^ (j * k) * sheetsOfInverter u j k c m e X := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ (3 * u) := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 7)) fit.sorting_succeeds
      _ ≤ _ := by gcongr <;> omega
  -- So the sums are pseudorandom.
  refine listing u j k c m (votesPerAttempt u j k c X) (2 * X) (4 * u) (4096 * lossOfXorLemma c X * e)
    (coinStringsPerBatch u j k c m e X) (sheetsOfInverter u j k c m e X) (2 ^ i) (20 * u) P (1 / e)
    balanced c_pos m_pos (by omega) (by positivity) (by omega)
    ?lists ?scales le_rfl ?blocks ?long ?batches ?strings le_rfl
    (by omega) (by omega) (by omega) fewSheets fit.few fit.coinStrings_le
    fun L _ list short => hidden L list (short.trans (Nat.pow_le_pow_right two_pos (by omega)))
  -- The conditions that involve the advantage 1/e are the estimates above, once the denominators are cleared.
  case lists => rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; exact_mod_cast fit.lists_long_enough
  case scales => rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]; exact_mod_cast fit.enough_scales
  case blocks => rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; exact_mod_cast fit.blocks
  case long => rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; exact_mod_cast fit.blocks_long_enough
  case batches => rw [mul_one_div, le_div_iff₀ (by positivity), lossOfXorLemma]; norm_cast
  case strings =>
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), coinStringsPerBatch, lossOfXorLemma]; norm_cast

/-- Theorem 15.3 with Remark 15.16: one-wayness with any number M of outputs from n^(1 + 1/d) up to n^α makes the sums
pseudorandom. -/
theorem sums_pseudorandom (K : HiddenKeyGivesPseudorandomSums) (S : SortingByBlocks) (α : ℕ) :
    ∃ C, ∀ k d e, 0 < d → 0 < e → ∃ N, ∀ u ≥ N, ∀ (P : V k → F2) (i M : ℕ), BalancedPredicate P →
      2 ^ (u + (e + 5) + (u + (e + 5)) / d) ≤ M → M ≤ 2 ^ (α * (u + (e + 5))) →
      Inv P (u + (e + 5)) M (2 ^ (i + C * u)) →
      PseudorandomOutputSums P u (60 * d) (2 ^ (u + u / (4 * d))) (2 ^ i) (1 / e) := by
  obtain ⟨C, reduction⟩ := sums_pseudorandom_at K S (α * 2)
  refine ⟨C, fun k d e d_pos e_pos => ?_⟩
  obtain ⟨N, fits⟩ := inverterParametersFit_of_large k d_pos e_pos
  refine ⟨N, fun u large P i M balanced many few => reduction _ _ _ _ _ _ _ M i P balanced (fits u large) ?_ ?_⟩
  · have room : u / (20 * d) * 20 ≤ (u + (e + 5)) / d :=
      (Nat.le_div_iff_mul_le d_pos).2 (by linarith [Nat.div_mul_le_self u (20 * d)])
    rw [← pow_mul, ← pow_add]
    exact le_trans (Nat.pow_le_pow_right two_pos (by omega)) many
  · have exponents := (fits u large).exponents
    rw [mul_assoc]
    exact few.trans (by gcongr <;> omega)

/-- **Theorem 15.3** is the case of `sums_pseudorandom` with the least number of outputs. -/
theorem one_way_gives_pseudorandom_sums (K : HiddenKeyGivesPseudorandomSums) (S : SortingByBlocks) :
    OneWayGivesPseudorandomSums := by
  obtain ⟨C, general⟩ := sums_pseudorandom K S 2
  refine ⟨C, fun k d e d_pos e_pos => ?_⟩
  obtain ⟨N, general⟩ := general k d e d_pos e_pos
  refine ⟨N, fun u large P i balanced => general u large P i _ balanced le_rfl (Nat.pow_le_pow_right two_pos ?_)⟩
  linarith [Nat.div_le_self (u + (e + 5)) d]

end AnyPredicate
