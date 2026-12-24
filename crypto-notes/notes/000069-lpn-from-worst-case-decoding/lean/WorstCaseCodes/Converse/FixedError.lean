import Shared.Complexity.Bits.Basic
import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.Noise.UniformMatrices
import Shared.Probability.Concentration.Chebyshev
import WorstCaseCodes.Converse.SelfDualCodes

/-!
# On a random code, any sparse error can be made to look like noise

This is the probabilistic part of Lemma 4.2. Flipping the first `j` positions, for the right `j`, gives a fixed error any
likely weight. A random permutation then makes it a uniform word of that weight. If the code comes from a family that is
closed under permutations, the permuted code says nothing about the permutation.

A randomized circuit is handled as a distribution `𝒟` of deterministic ones.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset LinearCode Matrix

/-- A function of a basis and a noisy codeword. -/
abbrev WordDecoder (n : ℕ) : Type := Matrix (Fin n) (Fin n) F2 × Str n → Str n

variable {n : ℕ}

/-- The word whose first `j` bits are 1. -/
def firstBits (n j : ℕ) : Str n := fun i => if i.val < j then 1 else 0

/-- Flip `j` bits of `x`, permute the word and the code by `π`, add the codeword with the message `s`, and run the decoder
`g`. Then undo the changes in its answer. -/
def disguisedRun (g : WordDecoder n) (π : Equiv.Perm (Fin n)) (s : Str n) (C : BinaryCode n) (x : Str n) (j : ℕ) : Str n :=
  g (echelon (C.restrict π), s ᵥ* echelon (C.restrict π) + (x + firstBits n j) ∘ π) ∘ π.symm + firstBits n j

open Classical in
/-- Try every `j`, and output a light answer that lies in the coset of `x`. -/
def findError (g : WordDecoder n) (π : Equiv.Perm (Fin n)) (s : Str n) (C : BinaryCode n) (x : Str n) : Str n :=
  (((List.range (n + 1)).map fun j => disguisedRun g π s C x j).find? fun y => x + y ∈ C ∧ 20 * hammingNorm y < n).getD 0

/-- The probability that `findError`, with all its choices random, does not output `e`. -/
def missProb (𝒟 : Law (WordDecoder n)) (C : BinaryCode n) (x e : Str n) : ℝ :=
  (unif (Equiv.Perm (Fin n))).ex fun π => (unif (Str n)).ex fun s => 𝒟.pr fun g => findError g π s C x ≠ e

variable {𝒟 : Law (WordDecoder n)} {C : BinaryCode n} {x e : Str n} {w κ : ℝ}

theorem missProb_le_one : missProb 𝒟 C x e ≤ 1 := Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _

/-! ## The weight -/

/-- As `j` grows, the weight of the flipped error moves from `|e|` to `n - |e|` in steps of one. -/
private theorem exists_flipped_weight {t : ℕ} (above : hammingNorm e ≤ t) (below : t + hammingNorm e ≤ n) :
    ∃ j ≤ n, hammingNorm (e + firstBits n j) = t := by
  have step (j : ℕ) : hammingNorm (e + firstBits n (j + 1)) ≤ 1 + hammingNorm (e + firstBits n j) := by
    rw [← hammingDist_zero_right, ← hammingDist_zero_right]
    refine (hammingDist_triangle _ (e + firstBits n j) _).trans (Nat.add_le_add_right ?_ _)
    have differs (i : Fin n) (ne : firstBits n (j + 1) i ≠ firstBits n j i) : i.val = j := by
      by_contra other
      exact ne (if_congr (by omega) rfl rfl)
    rw [hammingDist_add_left]
    exact card_le_one.2 fun i hi i' hi' =>
      Fin.ext ((differs i (mem_filter.1 hi).2).trans (differs i' (mem_filter.1 hi').2).symm)
  have passes (j : ℕ) (h : t ≤ hammingNorm (e + firstBits n j)) : ∃ j' ≤ j, hammingNorm (e + firstBits n j') = t := by
    induction j with
    | zero => exact ⟨0, le_rfl, le_antisymm (by rwa [show firstBits n 0 = 0 from rfl, add_zero]) h⟩
    | succ j ih =>
      rcases h.eq_or_lt with eq | lt
      · exact ⟨_, le_rfl, eq.symm⟩
      · exact (ih (by have := step j; omega)).imp fun _ h => ⟨by omega, h.2⟩
  have last : hammingNorm (e + firstBits n n) + hammingNorm e = n := by
    have one : ∀ b : F2, ((if b + 1 = 0 then 0 else 1) + if b = 0 then 0 else 1) = 1 := by decide
    simp only [hammingNorm_eq_sum, ← sum_add_distrib, Pi.add_apply, firstBits, Fin.is_lt, ite_true, one]
    simp
  exact passes n (by omega)

/-- Chebyshev's inequality for the number of errors. -/
theorem pr_atypical_weight_le (pos : 0 < w) (le : w ≤ n) :
    ((binomial n (w / n)).pr fun t => w / 2 ≤ |(t : ℝ) - w|) ≤ 4 / w := by
  have n_pos := pos.trans_le le
  have h0 : 0 ≤ w / n := by positivity
  have h1 : w / n ≤ 1 := (div_le_one n_pos).2 le
  have mean : n * (w / n) = w := by field_simp
  have chebyshev := (binomial n (w / n)).chebyshev (fun t : ℕ => (t : ℝ)) (half_pos pos)
  rw [ex_binomial_cast h0 h1, variance_binomial h0 h1, ← mul_assoc, mean] at chebyshev
  refine chebyshev.trans
    ((div_le_div_of_nonneg_right (mul_le_of_le_one_right pos.le (by linarith)) (sq_nonneg _)).trans_eq ?_)
  field_simp
  norm_num

/-! ## One code -/

/-- A coset has at most one word of weight below half the minimum distance. -/
theorem eq_of_light_in_coset {d : ℝ} (far : C.DistanceAtLeast d) {y : Str n} (he : x + e ∈ C) (hy : x + y ∈ C)
    (light : (hammingNorm y + hammingNorm e : ℝ) < d) : y = e :=
  sub_eq_zero.1 <| far.eq_zero (by simpa using C.sub_mem hy he) <|
    lt_of_le_of_lt (by exact_mod_cast hammingNorm_sub_le y e) light

private theorem findError_eq (far : C.DistanceAtLeast (1 / 10 * n)) (coset : x + e ∈ C) (light : 20 * hammingNorm e < n)
    {g π s j} (hj : j ≤ n) (found : disguisedRun g π s C x j = e) : findError g π s C x = e := by
  unfold findError
  generalize first : List.find? _ _ = answer
  cases answer with
  | none =>
    simpa [coset, light] using List.find?_eq_none.1 first e (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), found⟩)
  | some y =>
    obtain ⟨hy, light'⟩ : x + y ∈ C ∧ 20 * hammingNorm y < n := by simpa using List.find?_some first
    have : 10 * (hammingNorm y + hammingNorm e : ℝ) < n := by norm_cast; omega
    exact eq_of_light_in_coset (y := y) far coset hy (by linarith)

/-- The probability that the decoder fails on the error `e`, for a uniform codeword. -/
private def failsOn (𝒟 : Law (WordDecoder n)) (C : BinaryCode n) (e : Str n) : ℝ :=
  (unif C).ex fun c => 𝒟.pr fun g => g (echelon C, c + e) ≠ e

private theorem failsOn_nonneg : 0 ≤ failsOn 𝒟 C e := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _

/-- The codeword of a uniform message, added to any codeword, is a uniform codeword. -/
private theorem ex_codeword {c : Str n} (hc : c ∈ C) (φ : Str n → ℝ) :
    ((unif (Str n)).ex fun s => φ (s ᵥ* echelon C + c)) = (unif C).ex fun c => φ c := by
  have spans : ofGenerator (echelon C) = C := span_echelon C
  let encode (s : Str n) : C := ⟨s ᵥ* echelon C, spans.le (mem_ofGenerator.2 ⟨s, rfl⟩)⟩
  have uniform : law encode = unif C := Noise.law_additive (fun s t => Subtype.ext (add_vecMul (echelon C) s t)) fun c =>
    (mem_ofGenerator.1 (spans.ge c.2)).imp fun _ eq => Subtype.ext eq
  exact ex_unif_comp ((law_comp uniform _).trans (law_add_right ⟨c, hc⟩)) fun c : C => φ c

/-- `findError` misses only if the decoder fails on the disguised error, for every `j`. -/
private theorem missProb_le (far : C.DistanceAtLeast (1 / 10 * n)) (coset : x + e ∈ C) (light : 20 * hammingNorm e < n)
    {j : ℕ} (hj : j ≤ n) :
    missProb 𝒟 C x e ≤ (unif (Equiv.Perm (Fin n))).ex fun π => failsOn 𝒟 (C.restrict π) ((e + firstBits n j) ∘ π) := by
  refine Law.ex_mono _ fun π => le_of_le_of_eq ?_ (ex_codeword ((comp_mem_restrict π).2 coset) fun c =>
    𝒟.pr fun g => g (echelon (C.restrict π), c + (e + firstBits n j) ∘ π) ≠ (e + firstBits n j) ∘ π)
  refine Law.ex_mono _ fun s => Law.pr_mono _ fun g => mt fun decodes => findError_eq far coset light hj ?_
  have word : (x + e) ∘ π + (e + firstBits n j) ∘ π = (x + firstBits n j) ∘ π := funext fun i => by
    simp only [Function.comp, Pi.add_apply, add_assoc, CharTwo.add_cancel_left]
  rw [add_assoc, word] at decodes
  ext i
  simp only [disguisedRun, decodes, Function.comp, Pi.add_apply, Equiv.apply_symm_apply, CharTwo.add_cancel_right]

/-! ## A family of codes -/

/-- **Lemma 4.2, without the circuit.** Let `𝒟` decode `w` random errors in a family `𝒜` of codes with linear distance that
is closed under permutations. Then `findError` finds any fixed error of weight at most `w / 2` in nearly as large a share of
the family, whichever words `x i` of the cosets it is given. -/
theorem sum_missProb_le {𝒜 : Finset (BinaryCode n)} (closed : ∀ C ∈ 𝒜, ∀ π : Equiv.Perm (Fin n), C.restrict π ∈ 𝒜)
    (far : ∀ C ∈ 𝒜, C.DistanceAtLeast (1 / 10 * n))
    (decodes : ∀ C ∈ 𝒜, failureProb C w (fun x => 𝒟.map fun g => g (echelon C, x)) ≤ κ)
    (pos : 0 < w) (few : 10 * w < n) (light : hammingNorm e ≤ w / 2)
    {ι : Type} (I : Finset ι) {code : ι → BinaryCode n} (distinct : Function.Injective code) (mem : ∀ i ∈ I, code i ∈ 𝒜)
    {x : ι → Str n} (coset : ∀ i, x i + e ∈ code i) :
    ∑ i ∈ I, missProb 𝒟 (code i) (x i) e ≤ #𝒜 * (κ + 4 / w) := by
  classical
  set misses := ∑ i ∈ I, missProb 𝒟 (code i) (x i) e
  have le_sum {φ : BinaryCode n → ℝ} (nonneg : ∀ C, 0 ≤ φ C) (le : ∀ i ∈ I, missProb 𝒟 (code i) (x i) e ≤ φ (code i)) :
      misses ≤ ∑ C ∈ 𝒜, φ C :=
    ((sum_le_sum le).trans_eq (sum_map I ⟨code, distinct⟩ φ).symm).trans
      (sum_le_sum_of_subset_of_nonneg (fun _ h => let ⟨i, hi, eq⟩ := mem_map.1 h; eq ▸ mem i hi) fun C _ _ => nonneg C)
  have permuted (π : Equiv.Perm (Fin n)) (e' : Str n) :
      ∑ C ∈ 𝒜, failsOn 𝒟 (C.restrict π) e' = ∑ C ∈ 𝒜, failsOn 𝒟 C e' :=
    (sum_map 𝒜 ⟨_, restrict_equiv_injective π⟩ (failsOn 𝒟 · e')).symm.trans (sum_congr (eq_of_subset_of_card_le
      (fun _ h => let ⟨C, hC, eq⟩ := mem_map.1 h; eq ▸ closed C hC π) (card_map _).ge) fun _ _ => rfl)
  -- For each likely weight, some number of flips makes the disguised error a uniform word of that weight.
  have byWeight (t : ℕ) : misses ≤
      ∑ C ∈ 𝒜, (fixedWeight n t).ex (failsOn 𝒟 C) + #𝒜 * if w / 2 ≤ |(t : ℝ) - w| then 1 else 0 := by
    split_ifs with atypical
    · refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ => failsOn_nonneg) ?_
      simpa using le_sum (fun _ => zero_le_one) fun _ _ => missProb_le_one
    obtain ⟨above, below⟩ := abs_lt.1 (not_le.1 atypical)
    obtain ⟨j, hj, rfl⟩ := exists_flipped_weight (e := e) (t := t) (Nat.cast_le (α := ℝ) |>.1 (by linarith))
      (Nat.cast_le (α := ℝ) |>.1 (by push_cast; linarith))
    have light' : 20 * hammingNorm e < n := Nat.cast_lt (α := ℝ) |>.1 (by push_cast; linarith)
    refine (le_sum
      (φ := fun C => (unif (Equiv.Perm (Fin n))).ex fun π => failsOn 𝒟 (C.restrict π) ((e + firstBits n j) ∘ π))
      (fun _ => Law.ex_nonneg _ _ fun _ => failsOn_nonneg)
      fun i hi => missProb_le (far _ (mem i hi)) (coset i) light' hj).trans_eq ?_
    simp only [← law_perm_eq_fixedWeight, ex_law, ← Law.ex_sum, permuted, mul_zero, add_zero]
  -- Average over the weight of noise.
  have n_pos : (0 : ℝ) < n := by linarith
  have noise : ∀ C ∈ 𝒜, ((binomial n (w / n)).ex fun t => (fixedWeight n t).ex (failsOn 𝒟 C)) ≤ κ := fun C hC => by
    rw [← Law.ex_bind, binomial_bind_fixedWeight (by positivity) ((div_le_one n_pos).2 (by linarith))]
    exact (Law.ex_comm _ _ _).trans_le (decodes C hC)
  have average := (binomial n (w / n)).const_le_ex byWeight
  rw [Law.ex_add, Law.ex_sum, Law.ex_const_mul, ← Law.pr_eq] at average
  rw [mul_add]
  exact average.trans (add_le_add (by simpa using sum_le_sum noise)
    (mul_le_mul_of_nonneg_left (pr_atypical_weight_le pos (by linarith)) (Nat.cast_nonneg _)))

end WorstCaseCodes
