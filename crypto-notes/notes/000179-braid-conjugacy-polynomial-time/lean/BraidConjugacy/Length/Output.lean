import BraidConjugacy.Statements
import Shared.Complexity.Machines.Basic
import Shared.Complexity.PolyTime

/-!
# A machine cannot write more than it has time for

So the algorithms bound the lengths of conjugators, and the pairs with only long conjugators show that no
polynomial-time algorithm for tuples can write its answer out.
-/

noncomputable section

namespace BraidConjugacy

open Complexity

variable {n : ℕ}

private theorem size_pair {α β : Type} [Coded α] [Coded β] (a : α) (b : β) :
    (enc (a, b)).size = (enc a).size + (enc b).size + 1 := rfl

private theorem codeLength_sigma {β : ℕ → Type} [∀ n, Coded (β n)] (b : β n) :
    codeLength (⟨n, b⟩ : Σ n, β n) = 2 * n + 1 + (enc b).size + 1 := by
  rw [codeLength_eq, ← size_enc_nat]; rfl

theorem BraidWord.size_le (w : BraidWord n) : (enc w).size ≤ w.length * (2 * n + 2) + 1 :=
  size_enc_list_le (k := 2 * n + 1) fun ⟨i, sign⟩ _ => by
    have : (enc sign).size ≤ 3 := by cases sign <;> decide
    have := i.isLt
    rw [size_pair, show (enc i).size = 2 * i + 1 from size_enc_nat i]
    omega

/-- A machine writes at most one letter in each step. -/
theorem length_le_time {M : TuringMachine} {x : List Bool} {φ : BraidWord n} {t : ℕ}
    (h : M.Outputs x (encode (some φ)) t) : φ.length ≤ t := by
  have : (encode (some φ)).length = (enc φ).size + 1 + 1 := codeLength_eq (some φ)
  have := h.length_le
  have := length_lt_size_enc φ
  omega

/-- **Conjugate braids have a conjugator of polynomial length**, namely the one that the algorithm writes. -/
theorem ConjugacyInPolynomialTime.shortConjugators (h : ConjugacyInPolynomialTime) : ShortConjugators := by
  obtain ⟨solve, ⟨M, c, time⟩, correct⟩ := h
  refine ⟨6 * c, fun n f f' conj => ?_⟩
  by_cases e : f = f'
  · exact ⟨[], by simp [e, show BraidWord.value ([] : BraidWord n) = 1 from rfl], Nat.zero_le _⟩
  have two : 2 ≤ n := by
    obtain _ | ⟨⟨i, _⟩, _⟩ := f
    · obtain _ | ⟨⟨i, _⟩, _⟩ := f'
      exacts [absurd rfl e, by have := i.isLt; omega]
    · have := i.isLt; omega
  specialize correct n f f'
  specialize time ⟨n, f, f'⟩
  generalize solve ⟨n, f, f'⟩ = answer at correct time
  obtain _ | φ := answer
  · exact absurd conj correct
  refine ⟨φ, correct, (length_le_time time).trans ?_⟩
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c
  rw [codeLength_sigma (β := fun n => BraidWord n × BraidWord n), size_pair]
  calc _ ≤ 2 ^ 4 * (n + f.length + f'.length) ^ 2 := by
        have := Nat.mul_le_mul (show f.length + f'.length + 2 ≤ n + f.length + f'.length by omega)
          (show 2 * n + 2 ≤ 16 * (n + f.length + f'.length) by omega)
        linarith [f.size_le, f'.size_le]
    _ ≤ (n + f.length + f'.length) ^ 4 * (n + f.length + f'.length) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 4)
    _ = _ := (pow_add _ 4 2).symm

/-- No power of `x` keeps up with `exp (c √(x log x))`, because `log x = o(x)`. -/
theorem eventually_pow_lt_exp {c : ℝ} (pos : 0 < c) (d : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, x ^ d < Real.exp (c * √(x * Real.log x)) := by
  filter_upwards [(Real.isLittleO_log_id_atTop.const_mul_left (((d + 1) / c) ^ 2)).eventuallyLE,
    Filter.eventually_gt_atTop 1] with x small one
  have log := Real.log_pos one
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by positivity)] at small
  have root : (d + 1) / c * Real.log x ≤ √(x * Real.log x) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [div_mul_eq_mul_div, div_le_iff₀' pos] at root
  rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_pow]
  linarith

/-- An ordinary word is an extended word, whose size is its length. -/
theorem BraidWord.exists_extendedWord {n : ℕ} (w : BraidWord n) :
    ∃ v : ExtendedWord n, v.value = w.value ∧ v.size = w.length :=
  ⟨w.map .artin, by simp [ExtendedWord.value, BraidWord.value, FreeGroup.evalWord, Function.comp_def],
    by simp [ExtendedWord.size, Function.comp_def]⟩

/-- **No polynomial-time algorithm can write out conjugators of tuples.** -/
theorem PairsWithOnlyLongConjugators.not_wordsInPolynomialTime (h : PairsWithOnlyLongConjugators) :
    ¬ WordsInTimePolynomialIn fun _ => 0 := by
  rintro ⟨solve, ⟨M, d, time⟩, correct⟩
  obtain ⟨c, pos, C, n₀, pairs⟩ := h
  obtain ⟨n, large, outgrows⟩ :=
    ((Filter.eventually_ge_atTop (n₀ + 6 * C + 20)).and (eventually_pow_lt_exp pos (3 * d)).natCast_atTop).exists
  obtain ⟨f, h, h', short, ⟨ψ, conj⟩, long⟩ := pairs n (by omega)
  specialize correct n [(f, f), (h, h')]
  specialize time ⟨n, [(f, f), (h, h')]⟩
  generalize solve ⟨n, [(f, f), (h, h')]⟩ = answer at correct time
  obtain _ | φ := answer
  · exact correct ψ conj
  -- The input has at most `n ^ 3` bits.
  have length : φ.length ≤ n ^ (3 * d) := by
    rw [pow_mul]
    refine (length_le_time time).trans (Nat.pow_le_pow_left ?_ d)
    rw [codeLength_sigma (β := TuplePair), size_enc_cons, size_enc_cons, size_pair, size_pair,
      show (enc ([] : TuplePair n)).size = 1 from rfl]
    have := Nat.mul_le_mul short (show 2 * n + 2 ≤ 3 * n by omega)
    have := Nat.mul_le_mul_right (n * n) (show 6 * C + 20 ≤ n by omega)
    have : 20 ≤ n := by omega
    linarith [f.size_le, h.size_le, h'.size_le, Nat.le_mul_self n, Nat.zero_le (h.length * (2 * n + 2)),
      Nat.zero_le (h'.length * (2 * n + 2))]
  obtain ⟨v, value, size⟩ := BraidWord.exists_extendedWord φ
  exact (outgrows.trans_le (long v (value ▸ correct))).not_ge (by rw [size]; exact_mod_cast length)

/-- The input for `k` pairs of words of length at most `ℓ` has `O(n k ℓ)` bits. -/
theorem TuplePair.codeLength_le {ℓ : ℕ} (L : TuplePair n) (short : ∀ f ∈ L, f.1.length ≤ ℓ ∧ f.2.length ≤ ℓ) :
    codeLength (⟨n, L⟩ : Σ n, TuplePair n) ≤ 4 * (n + 1) * (L.length * (ℓ + 1) + 1) := by
  have := size_enc_list_le (l := L) (k := 4 * (n + 1) * ℓ + 3) fun f hf => by
    have := Nat.mul_le_mul_right (2 * n + 2) (short f hf).1
    have := Nat.mul_le_mul_right (2 * n + 2) (short f hf).2
    rw [size_pair]
    linarith [f.1.size_le, f.2.size_le]
  rw [codeLength_sigma (β := TuplePair)]
  nlinarith [Nat.zero_le (n * L.length)]

/-- The input for two words has `O(n ℓ)` bits, and at least one for each strand and each letter. -/
theorem BraidWord.codeLength_pair (f f' : BraidWord n) :
    n + f.length + f'.length ≤ codeLength (⟨n, f, f'⟩ : Σ n, BraidWord n × BraidWord n) ∧
      codeLength (⟨n, f, f'⟩ : Σ n, BraidWord n × BraidWord n) ≤ 2 * (n + 1) * (f.length + f'.length + 1) + 3 := by
  rw [codeLength_sigma (β := fun n => BraidWord n × BraidWord n), size_pair]
  exact ⟨by linarith [length_lt_size_enc f, length_lt_size_enc f'], by linarith [f.size_le, f'.size_le]⟩

/-- **The conjugator that the algorithm of Theorem 6.3(b) writes is no longer than Landau's bound allows.** -/
theorem TimePolynomialInLargestOrder.noLongerConjugators (h : TimePolynomialInLargestOrder) (landau : LandauBound) :
    NoLongerConjugators := by
  obtain ⟨solve, ⟨M, c, time⟩, correct⟩ := h
  obtain ⟨C, order⟩ := landau
  refine ⟨c * |C|, 7 * c, fun n ℓ L short ⟨ψ, conj⟩ => ?_⟩
  specialize correct n L
  specialize time ⟨n, L⟩
  generalize solve ⟨n, L⟩ = answer at correct time
  obtain _ | φ := answer
  · exact absurd conj (correct ψ)
  refine ⟨φ, correct, (Nat.cast_le.2 (length_le_time time)).trans ?_⟩
  have input : codeLength (⟨n, L⟩ : Σ n, TuplePair n) + 2 ≤ (n + L.length + ℓ + 2) ^ 7 := by
    have := L.codeLength_le short
    generalize hs : n + L.length + ℓ + 2 = s
    have : L.length * (ℓ + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have : 4 * (n + 1) * (L.length * (ℓ + 1) + 1) ≤ 4 * s * (s * s + 1) := Nat.mul_le_mul (by omega) (by omega)
    have two : 2 ≤ s := by omega
    have : 2 ^ 4 * s ^ 3 ≤ s ^ 4 * s ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two 4)
    have : s ^ 1 ≤ s ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have one : 1 ≤ Real.exp (|C| * √(n * Real.log n)) := Real.one_le_exp (by positivity)
  have order := (order n L).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)))
  rw [mul_assoc, Real.exp_nat_mul, pow_mul, ← mul_pow, Nat.cast_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ c
  have input : (codeLength (⟨n, L⟩ : Σ n, TuplePair n) + 2 : ℝ) ≤ (n + L.length + ℓ + 2) ^ 7 := by exact_mod_cast input
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (codeLength (⟨n, L⟩ : Σ n, TuplePair n))]

end BraidConjugacy
