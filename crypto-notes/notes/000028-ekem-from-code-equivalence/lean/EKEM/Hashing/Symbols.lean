import EKEM.Background.Strings
import EKEM.Hashing.Reprogramming

/-! # Rejection sampling, and adding to its result -/

noncomputable section
namespace EKEM
open Finset

variable (y : List F) (s : ℕ → Bool)

/-- The symbols from the first `N` samples. -/
def symbolsUpTo (s : ℕ → Bool) (N : ℕ) : List F :=
  (((List.range N).map (sample s)).filter (· < 37 ^ 3)).flatMap fun x : ℕ => [(x : F), (x / 37 : ℕ), (x / 37 ^ 2 : ℕ)]

theorem readSymbols_eq : readSymbols s = symbolsUpTo s samples := rfl

theorem sample_lt (i : ℕ) : sample s i < 2 ^ 16 := (number_lt _).trans_eq (by rw [length_first])

attribute [local irreducible] sample

theorem symbolsUpTo_succ (N : ℕ) : symbolsUpTo s (N + 1) = symbolsUpTo s N ++
    if sample s N < 37 ^ 3 then [(sample s N : F), (sample s N / 37 : ℕ), (sample s N / 37 ^ 2 : ℕ)] else [] := by
  simp only [symbolsUpTo, List.range_succ, List.map_append, List.filter_append, List.flatMap_append,
    List.map_singleton, List.append_cancel_left_eq]
  generalize sample s N = x, 37 ^ 3 = bound
  by_cases h : x < bound <;> simp [h]

theorem accepted_succ (N : ℕ) : accepted s (N + 1) = accepted s N + if sample s N < 37 ^ 3 then 1 else 0 := by
  simp [accepted, List.range_succ, List.countP_cons]

theorem length_symbolsUpTo (N : ℕ) : (symbolsUpTo s N).length = 3 * accepted s N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [symbolsUpTo_succ, accepted_succ, List.length_append, ih]; split_ifs <;> rfl

/-- Three symbols make an accepted sample, from which they are read back. -/
theorem digits_of_sum (v : ℕ → F) {x : ℕ} (hx : x = ∑ d ∈ range 3, 37 ^ d * (v d).val) :
    x < 37 ^ 3 ∧ [(x : F), (x / 37 : ℕ), (x / 37 ^ 2 : ℕ)] = [v 0, v 1, v 2] := by
  have cast (a : ℕ) (b : F) (h : a % 37 = b.val) : (a : F) = b := ZMod.val_injective 37 (by rwa [ZMod.val_natCast])
  simp only [sum_range_succ, sum_range_zero] at hx
  have := (v 0).val_lt
  have := (v 1).val_lt
  have := (v 2).val_lt
  exact ⟨by omega, by rw [cast x (v 0) (by omega), cast (x / 37) (v 1) (by omega), cast _ (v 2) (by omega)]⟩

theorem shiftedSample_lt_iff (i : ℕ) : shiftedSample y s i < 37 ^ 3 ↔ sample s i < 37 ^ 3 := by
  unfold shiftedSample
  split_ifs with h
  exacts [iff_of_true (digits_of_sum _ rfl).1 h.2, Iff.rfl]

theorem sample_addSymbols (i : ℕ) : sample (addSymbols y s) i = shiftedSample y s i := by
  have small : shiftedSample y s i < 2 ^ 16 := by
    unfold shiftedSample
    split_ifs
    exacts [(digits_of_sum _ rfl).1.trans (by norm_num), sample_lt s i]
  rw [sample]
  refine (congrArg number (first_eq_first.2 fun b hb => ?_)).trans (number_binary small)
  rw [addSymbols, show (16 * i + b) / 16 = i by omega, show (16 * i + b) % 16 = b by omega]

theorem accepted_addSymbols (i : ℕ) : accepted (addSymbols y s) i = accepted s i := by
  simp only [accepted, sample_addSymbols, shiftedSample_lt_iff]

theorem digits_addSymbols {i : ℕ} (hi : i < samples) (h : sample s i < 37 ^ 3) :
    [(shiftedSample y s i : F), (shiftedSample y s i / 37 : ℕ), (shiftedSample y s i / 37 ^ 2 : ℕ)] =
      [sample s i + y.getD (3 * accepted s i) 0, (sample s i / 37 : ℕ) + y.getD (3 * accepted s i + 1) 0,
        (sample s i / 37 ^ 2 : ℕ) + y.getD (3 * accepted s i + 2) 0] := by
  simpa only [pow_zero, pow_one, Nat.div_one, Nat.add_zero] using
    (digits_of_sum _ (show shiftedSample y s i = _ from ite_eq_left ⟨hi, h⟩)).2

theorem readSymbols_addSymbols : readSymbols (addSymbols y s) = (readSymbols s).mapIdx fun k x => x + y.getD k 0 := by
  suffices ∀ N ≤ samples, symbolsUpTo (addSymbols y s) N = (symbolsUpTo s N).mapIdx fun k x => x + y.getD k 0 by
    rw [readSymbols_eq, readSymbols_eq, this samples le_rfl]
  intro N hN
  induction N with
  | zero => rfl
  | succ N ih =>
    have three (a b c : F) (k : ℕ) : [a, b, c].mapIdx (fun i x => x + y.getD (i + k) 0) =
        [a + y.getD k 0, b + y.getD (k + 1) 0, c + y.getD (k + 2) 0] := by
      simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add, Nat.add_comm k]
    rw [symbolsUpTo_succ, symbolsUpTo_succ, List.mapIdx_append, ih (by omega), sample_addSymbols]
    by_cases h : sample s N < 37 ^ 3
    · rw [ite_eq_left h, ite_eq_left ((shiftedSample_lt_iff ..).2 h), digits_addSymbols y s hN h, length_symbolsUpTo, three]
    · rw [ite_eq_right h, ite_eq_right (mt (shiftedSample_lt_iff ..).1 h), List.mapIdx_nil]

theorem testBit_sample (k : ℕ) : (sample s (k / 16)).testBit (k % 16) = s k := by
  rw [sample, testBit_number, padded_first, decide_eq_true (by omega), Bool.true_and, Nat.div_add_mod]

theorem addSymbols_of_le {k : ℕ} (h : 16 * samples ≤ k) : addSymbols y s k = s k := by
  rw [addSymbols, shiftedSample, ite_eq_right (by omega), testBit_sample]

theorem addSymbols_injective : (addSymbols y).Injective := fun s s' eq => by
  suffices ∀ i, sample s i = sample s' i from funext fun k => by rw [← testBit_sample s, this, testBit_sample]
  intro i
  have same : shiftedSample y s i = shiftedSample y s' i := by rw [← sample_addSymbols, eq, sample_addSymbols]
  have count : accepted s i = accepted s' i := by rw [← accepted_addSymbols y, eq, accepted_addSymbols]
  have both : sample s i < 37 ^ 3 ↔ sample s' i < 37 ^ 3 := by rw [← shiftedSample_lt_iff y, same, shiftedSample_lt_iff]
  by_cases h : i < samples ∧ sample s i < 37 ^ 3
  · have digits := digits_addSymbols y s h.1 h.2
    rw [same, digits_addSymbols y s' h.1 (both.1 h.2), count] at digits
    simp only [List.cons.injEq, add_left_inj, ZMod.natCast_eq_natCast_iff', and_true] at digits
    omega
  · have h' := mt (And.imp_right both.2) h
    simpa only [shiftedSample, ite_eq_right h, ite_eq_right h'] using same

end EKEM
