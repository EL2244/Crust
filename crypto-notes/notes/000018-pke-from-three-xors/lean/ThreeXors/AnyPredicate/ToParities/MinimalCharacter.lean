import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples
import Foundations.Prob.Characters

/-! # A smallest set of inputs that matters

Every non-constant real function of k bits has a nonempty set S of inputs such that its mean over the other inputs is a
constant plus a nonzero multiple of the parity character of S (`fo_min`). The proof takes a smallest S for which this
mean is not constant.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical

/-- A function of k bits that no change of a single bit affects is constant. -/
theorem eq_apply_zero_of_no_flip_matters {k : ℕ} {α : Type} (P : V k → α)
    (h : ∀ (i : Fin k) (w : V k), (P fun a => if a = i then 0 else w a) = P fun a => if a = i then 1 else w a)
    (w : V k) : P w = P 0 := by
  -- Setting one bit to 0 does not change the value.
  have one (i : Fin k) (w : V k) : (P fun a => if a = i then 0 else w a) = P w := by
    have e (b : F2) (hb : w i = b) : (fun a => if a = i then b else w a) = w := funext fun a => by
      by_cases c : a = i
      · rw [ite_eq_left c, c, hb]
      · rw [ite_eq_right c]
    rcases F2.eq_zero_or_one (w i) with c | c
    · exact congrArg P (e 0 c)
    · exact (h i w).trans (congrArg P (e 1 c))
  -- So the bits can be set to 0 one after another.
  have all : ∀ n, n ≤ k → (P fun a => if a.1 < n then 0 else w a) = P w := by
    intro n
    induction n with
    | zero => exact fun _ => congrArg P (funext fun a => ite_eq_right (Nat.not_lt_zero _))
    | succ n ih =>
      intro hn
      refine Eq.trans ?_ ((one ⟨n, hn⟩ _).trans (ih (by omega)))
      refine congrArg P (funext fun a => ?_)
      by_cases c : a = ⟨n, hn⟩
      · have : a.1 < n + 1 := by rw [c]; exact Nat.lt_succ_self n
        rw [ite_eq_left c, ite_eq_left this]
      · have ne : a.1 ≠ n := fun x => c (Fin.ext x)
        rw [ite_eq_right c]
        by_cases d : a.1 < n
        · rw [ite_eq_left d, ite_eq_left (by omega)]
        · rw [ite_eq_right d, ite_eq_right (by omega)]
  exact (all k le_rfl).symm.trans (congrArg P (funext fun a => ite_eq_left a.2))

variable {k : ℕ}

/-- The mean of m when the inputs in S are taken from z and the others are uniform. -/
def meanOutside (m : V k → ℝ) (S : Finset (Fin k)) (z : V k) : ℝ :=
  (unif (V k)).ex fun w => m fun i => if i ∈ S then z i else w i

/-- It depends only on the inputs in S. -/
theorem meanOutside_congr (m : V k → ℝ) {S : Finset (Fin k)} {z z' : V k} (h : ∀ a ∈ S, z a = z' a) :
    meanOutside m S z = meanOutside m S z' := by
  unfold meanOutside
  refine congrArg _ (funext fun y => congrArg m (funext fun a => ?_))
  by_cases d : a ∈ S
  · rw [ite_eq_left d, ite_eq_left d]; exact h a d
  · rw [ite_eq_right d, ite_eq_right d]

/-- Removing the input i from S averages over its two values. -/
theorem meanOutside_erase (m : V k → ℝ) {S : Finset (Fin k)} {i : Fin k} (hi : i ∈ S) (z : V k) :
    meanOutside m (S.erase i) z =
      (meanOutside m S (fun a => if a = i then 0 else z a) +
        meanOutside m S fun a => if a = i then 1 else z a) / 2 := by
  have l := congrArg (fun μ : Law (V k) => μ.ex fun w => m fun a => if a ∈ S.erase i then z a else w a)
      (law_update (K := fun _ : Fin k => F2) i)
  have e (w : V k) (b : F2) : (fun a => if a ∈ S.erase i then z a else Function.update w i b a) =
      fun a => if a ∈ S then (if a = i then b else z a) else w a := funext fun a => by
    by_cases c : a = i
    · subst c
      rw [ite_eq_right (fun h => (mem_erase.1 h).1 rfl), ite_eq_left hi, ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right c, Function.update_of_ne c]
      by_cases d : a ∈ S
      · rw [ite_eq_left d, ite_eq_left (mem_erase.2 ⟨c, d⟩)]
      · rw [ite_eq_right d, ite_eq_right fun h => d (mem_erase.1 h).2]
  refine l.symm.trans
    ((ex_unif_pair fun p : V k × F2 => m fun a => if a ∈ S.erase i then z a else Function.update p.1 i p.2 a).trans ?_)
  unfold meanOutside
  rw [← Law.ex_add, div_eq_mul_inv, mul_comm, ← Law.ex_const_mul]
  refine congrArg _ (funext fun w => ?_)
  rw [ex_unif_F2]
  simp only [e]
  ring

/-- If the mean over the inputs outside S is constant, then it is the overall mean. -/
theorem meanOutside_eq_ex_of_const (m : V k → ℝ) {S : Finset (Fin k)}
    (h : ∀ z z', meanOutside m S z = meanOutside m S z') (z : V k) : meanOutside m S z = (unif (V k)).ex m := by
  have l := congrArg (fun μ : Law (V k) => μ.ex m) (law_piecewise (K := fun _ : Fin k => F2) fun i => i ∈ S)
  refine Eq.trans ?_ ((ex_unif_pair fun p : V k × V k => m fun a => if a ∈ S then p.2 a else p.1 a).symm.trans l)
  rw [Law.ex_comm]
  exact ((unif (V k)).ex_const _).symm.trans (congrArg _ (funext fun z' => h z z'))

/-- For a smallest S on which the mean over the other inputs depends, that mean is the overall mean plus or minus β,
according to the parity on S. Indeed, averaging over one more input gives the overall mean, so each input in S reverses
the deviation from it. -/
theorem fo_min (m : V k → ℝ) (h : ∃ z z', m z ≠ m z') : ∃ (S : Finset (Fin k)) (β : ℝ), 0 < S.card ∧ β ≠ 0 ∧
    ∀ z, meanOutside m S z - (unif (V k)).ex m = F2.sign (∑ i ∈ S, z i) * β := by
  -- The set of all inputs has a non-constant mean, so there is a smallest such set S.
  have ex : ∃ n, ∃ S : Finset (Fin k), S.card = n ∧ ¬∀ z z', meanOutside m S z = meanOutside m S z' := by
    obtain ⟨z, z', ne⟩ := h
    have u (z : V k) : meanOutside m univ z = m z :=
      (congrArg _ (funext fun w => congrArg m (funext fun i => ite_eq_left (mem_univ i)))).trans ((unif (V k)).ex_const _)
    exact ⟨_, univ, rfl, fun a => ne ((u z).symm.trans ((a z z').trans (u z')))⟩
  obtain ⟨S, hS, nc⟩ := Nat.find_spec ex
  -- The deviation from the overall mean, times the character of S, is constant, since no single input changes it.
  have key (z : V k) : F2.sign (∑ i ∈ S, z i) * (meanOutside m S z - (unif (V k)).ex m) =
      F2.sign (∑ i ∈ S, (0 : V k) i) * (meanOutside m S 0 - (unif (V k)).ex m) := by
    refine eq_apply_zero_of_no_flip_matters
      (fun z : V k => F2.sign (∑ i ∈ S, z i) * (meanOutside m S z - (unif (V k)).ex m)) (fun i w => ?_) z
    show F2.sign (∑ a ∈ S, if a = i then 0 else w a) * (meanOutside m S (fun a => if a = i then 0 else w a) - _) =
      F2.sign (∑ a ∈ S, if a = i then 1 else w a) * (meanOutside m S (fun a => if a = i then 1 else w a) - _)
    by_cases hi : i ∈ S
    -- An input in S reverses both factors, because the mean for S without that input is constant.
    · have c : ∀ z z', meanOutside m (S.erase i) z = meanOutside m (S.erase i) z' := by_contra fun n =>
        Nat.find_min ex (hS ▸ card_erase_lt_of_mem hi) ⟨_, rfl, n⟩
      have e1 := (meanOutside_eq_ex_of_const m c w).symm.trans (meanOutside_erase m hi w)
      have e2 : (∑ a ∈ S, if a = i then (1 : F2) else w a) = (∑ a ∈ S, if a = i then 0 else w a) + 1 := by
        have e3 : (∑ a ∈ S, if a = i then (1 : F2) else 0) = 1 := by rw [sum_ite_eq', ite_eq_left hi]
        refine Eq.trans ?_ (congrArg (HAdd.hAdd _) e3)
        rw [← sum_add_distrib]
        refine sum_congr rfl fun a _ => ?_
        by_cases d : a = i
        · rw [ite_eq_left d, ite_eq_left d, ite_eq_left d, zero_add]
        · rw [ite_eq_right d, ite_eq_right d, ite_eq_right d, add_zero]
      rw [e2, F2.sign_add, F2.sign_one, e1]
      ring
    -- An input outside S changes neither.
    · have n (a : Fin k) (d : a ∈ S) : (if a = i then (0 : F2) else w a) = if a = i then 1 else w a := by
        have : ¬a = i := fun x => hi (x ▸ d)
        rw [ite_eq_right this, ite_eq_right this]
      have e1 : meanOutside m S (fun a => if a = i then 0 else w a) =
          meanOutside m S fun a => if a = i then 1 else w a := meanOutside_congr m n
      rw [e1, sum_congr rfl n]
  -- That constant is β.
  have fin (z : V k) : meanOutside m S z - (unif (V k)).ex m =
      F2.sign (∑ i ∈ S, z i) * (F2.sign (∑ i ∈ S, (0 : V k) i) * (meanOutside m S 0 - (unif (V k)).ex m)) := by
    rw [← key z]
    rcases F2.eq_zero_or_one (∑ i ∈ S, z i) with c | c
    · rw [c, F2.sign_zero]; ring
    · rw [c, F2.sign_one]; ring
  -- If S were empty or β were zero, the mean for S would be constant.
  refine ⟨S, _, Nat.pos_of_ne_zero fun z => nc fun a b => ?_, fun z => nc fun a b => ?_, fin⟩
  · have em (i : Fin k) : ¬i ∈ S := fun x => by have := card_pos.2 ⟨i, x⟩; omega
    exact meanOutside_congr m fun i x => absurd x (em i)
  · have x := fin a
    have y := fin b
    rw [z, mul_zero] at x y
    linarith

end NoisyPredicate
