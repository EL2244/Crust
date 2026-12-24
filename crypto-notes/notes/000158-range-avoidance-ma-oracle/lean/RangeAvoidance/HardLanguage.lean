import RangeAvoidance.Statements
import RangeAvoidance.Algorithm
import RangeAvoidance.Oracles.Machines
import RangeAvoidance.HardLanguage.Descriptions

/-!
# The hard language (Corollary 1.2)

The function that takes the description of a small circuit to its truth table stretches by one bit. The string that the
algorithm finds outside its range is the truth table of the hard language.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Filter

/-- For `n = 2 ^ m`: the truth table of the circuit of size `n / m` with a given description of `n - 1` bits. -/
def truthTable (A : Lang) (m n : ℕ) (d : Str (n - 1)) : Str (n - 1 + 1) :=
  fun i => F2.ofBool (described A m (n / m) (num d) (toBits (bin m i.val)))

/-- For `n = 2 ^ |x|`: the entry at `x` of the truth table `y`. -/
def entry (x : List Bool) (n : ℕ) (y : List F2) : Bool := decide (∃ i < n, toBits (bin x.length i) = x ∧ y.getD i 0 = 1)

/-- The language of Corollary 1.2, relative to `A`. -/
def hard (A : Lang) : Lang := {x | entry x (2 ^ x.length) (missing (truthTable A x.length (2 ^ x.length))) = true}

theorem evaluates_truthTable (A : Lang) {α : Type} {e : α → Tree} {m n : α → ℕ} (hm : PTime e m) (hn : PTime e n) :
    Evaluates e (fun a (_ : Unit) => truthTable A (m a) (n a)) (.to A) := by
  have length : PTime e fun a => n a - 1 := hn.subNat (.const 1)
  have entry := computes_of_oTime <| oTime_described A (e := ext (ext e fun a => Str (n a - 1)) fun p => Fin (n p.1 - 1 + 1))
    (m := fun p => m p.1.1) (s := fun p => n p.1.1 / m p.1.1) (D := fun p => num p.1.2)
    (x := fun p => toBits (bin (m p.1.1) p.2.val)) hm.weaken.weaken (hn.divNat hm).weaken.weaken
    (btime_num (PTime.var (e := e) (ι := fun a => Str (n a - 1))).weaken) (by ptime)
  have bit := Computes.apply entry (fun _ => F2.ofBool) PTime.var.f2OfBool
  exact ⟨length, length.succ, (Finds.table (e := ext e fun a => Str (n a - 1)) (ι := fun p => Fin (n p.1 - 1 + 1))
    (R := fun p _ i y => y = truthTable A (m p.1) (n p.1) p.2 i) (x := fun _ => 0)
    (.fin length.succ.weaken) (.const F2) (.const _) bit).mono fun _ _ _ => funext⟩

/-- The missing truth table is found in time polynomial in its length. -/
theorem hard_mem (A : Lang) : hard A ∈ ELoose (prMAWith A) := by
  have table := computes_missing (evaluates_truthTable A (e := enc) (m := fun p : List Bool × ℕ => p.1.length)
    (n := fun p => p.2) (by ptime) (by ptime))
  obtain ⟨Q, hQ, M, hM, run⟩ : InFP (prMAWith A) fun p : List Bool × ℕ =>
      entry p.1 p.2 (missing (truthTable A p.1.length p.2)) :=
    (table.apply (fun p y => entry p.1 p.2 y) (by unfold entry; ptime)).inFP
  exact ⟨Q, hQ, M, hM, fun O hO x => by rw [run O hO, hard, boolIndicator_setOf]⟩

/-- A small circuit for a missing table would have a description, and so put it in the range. -/
theorem hard_of_misses {A L : Lang} {m : ℕ} {y : List F2} (large : 640000 ≤ m) (h : Misses (truthTable A m (2 ^ m)) y)
    (table : ∀ x, x.length = m → (x ∈ L ↔ entry x (2 ^ m) y = true)) : ¬InOracleSize A (atLength L m) (2 ^ m / m) := by
  intro small
  obtain ⟨D, lt, describes⟩ := exists_description small
  obtain ⟨length, misses⟩ := h
  have size : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.two_pow_pos m)
  refine misses (bin _ D) (List.ext_getElem (by rw [length, List.length_ofFn]) fun i hi hi' => ?_)
  rw [List.length_ofFn, size] at hi
  have bit : toBits (bin m i) ∈ L ↔ y[i] = 1 := by
    rw [table _ (length_toBits _), entry, decide_eq_true_iff, length_toBits]
    refine ⟨fun ⟨j, hj, eq, one⟩ => ?_, fun one => ⟨i, hi, rfl, by simpa [hi'] using one⟩⟩
    obtain rfl : j = i := bin_injOn hj hi (by simpa using congrArg (ofBits m) eq)
    simpa [hi'] using one
  have value : described A m (2 ^ m / m) D (toBits (bin m i)) = L.boolIndicator (toBits (bin m i)) := describes _
  rw [List.getElem_ofFn, truthTable, num_bin (lt.trans_le (descriptions_le large rfl)), value,
    Bool.eq_iff_iff.2 (boolIndicator_eq_true.trans (bit.trans F2.toBool_eq_true.symm)), F2.ofBool_toBool]

/-- **Corollary 1.2, relative to every oracle.** -/
theorem hard_language_relativizes : HardLanguageRelativizes :=
  fun A => ⟨hard A, hard_mem A, eventually_atTop.2 ⟨_, fun _ large =>
    hard_of_misses large (misses_missing _) fun _ eq => eq ▸ Iff.rfl⟩⟩

/-- A circuit without oracle gates has the same size relative to any oracle. -/
theorem inOracleSize_of_inSize (A : Lang) {m s : ℕ} {f : (Fin m → Bool) → Bool} (h : InSize .binary f s) :
    InOracleSize A f s := by
  obtain ⟨C, binary, size, eval⟩ := h
  have binary : ∀ j, (C.gate j).arity ≤ 2 := binary
  exact ⟨C, fun x => congrFun (congrFun eval x) (), fun j => .inl (binary j), by simpa [binary] using size⟩

/-- **Corollary 1.2.** -/
theorem hard_language : HardLanguage :=
  let ⟨L, mem, hard⟩ := hard_language_relativizes ∅
  ⟨L, prMAWith_empty ▸ mem, hard.mono fun _ h small => h (inOracleSize_of_inSize ∅ small)⟩

end RangeAvoidance
