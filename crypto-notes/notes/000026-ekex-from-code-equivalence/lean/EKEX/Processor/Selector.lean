import EKEX.Processor.Banks
import EKEX.Cost.Counting
import Shared.Quantum.Programs.Rewrites

/-! # A circuit finds the home of an address

It subtracts the start of each bank from the address, looks whether the bank has a cell at that offset, and keeps the last bank that does. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {k n L U : ℕ} {W K Slot : Type} [Bits K]

/-! ## The wires of an access -/

theorem hasCirc_overwrite {μ : Type} [Fintype W] [Fintype μ] (e : μ ↪ W) : HasCirc (fun x : (W → Bool) × (μ → Bool) => overwrite e x.2 x.1) 0 :=
  Circuit.recode Circuit.input fun ⟨w, _⟩ => by
    by_cases h : w ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      exact ⟨.inr ⟨i, ()⟩, fun x => congrArg F2.ofBool (overwrite_apply e x.2 x.1 i)⟩
    · exact ⟨.inl ⟨w, ()⟩, fun x => congrArg F2.ofBool (overwrite_of_notMem e x.2 x.1 h)⟩

theorem hasCirc_setData [Fintype W] (port : Port k ↪ W) : HasCirc (fun x : (W → Bool) × Cell => setData port x.1 x.2) 0 := hasCirc_overwrite _

theorem hasCirc_work [Fintype W] (port : Port k ↪ W) (few : Fintype.card W ≤ 2 ^ 40) :
    HasCirc (fun x : (W → Bool) × Cell => work port x.1 x.2) (2 ^ 42) := by
  have := hasCirc_setData port
  circuit [work, exchanges, show ∀ z, dataOf port z = fun i => z (dataWires port i) from fun _ => rfl,
    show ∀ v v', addCells v v' = fun i => v i ^^ v' i from fun _ _ => rfl]

/-! ## Arithmetic -/

/-- The last `m` binary digits of a number. -/
def lowDigits (m x : ℕ) : Fin m → Bool := fun j => x.testBit j

theorem eq_iff_lowDigits {m x y : ℕ} (small : y < 2 ^ m) : x = y ↔ (∀ j, m ≤ j → x.testBit j = false) ∧ lowDigits m x = lowDigits m y := by
  have high (j) (h : m ≤ j) : y.testBit j = false := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right two_pos h))
  refine ⟨by rintro rfl; exact ⟨high, rfl⟩, fun ⟨zeros, same⟩ => Nat.eq_of_testBit_eq fun j => ?_⟩
  rcases lt_or_ge j m with h | h
  exacts [congrFun same ⟨j, h⟩, (zeros j h).trans (high j h).symm]

theorem ofBits_lowDigits {m x : ℕ} (small : x < 2 ^ m) : Nat.ofBits (lowDigits m x) = x := (Nat.ofBits_testBit x m).trans (Nat.mod_eq_of_lt small)

theorem lowDigits_inj {m x y : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m) : lowDigits m x = lowDigits m y ↔ x = y := by
  rw [← ofBits_injective.eq_iff, ofBits_lowDigits hx, ofBits_lowDigits hy]

/-- Subtraction with a borrow, digit by digit. -/
theorem exists_subtraction (k : ℕ) : ∃ f : Bool × Address k × Address k → Bool × Address k, HasCirc f (64 * k) ∧
    ∀ c s a, Nat.ofBits a + 2 ^ k * (f (c, s, a)).1.toNat = Nat.ofBits s + Nat.ofBits (f (c, s, a)).2 + c.toNat := by
  induction k with
  | zero => exact ⟨fun x => (x.1, x.2.1), (IsProj.id.fst.prodMk IsProj.id.snd.fst).hasCirc, by simp⟩
  | succ k ih =>
    obtain ⟨f, circuit, right⟩ := ih
    obtain ⟨digit, adds⟩ : ∃ digit : Bool × Bool × Bool → Bool × Bool,
        ∀ c s a, a.toNat + 2 * (digit (c, s, a)).1.toNat = s.toNat + (digit (c, s, a)).2.toNat + c.toNat :=
      ⟨fun (c, s, a) => (if a then s && c else s || c, c ^^ s ^^ a), by decide⟩
    have table : HasCirc digit 64 := (HasCirc.table digit).mono (by simp [len_prod, len_bool])
    have first : HasCirc (fun x : Bool × Address (k + 1) × Address (k + 1) => digit (x.1, x.2.1 0, x.2.2 0)) 64 := table.comp_proj (by fun_prop)
    have rest := circuit.comp_proj (f := fun x : (Bool × Address (k + 1) × Address (k + 1)) × Bool × Bool =>
      (x.2.1, fun i : Fin k => x.1.2.1 i.succ, fun i : Fin k => x.1.2.2 i.succ)) (by fun_prop)
    have both := Circuit.share _ _ first (Circuit.share _ (fun x => (x.2.1, vecCons x.1.2.2 x.2.2)) rest (t := 0) (by circuit))
    refine ⟨_, both.mono (by omega), fun c s a => ?_⟩
    simp only [Nat.ofBits_succ, Function.comp_def, cons_val_zero, cons_val_succ]
    rw [pow_succ]
    linarith [adds c (s 0) (a 0), right (digit (c, s 0, a 0)).1 (fun i => s i.succ) fun i => a i.succ]

/-- A flag and a number of 58 bits. -/
abbrev Offset : Type := Bool × (Fin 58 → Bool)

/-- The offset of an address from a start, if it is small. -/
theorem exists_offset (short : k ≤ 260) : ∃ f : Address k × Address k → Offset, HasCirc f (2 ^ 20) ∧
    ∀ s a, ∀ i < 2 ^ 58, f (s, a) = (true, lowDigits 58 i) ↔ Nat.ofBits a = Nat.ofBits s + i := by
  obtain ⟨sub, circuit, right⟩ := exists_subtraction k
  obtain ⟨narrow, cheap, narrows⟩ : ∃ narrow : Bool × Address k → Offset, HasCirc narrow (2 ^ 15) ∧
      ∀ x, ∀ i < 2 ^ 58, narrow x = (true, lowDigits 58 i) ↔ x.1 = false ∧ Nat.ofBits x.2 = i := by
    refine ⟨fun x => (decide (x.1 = false ∧ ∀ j : Fin k, 58 ≤ j.val → x.2 j = false), fun j => if h : j.val < k then x.2 ⟨j, h⟩ else false),
      by circuit, fun x i small => ?_⟩
    rw [eq_iff_lowDigits small, Prod.mk.injEq, decide_eq_true_eq, and_assoc]
    refine and_congr_right' (and_congr ?_ (by simp only [funext_iff, lowDigits, Nat.testBit_ofBits]))
    simp only [Nat.testBit_ofBits, dite_eq_right_iff]
    exact ⟨fun h j large inside => h ⟨j, inside⟩ large, fun h j large => h j large j.2⟩
  refine ⟨fun x => narrow (sub (false, x)), (Circuit.after cheap _ (circuit.comp_proj ((IsProj.const false).prodMk .id))).mono (by omega),
    fun s a i small => ?_⟩
  have inside := Nat.ofBits_lt_two_pow (sub (false, s, a)).2
  have := right false s a
  rw [narrows _ i small]
  cases h : (sub (false, s, a)).1 <;> simp [h] at this ⊢ <;> omega

/-! ## The selector -/

/-- The unit of our gate counts is a little more than the number of cells in all banks. `K` is the type of the classical data. -/
structure Sized (U : ℕ) (W K Slot : Type) [Fintype W] [Bits K] [Fintype Slot] : Prop where
  large : 2 ^ 56 ≤ U
  wires : Fintype.card W ≤ 2 ^ 40
  data : len K ≤ U
  slots : Fintype.card Slot ≤ U

/-- A circuit computes whether there is an access, whether it goes to the memory, and a short name from which each cell of a bank can tell
whether it is meant. -/
def Locates (U : ℕ) (flag : K → Bool) (home : K → Address k → Address k ⊕ Slot) : Prop :=
  (∀ c a b, home c a = .inl b → a = b) ∧
  ∃ (σ : Type) (_ : Bits σ) (select : K × Address k → (Bool × Bool) × σ) (test : Slot → σ → Bool),
    len σ ≤ U ∧ HasCirc select (130 * U) ∧ (∀ x, HasCirc (test x) 59) ∧
    ∀ c a, (select (c, a)).1 = (flag c, flag c && (home c a).isLeft) ∧ ∀ x, test x (select (c, a)).2 ↔ flag c ∧ home c a = .inr x

/-- The unit for `n` sessions. -/
def unit (n : ℕ) : ℕ := n * (2 ^ 57 + 2 ^ 50)

theorem locates (short : k ≤ 260) (pos : 1 ≤ n) (few : n ≤ 2 ^ 32) (room : L ≤ 2 ^ 57 + 2 ^ 10) {flag : K → Bool}
    {present : K → Fin n × Fin L → Bool} {starts : K → Starts n k} (parts : IsProj fun c => (flag c, present c, starts c)) :
    Locates (unit n) flag fun c => home (present c) (starts c) := by
  classical
  obtain ⟨offset, cheap, offsets⟩ := exists_offset short
  have small (i : Fin L) : i.val < 2 ^ 58 := by omega
  -- In each bank, the cell that was written to the address.
  obtain ⟨find, finds, found⟩ : ∃ find : (Fin n × Fin L → Bool) × Starts n k × Address k → Fin n → Offset, HasCirc find (n * 2 ^ 64) ∧ ∀ p st a j,
      ((find (p, st, a) j).1 ↔ ∃ i, Hit p st a (j, i)) ∧ ∀ i : Fin L, find (p, st, a) j = (true, lowDigits 58 i) ↔ Hit p st a (j, i) := by
    have check (j : Fin n) : HasCirc (fun y : ((Fin n × Fin L → Bool) × Starts n k × Address k) × Offset =>
        (decide ((y.1.2.1 j).isSome ∧ ∃ i : Fin L, y.2 = (true, lowDigits 58 i) ∧ y.1.1 (j, i)), y.2.2)) (2 ^ 64 - 2 ^ 21) := by circuit
    refine ⟨_, Circuit.table _ (Fintype.card_fin n).le fun j => (Circuit.share (fun x => offset ((x.2.1 j).getD x.2.2, x.2.2)) _ (s := 2 ^ 21)
      (by circuit) (check j)).mono (by decide), fun p st a j => ?_⟩
    rcases h : st j with _ | s
    · simp [Hit, h]
    have at' (i : Fin L) := offsets s a i (small i)
    simp only [Hit, h, Option.getD_some, Option.isSome_some, true_and, Option.some.injEq, exists_eq_left', decide_eq_true_eq, Prod.mk.injEq, ← at']
    refine ⟨exists_congr fun _ => and_comm, fun i => ⟨fun ⟨⟨i', e, there⟩, same⟩ => ?_, fun ⟨there, e⟩ => ⟨⟨i, e, there⟩, by rw [e]⟩⟩⟩
    obtain rfl : i' = i := Fin.ext ((lowDigits_inj (small _) (small _)).1 (by rwa [e] at same))
    exact ⟨there, e⟩
  have latest : HasCirc (fun y : Bool × (Fin n → Offset) => ((y.1, decide (y.1 ∧ ∀ j, ¬(y.2 j).1)),
      fun j => (decide (y.1 ∧ (y.2 j).1 ∧ ∀ j', (y.2 j').1 → j' ≤ j), (y.2 j).2))) (n * 2 ^ 36 + 2 ^ 36) := by
    refine (Circuit.pair (s := 2 ^ 36) (by circuit) (Circuit.table (s := 2 ^ 36) _ (Fintype.card_fin n).le fun j => ?_)).mono (by omega)
    circuit
  have given := parts.comp (IsProj.id (α := K × Address k)).fst
  refine ⟨fun _ _ _ e => (home_eq_inl.1 e).1, Fin n → Offset, inferInstance, _, fun x y => decide (y x.1 = (true, lowDigits 58 x.2)),
    by simp [unit, len_fun, len_prod, len_bool]; omega, (Circuit.after latest _ (Circuit.pair (given.fst.hasCirc (s := 0))
      (finds.comp_proj (given.snd.fst.prodMk (given.snd.snd.prodMk IsProj.id.snd))))).mono (by unfold unit; omega),
    fun x => ((hasCirc_decide.2 (hasCirc_eq_const _)).comp_proj (IsProj.apply x.1)).mono (by simp [len_fun, len_prod, len_bool]),
    fun c a => ⟨?_, fun x => ?_⟩⟩
  · refine congrArg _ (Bool.eq_iff_iff.2 ?_)
    simp [(found _ _ _ _).1, Sum.isLeft_iff, home_eq_inl, -Bool.not_eq_true]
  · have := (found (present c) (starts c) a x.1).2 x.2
    simp only [decide_eq_true_eq, Prod.mk.injEq, home_eq_inr, Latest]
    rw [← this, Prod.ext_iff]
    simp only [(found _ _ _ _).1, forall_exists_index, Prod.forall]
    tauto

end EKEX.Unrolling
