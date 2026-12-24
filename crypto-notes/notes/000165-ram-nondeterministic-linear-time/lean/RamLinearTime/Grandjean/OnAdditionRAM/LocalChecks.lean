import RamLinearTime.Definitions
import RamLinearTime.Grandjean.OnAdditionRAM.Audit
import RamLinearTime.Programming.Subroutines

/-! # A normal form for nondeterministic linear time

A word RAM may as well do all its guessing first, and then make `O(n)` independent checks of constant time each. What it guesses is the
transcript of its computation, which the checks audit. -/

namespace RamLinearTime.OnAdditionRAM

open Complexity.WordRAM Finset

/-- The members `x` of `L`, and nothing else, have a witness `y` of `K n` numbers less than `n` that passes `K n` checks, each of which
takes constant time on a word RAM. -/
structure LocalChecks (L : Language) where
  K : ℕ
  check : (x y : List ℕ) → (i : ℕ) → Prop
  quick : ∀ {α : Type} {C : ConstTime α} {x y : α → List ℕ} {i : α → ℕ}, C.List x → C.List y → C.Num i →
    C.Test fun a => check (x a) (y a) (i a)
  complete : ∀ x ∈ L, ∃ y ∈ strings x.length (K * x.length), ∀ i, check x.entries y i
  sound : ∀ (x : Input) y, (∀ i < K * x.length, check x.entries y i) → x ∈ L

/-- A witness holds seven interleaved arrays, whose entries have `c` digits in the base `n`. This is the entry `j` of the array `r`. -/
def column (n c : ℕ) (y : List ℕ) (r j : ℕ) : ℕ := ∑ e ∈ range c, y.getD (c * (7 * j + r) + e) 0 * n ^ e

theorem exists_columns {n c m length : ℕ} (F : ℕ → ℕ → ℕ) (pos : 0 < n) (room : c * (7 * m) ≤ length) :
    ∃ y ∈ strings n length, ∀ r < 7, ∀ j, column n c y r j = if j < m then F r j % n ^ c else 0 := by
  refine ⟨(List.range length).map fun i => (if i / c / 7 < m then F (i / c % 7) (i / c / 7) else 0) / n ^ (i % c) % n,
    ⟨by simp, List.forall_mem_map.2 fun _ _ => Nat.mod_lt _ pos⟩, fun r seven j => ?_⟩
  rw [show (if j < m then F r j % n ^ c else 0) = (if j < m then F r j else 0) % n ^ c by split <;> simp, ← sum_digits]
  refine sum_congr rfl fun e mem => congrArg (· * _) ?_
  have lt := mem_range.1 mem
  obtain ⟨high, low⟩ := (Nat.div_mod_unique (a := c * (7 * j + r) + e) (Nat.zero_lt_of_lt lt)).2 ⟨Nat.add_comm .., lt⟩
  by_cases inside : c * (7 * j + r) + e < length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range inside, Option.map_some, Option.getD_some, high, low,
      show (7 * j + r) / 7 = j by omega, show (7 * j + r) % 7 = r by omega]
  · have beyond : ¬ j < m := fun _ => inside <|
      (Nat.add_lt_add_left lt _).trans_le ((Nat.mul_le_mul_left c (show 7 * j + r + 1 ≤ 7 * m by omega)).trans room)
    simp [inside, beyond]

/-- The logarithm of `n` and its power of two can be guessed, and checked by shifting. -/
theorem shifts_iff {n l Q : ℕ} (pos : n ≠ 0) : (n >>> l = 1 ∧ Q >>> l = 1 ∧ (Q - 1) >>> l = 0) ↔ l = n.log2 ∧ Q = 2 ^ l := by
  have power := Nat.two_pow_pos l
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_eq_iff power, eq_comm (a := l), Nat.log2_eq_iff pos]
  omega

variable {M : Machine} (sim : Simulation M.program)

/-- The check at `i` that the seven arrays `F` describe a computation in which `M` accepts `x` within `t` steps. They hold `⌊log n⌋`, its
power of two, the guesses of `M`, the states, the values found, the sorted order and its inverse. -/
def AcceptingAt (x : List ℕ) (t : ℕ) (F : ℕ → ℕ → ℕ) (i : ℕ) : Prop :=
  let W := (2 * F 1 0) ^ (M.factor + 1)
  (x.length >>> F 0 0 = 1 ∧ F 1 0 >>> F 0 0 = 1 ∧ (F 1 0 - 1) >>> F 0 0 = 0) ∧
  Audit (sim.automaton W x (F 2)) t (F 3) (F 4) (F 5) (F 6) i ∧ sim.answer W (F 3 t) = 1 + 1

theorem words_eq (M : Machine) (x : Input) : (2 * 2 ^ x.length.log2) ^ (M.factor + 1) = 2 ^ M.wordLength x.entries := by
  rw [Machine.wordLength, x.scale_eq, pow_mul', pow_succ' 2]

theorem accepts_of_acceptingAt {x : Input} {t : ℕ} {F : ℕ → ℕ → ℕ} (h : ∀ i ≤ t, AcceptingAt sim x.entries t F i) :
    ∃ r, M.program.Outputs (M.wordLength x.entries) x.entries r [1] t := by
  obtain ⟨log, power⟩ := (shifts_iff (Nat.two_pos.trans_le x.two_le).ne').1 (h t le_rfl).1
  simp only [AcceptingAt, power, log, words_eq] at h
  exact sim.sound _ _ (F 2) _ _ ((consistent_of_audit fun i le => (h i le).2.1).eq_state ▸ (h t le_rfl).2.2)

theorem exists_acceptingAt {x : Input} {r : List ℕ} {t c length : ℕ}
    (accepts : M.program.Outputs (M.wordLength x.entries) x.entries r [1] t)
    (fits : x.length + t + (2 * x.length) ^ (M.factor + 1) + ((2 * x.length) ^ (M.factor + 1) + 2) ^ sim.size < x.length ^ c)
    (room : c * (7 * (t + 1)) ≤ length) : ∃ y ∈ strings x.length length, ∀ i, AcceptingAt sim x.entries t (column x.length c y) i := by
  have pos : 0 < x.length := Nat.two_pos.trans_le x.two_le
  have power_le := Nat.log2_self_le pos.ne'
  have log_le := Nat.log2_le_self x.length
  have words_le : 2 ^ M.wordLength x.entries ≤ (2 * x.length) ^ (M.factor + 1) := words_eq M x ▸ Nat.pow_le_pow_left (by omega) _
  obtain ⟨g, word, finite, answer⟩ := sim.complete _ _ _ _ _ accepts
  have below := (sim.below (2 ^ M.wordLength x.entries) x.entries g).mono (N' := x.length ^ c)
    ((Nat.pow_le_pow_left (Nat.add_le_add_right words_le 2) _).trans (by omega))
  generalize hA : sim.automaton (2 ^ M.wordLength x.entries) x.entries g = A at answer below
  obtain ⟨order, rank, sorted⟩ := exists_sorted A.cell t
  obtain ⟨y, mem, columns⟩ := exists_columns
    ([fun _ => x.length.log2, fun _ => 2 ^ x.length.log2, g, A.state, A.found, order, rank].getD · 0) pos room
  generalize hF : column x.length c y = F at columns
  have read (r : ℕ) {j v : ℕ} (le : j ≤ t) (lt : v < x.length ^ c) (seven : r < 7 := by decide)
      (eq : [fun _ => x.length.log2, fun _ => 2 ^ x.length.log2, g, A.state, A.found, order, rank].getD r 0 j = v := by rfl) :
      F r j = v := by
    rw [columns r seven, ite_eq_left (by omega), eq, Nat.mod_eq_of_lt lt]
  have log : F 0 0 = x.length.log2 := read 0 t.zero_le (by omega)
  have power : F 1 0 = 2 ^ x.length.log2 := read 1 t.zero_le (by omega)
  have guesses : F 2 = g := funext fun j => by
    by_cases le : j ≤ t
    · exact read 2 le (by have := word j; omega)
    · rw [columns 2 (by omega), ite_eq_right (by omega), finite j (by omega)]
  have state (j) (le : j ≤ t) : F 3 j = A.state j := read 3 le (below.state j)
  have found (j) (lt : j < t) : F 4 j = A.found j := read 4 lt.le (below.memory ..)
  have order_eq (j) (lt : j < t) : F 5 j = order j := read 5 lt.le (by have := (sorted j lt).1; omega)
  have rank_eq (j) (lt : j < t) : F 6 j = rank j := read 6 lt.le (by have := (sorted j lt).2.1; omega)
  refine ⟨y, mem, fun i => ?_⟩
  simp only [hF, AcceptingAt, log, power, words_eq, guesses, hA, state t le_rfl]
  refine ⟨(shifts_iff pos.ne').2 ⟨rfl, rfl⟩, audit_of_true state found (fun k lt => ?_) i, answer⟩
  simpa +contextual only [SortedAt, order_eq, rank_eq, lt, (sorted k lt).2.1] using sorted k lt

/-- **Every language in `NTIME(n)` has local checks.** -/
theorem nonempty_localChecks {L : Language} (mem : L ∈ NTIME fun n => n) : Nonempty (LocalChecks L) := by
  obtain ⟨M, K, accepts⟩ := mem
  obtain ⟨sim⟩ := nonempty_simulation M.program
  have length := polynomial_self Input.length
  obtain ⟨c, fits⟩ := exists_lt_pow (n := Input.length) Input.two_le fun x =>
    x.length + K * x.length + (2 * x.length) ^ (M.factor + 1) + ((2 * x.length) ^ (M.factor + 1) + 2) ^ sim.size
  have rows (x : Input) : K * x.length + 1 ≤ (K + 1) * x.length := by have := x.two_le; rw [Nat.add_one_mul, Input.length]; omega
  refine ⟨(c * 7 + 1) * (K + 1), fun x y => AcceptingAt sim x (K * x.length) (column x.length c y), fun hx hy hi => ?_, fun x mem => ?_,
    fun x y pass => (accepts x).2.2 (accepts_of_acceptingAt sim fun i le => pass i ?_)⟩
  · unfold AcceptingAt Audit SortedAt Before column
    const_time
  · obtain ⟨r, run⟩ := (accepts x).2.1 mem
    exact exists_acceptingAt sim run (fits x) (by rw [← Nat.mul_assoc, Nat.mul_assoc (c * 7 + 1)]; exact Nat.mul_le_mul (by omega) (rows x))
  · rw [Nat.mul_assoc]
    exact ((Nat.succ_le_succ le).trans (rows x)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end RamLinearTime.OnAdditionRAM
