import Mathlib

/-!
# Tables for arithmetic on digits

The paper has the addition RAM compute its tables. Here it guesses them, and checks recurrences that use only addition and equality.
The tables have `N = O(n)` entries. The base of the digits is a power of two between `N^(1/3)` and `N^(1/2)`, so there is an entry for
every pair of digits, and every number up to `N` has three digits.
-/

namespace RamLinearTime.OnAdditionRAM

inductive Table
  /-- A few single numbers. -/
  | header
  /-- The powers of two up to the base. -/
  | power
  /-- The last digit of a number, the rest of it, and its product with the base. -/
  | low | high | row
  /-- Operations on a pair of digits. -/
  | sub | mul | div | and
  /-- The witness for the input, and what each entry of it lacks to reach `N`. -/
  | witness | slack

abbrev Tables := Table → ℕ → ℕ

namespace Tables

variable (T : Tables)

/-- The number of bits of a digit. Division needs a fourth root of the base. -/
def bits : ℕ := 4 * T .header 0
def base : ℕ := T .power T.bits

/-- The entry of a table for the digits `u` and `v`. -/
def pair (r : Table) (u v : ℕ) : ℕ := T r (T .row u + v)

/-- The entries for the digits `u` and `v` are right. -/
structure Arithmetic (u v : ℕ) : Prop where
  sub : T.pair .sub u v = u - v
  mul : T.pair .mul u v = u * v
  div : T.pair .div u v = u / v
  and : T.pair .and u v = u &&& v

/-- The tables are what they should be. -/
structure Correct (N : ℕ) : Prop where
  bits_pos : 0 < T.bits
  power : ∀ s ≤ T.bits, T .power s = 2 ^ s
  largest : T .header 1 + 1 = T.base
  square_le : T.base * T.base ≤ N
  lt_cube : N < T.base ^ 3
  split : ∀ i ≤ N, T .low i = i % T.base ∧ T .high i = i / T.base
  row : ∀ u, T.base * u < N → T .row u = T.base * u
  arithmetic : ∀ u < T.base, ∀ v < T.base, T.Arithmetic u v
  witness : ∀ i < N, T .witness i ≤ N

/-- The recurrences for the entries of the digits `u` and `v`. -/
def Recurrences (u v : ℕ) : Prop :=
  ((T.pair .sub u v = 0 ∨ T.pair .sub v u = 0) ∧ v + T.pair .sub u v = u + T.pair .sub v u) ∧
  T.pair .mul u v = (if u = 0 then 0 else T.pair .mul (T.pair .sub u 1) v + v) ∧
  T.pair .div u v = (if ¬ v = 0 ∧ T.pair .sub v u = 0 then T.pair .div (T.pair .sub u v) v + 1 else 0) ∧
  T.pair .and u v = 2 * T.pair .and (T.pair .div u 2) (T.pair .div v 2) +
    if u = 2 * T.pair .div u 2 ∨ v = 2 * T.pair .div v 2 then 0 else 1

/-- What the machine checks at the index `i`. It cannot compare, so it checks an inequality with a guess of the difference. -/
def Laws (N i : ℕ) : Prop :=
  (¬ T.bits = 0 ∧ T .header 1 + 1 = T.base ∧ T.bits + T .header 2 = N ∧ T.base + T .header 3 = T .high N ∧
    T .high (T .high (T .high N)) = 0) ∧
  (T .power 0 = 1 ∧ T .power (i + 1) = if i = T.bits then 0 else 2 * T .power i) ∧
  (T .low 0 = 0 ∧ T .high 0 = 0 ∧ T .low (i + 1) = (if T .low i + 1 = T.base then 0 else T .low i + 1) ∧
    T .high (i + 1) = if T .low i + 1 = T.base then T .high i + 1 else T .high i) ∧
  T .row (T .high i) + T .low i = i ∧
  (T .high (T .high i) = 0 → T.Recurrences (T .high i) (T .low i)) ∧
  T .witness i + T .slack i = N

end Tables

variable {T : Tables} {N P u v : ℕ}

/-- How the digits change when we count. -/
theorem succ_mod_div (pos : 0 < P) (i : ℕ) :
    (i + 1) % P = (if i % P + 1 = P then 0 else i % P + 1) ∧ (i + 1) / P = if i % P + 1 = P then i / P + 1 else i / P := by
  have := Nat.mod_add_div i P
  have := Nat.mod_lt i pos
  rw [and_comm, Nat.div_mod_unique pos]
  have := Nat.mul_add_one P (i / P)
  split_ifs <;> omega

theorem and_eq_halves (u v : ℕ) : u &&& v = 2 * (u / 2 &&& v / 2) + if u = 2 * (u / 2) ∨ v = 2 * (v / 2) then 0 else 1 := by
  have := @Nat.and_div_two u v
  have := @Nat.and_mod_two_eq_one u v
  split_ifs <;> omega

/-- The position of a pair of digits. -/
theorem pair_position (hu : u < P) (hv : v < P) : P * u + v < P * P ∧ (P * u + v) % P = v ∧ (P * u + v) / P = u :=
  ⟨Nat.mul_add_lt_mul_of_lt_of_lt hu hv, ((Nat.div_mod_unique (by omega)).2 ⟨Nat.add_comm .., hv⟩).symm⟩

/-- The recurrences have one solution, the true one. -/
theorem Tables.recurrences_iff (large : 2 < P) : (∀ u < P, ∀ v < P, T.Recurrences u v) ↔ ∀ u < P, ∀ v < P, T.Arithmetic u v := by
  have mul_eq (u v : ℕ) : u * v = if u = 0 then 0 else (u - 1) * v + v := by cases u <;> simp [Nat.add_one_mul]
  have div_eq (u v : ℕ) : u / v = if ¬ v = 0 ∧ v - u = 0 then (u - v) / v + 1 else 0 := (Nat.div_eq_ite u v).trans (if_congr (by omega) rfl rfl)
  constructor
  · intro h
    have sub (u) (hu : u < P) (v) (hv : v < P) : T.pair .sub u v = u - v := by have := (h u hu v hv).1; omega
    have mul (u) (hu : u < P) (v) (hv : v < P) : T.pair .mul u v = u * v := by
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        rw [(h u hu v hv).2.1, sub u hu 1 (by omega), mul_eq]
        exact ite_congr rfl (fun _ => rfl) fun _ => by rw [ih _ (by omega) (by omega)]
    have div (u) (hu : u < P) (v) (hv : v < P) : T.pair .div u v = u / v := by
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        rw [(h u hu v hv).2.2.1, sub u hu v hv, sub v hv u hu, div_eq]
        exact ite_congr rfl (fun _ => by rw [ih _ (by omega) (by omega)]) fun _ => rfl
    refine fun u hu v hv => ⟨sub u hu v hv, mul u hu v hv, div u hu v hv, ?_⟩
    induction sum : u + v using Nat.strong_induction_on generalizing u v with
    | _ _ ih =>
      have law := (h u hu v hv).2.2.2
      rw [div u hu 2 large, div v hv 2 large] at law
      by_cases zero : u = 0 ∧ v = 0
      · simp only [zero, Nat.zero_div, Nat.zero_and] at law ⊢
        omega
      · rw [law, ih (u / 2 + v / 2) (by omega) _ (by omega) _ (by omega) rfl, ← and_eq_halves]
  · intro h u hu v hv
    obtain ⟨sub, mul, div, and⟩ := h u hu v hv
    rw [Recurrences, sub, mul, div, and, (h v hv u hu).sub, (h u hu 1 (by omega)).sub, (h (u - 1) (by omega) v hv).mul,
      (h (u - v) (by omega) v hv).div, (h u hu 2 large).div, (h v hv 2 large).div, (h (u / 2) (by omega) (v / 2) (by omega)).and]
    exact ⟨by omega, mul_eq u v, div_eq u v, and_eq_halves u v⟩

/-- **Tables that pass the checks are correct.** -/
theorem Tables.correct_of_laws (pos : 0 < N) (laws : ∀ i < N, T.Laws N i) : T.Correct N := by
  obtain ⟨⟨bits_pos, largest, bits_le, square, cube⟩, ⟨power_zero, -⟩, ⟨low_zero, high_zero, -⟩, -⟩ := laws 0 pos
  have power (s) (le : s ≤ T.bits) : T .power s = 2 ^ s := by
    induction s with
    | zero => exact power_zero
    | succ s ih => rw [(laws s (by omega)).2.1.2, ite_eq_right (by omega), ih (by omega), pow_succ']
  have large : 2 < T.base := by
    rw [base, power _ le_rfl]
    exact lt_trans (by unfold bits at *; omega) Nat.lt_two_pow_self
  have base_pos : 0 < T.base := by omega
  have split (i) (le : i ≤ N) : T .low i = i % T.base ∧ T .high i = i / T.base := by
    induction i with
    | zero => simp [low_zero, high_zero]
    | succ i ih => simp only [(laws i le).2.2.1.2.2, ih (by omega), succ_mod_div base_pos, and_self]
  have high (i) (le : i ≤ N) : T .high i = i / T.base ∧ i / T.base ≤ N := ⟨(split i le).2, (Nat.div_le_self ..).trans le⟩
  have row (u) (lt : T.base * u < N) : T .row u = T.base * u := by
    simpa [split _ lt.le, base_pos] using (laws _ lt).2.2.2.1
  have square_le : T.base * T.base ≤ N := (Nat.le_div_iff_mul_le base_pos).1 (by rw [← (high N le_rfl).1]; omega)
  refine ⟨by omega, power, largest, square_le, ?_, split, row, (recurrences_iff large).1 fun u hu v hv => ?_,
    fun i lt => Nat.le.intro (laws i lt).2.2.2.2.2⟩
  · obtain ⟨first, le⟩ := high N le_rfl
    obtain ⟨second, le⟩ := high _ le
    rwa [first, second, (high _ le).1, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_three,
      Nat.div_eq_zero_iff_lt (Nat.pow_pos base_pos)] at cube
  · obtain ⟨lt, last, first⟩ := pair_position hu hv
    have law := (laws _ (lt.trans_le square_le)).2.2.2.2.1
    simp only [split _ (lt.le.trans square_le), last, first] at law
    exact law ((split u (hu.le.trans ((Nat.le_mul_self _).trans square_le))).2.trans (Nat.div_eq_of_lt hu))

/-- The true tables for digits of `4 q` bits and the witness `y`, continued beyond their end. -/
def trueTables (N q : ℕ) (y : ℕ → ℕ) : Tables :=
  let P := 2 ^ (4 * q)
  fun
  | .header, j => [q, P - 1, N - 4 * q, N / P - P].getD j 0
  | .power, j => if j ≤ 4 * q then 2 ^ j else 0
  | .low, j => j % P
  | .high, j => j / P
  | .row, j => min (P * j) N
  | .sub, j => j / P - j % P
  | .mul, j => j / P * (j % P)
  | .div, j => j / P / (j % P)
  | .and, j => j / P &&& j % P
  | .witness, j => y j
  | .slack, j => N - y j

theorem trueTables_le {q j : ℕ} {y : ℕ → ℕ} (base : 2 ^ (4 * q) ≤ N) (small : ∀ j, y j ≤ N) (le : j ≤ N) (r : Table) :
    trueTables N q y r j ≤ N := by
  have high := (Nat.div_le_self j (2 ^ (4 * q))).trans le
  cases r <;> dsimp only [trueTables]
  case header =>
    have := Nat.div_le_self N (2 ^ (4 * q))
    have := @Nat.lt_two_pow_self (4 * q)
    rcases j with _ | _ | _ | _ | _ <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;> omega
  case power => split_ifs with short; exacts [(Nat.pow_le_pow_right Nat.two_pos short).trans base, Nat.zero_le _]
  case mul => exact (Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.two_pow_pos _)).le).trans ((Nat.div_mul_le_self ..).trans le)
  exacts [(Nat.mod_le ..).trans le, high, min_le_right .., (Nat.sub_le ..).trans high, (Nat.div_le_self ..).trans high,
    Nat.and_le_left.trans high, small j, Nat.sub_le ..]

/-- Tables that agree with the true ones up to `N` pass the checks. -/
theorem Tables.laws_of_true {q : ℕ} {y : ℕ → ℕ} (pos : 0 < q) (square_le : 2 ^ (4 * q) * 2 ^ (4 * q) ≤ N) (lt_cube : N < (2 ^ (4 * q)) ^ 3)
    (small : ∀ j, y j ≤ N) (agree : ∀ r, ∀ j ≤ N, T r j = trueTables N q y r j) (i : ℕ) (lt : i < N) : T.Laws N i := by
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ (4 * q) = P := ⟨_, rfl⟩
  have bits_lt : 4 * q < P := hP ▸ Nat.lt_two_pow_self
  rw [hP] at square_le lt_cube
  have base_le : P ≤ N := (Nat.le_mul_self P).trans square_le
  have base_pos : 0 < P := by omega
  simp only [trueTables, hP] at agree
  have bits : T.bits = 4 * q := congrArg _ (agree .header 0 (by omega))
  have power (j) (le : j ≤ N) : T .power j = if j ≤ 4 * q then 2 ^ j else 0 := agree _ j le
  have base : T.base = P := by rw [base, bits, power _ (by omega), ite_eq_left le_rfl, hP]
  have low (j) (le : j ≤ N) : T .low j = j % P := agree _ j le
  have high (j) (le : j ≤ N) : T .high j = j / P := agree _ j le
  have high_le {j} (le : j ≤ N) : j / P ≤ N := (Nat.div_le_self ..).trans le
  have row (u) (le : P * u ≤ N) : T .row u = P * u :=
    (agree _ u ((Nat.le_mul_of_pos_left _ base_pos).trans le)).trans (min_eq_left le)
  have arithmetic (u) (hu : u < P) (v) (hv : v < P) : T.Arithmetic u v := by
    obtain ⟨lt, last, first⟩ := pair_position hu hv
    constructor <;> simp only [pair, row u (by omega), agree _ _ (lt.le.trans square_le), last, first]
  simp only [Laws, bits, base, low _ lt.le, low _ lt, high _ lt.le, high _ lt, high _ (high_le lt.le), high N le_rfl,
    high _ (high_le le_rfl), high _ (high_le (high_le le_rfl)), low 0 N.zero_le, high 0 N.zero_le, power 0 N.zero_le,
    power _ lt, power _ lt.le]
  refine ⟨?_, ⟨by simp, by split_ifs <;> omega⟩, ⟨Nat.zero_mod _, Nat.zero_div _, succ_mod_div base_pos i⟩, ?_, fun digit => ?_, ?_⟩
  · have one : T .header 1 = P - 1 := agree _ _ (by omega)
    have two : T .header 2 = N - 4 * q := agree _ _ (by omega)
    have three : T .header 3 = N / P - P := agree _ _ (by omega)
    have := (Nat.le_div_iff_mul_le base_pos).2 square_le
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_three, Nat.div_eq_of_lt lt_cube]
  · rw [row _ ((Nat.mul_div_le ..).trans lt.le), Nat.div_add_mod]
  · exact (recurrences_iff (by omega)).2 arithmetic _ ((Nat.div_eq_zero_iff_lt base_pos).1 digit) _ (Nat.mod_lt _ base_pos)
  · rw [agree _ i lt.le, agree _ i lt.le]
    exact Nat.add_sub_of_le (small i)

/-- **There are tables that pass the checks**, with any given witness, and with indices and entries up to `N`. -/
theorem exists_tables (large : 2 ^ 16 ≤ N) {y : ℕ → ℕ} (small : ∀ j, y j ≤ N) :
    ∃ T : Tables, (∀ r j, T r j ≤ N) ∧ (∀ r j, N < j → T r j = 0) ∧ (∀ j ≤ N, T .witness j = y j) ∧ ∀ i < N, T.Laws N i := by
  have long : 16 ≤ N.log2 := (Nat.le_log2 (by omega)).2 large
  have square_le : 2 ^ (4 * (N.log2 / 8)) * 2 ^ (4 * (N.log2 / 8)) ≤ N := by
    rw [← pow_add, ← Nat.le_log2 (by omega)]
    omega
  have lt_cube : N < (2 ^ (4 * (N.log2 / 8))) ^ 3 := by
    rw [← pow_mul, ← Nat.log2_lt (by omega)]
    omega
  refine ⟨fun r j => if j ≤ N then trueTables N (N.log2 / 8) y r j else 0, fun r j => ?_, fun r j lt => ite_eq_right (by omega),
    fun j le => ite_eq_left le, Tables.laws_of_true (by omega) square_le lt_cube small fun r j le => ite_eq_left le⟩
  dsimp only
  split_ifs with le
  exacts [trueTables_le ((Nat.le_mul_self _).trans square_le) small le r, N.zero_le]

end RamLinearTime.OnAdditionRAM
