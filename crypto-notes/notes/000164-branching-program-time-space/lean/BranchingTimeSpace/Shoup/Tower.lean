import BranchingTimeSpace.Shoup.Factoring
import BranchingTimeSpace.Shoup.Roots
import Shared.Algebra.Fields.Cyclotomic

/-!
# A field whose degree is a multiple of a given prime power

For an odd prime `q`, start from a primitive `q`-th root of unity and take `q`-th roots again and again. For `q = 2`, start
from 1 and solve `y² + y = x` again and again. Either way the degrees grow without bound, and apart from a divisor of
`q - 1` they are powers of `q`. So once the degree is large, it is divisible by a large power of `q`. Each step is one call
of the factoring algorithm, and multiplies the degree by at most `q`.
-/

noncomputable section

namespace BranchingTimeSpace.Shoup

open Complexity Polynomial Finset

variable {q j : ℕ} {f : Poly}

/-- The map from each level of the tower to the one below. -/
def down (q : ℕ) : Poly := if q = 2 then X ^ 2 + X else X ^ q

theorem natDegree_down (q : ℕ) : (down q).natDegree = q := by
  unfold down
  split_ifs with two
  · rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow, two]
  · exact natDegree_X_pow q

/-- The bottom of the tower, `1 + X + ⋯ + X ^ (q - 1)`. -/
def base (q : ℕ) : Poly := ∑ i ∈ range q, X ^ i

theorem natDegree_base (q : ℕ) : (base q).natDegree = q - 1 := by
  obtain rfl | pos := q.eq_zero_or_pos
  · simp [base]
  · simpa [base] using FiniteField.natDegree_sum_X_pow_pow (K := Bit) pos 0

/-- The polynomial whose roots are level `j` of the tower. It is far too long to write down, and the algorithm holds only
one of its irreducible factors. -/
def level (q : ℕ) : ℕ → Poly
  | 0 => base q
  | j + 1 => (level q j).comp (down q)

/-! ## The degrees in the tower -/

/-- For odd `q`, a root has order `q ^ (j + 1)`, and its degree is the order of 2 modulo that number. -/
theorem degree_of_dvd_level_odd (hq : q.Prime) (odd : q ≠ 2) (hf : Irreducible f) (dvd : f ∣ level q j) :
    f.natDegree ∣ q ^ j * (q - 1) ∧ j < f.natDegree := by
  have value (j : ℕ) (y : AlgebraicClosure Bit) : aeval y (level q j) = ∑ i ∈ range q, (y ^ q ^ j) ^ i := by
    induction j generalizing y with
    | zero => simp [level, base]
    | succ j ih => rw [level, aeval_comp, ih, down, ite_eq_right odd, aeval_X_pow, pow_succ', pow_mul]
  have coprime : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 odd.symm
  obtain ⟨y, root⟩ := exists_root hf
  have primitive : IsPrimitiveRoot y (q ^ (j + 1)) := FiniteField.isPrimitiveRoot_of_sum_pow_eq_zero hq
    (by rw [Ne, CharP.cast_eq_zero_iff _ 2]; exact Nat.prime_two.coprime_iff_not_dvd.1 coprime)
    (by rw [← value]; exact aeval_eq_zero_of_dvd_aeval_eq_zero dvd root)
  have period (n : ℕ) : f.natDegree ∣ n ↔ q ^ (j + 1) ∣ 2 ^ n - 1 := by
    rw [← pow_two_pow_eq_self_iff hf root, ← primitive.pow_eq_one_iff_dvd,
      ← mul_eq_right₀ (primitive.ne_zero (pow_ne_zero _ hq.ne_zero)), ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
  constructor
  · have euler := Nat.ModEq.pow_totient (coprime.pow_right (j + 1))
    rw [Nat.totient_prime_pow hq j.succ_pos] at euler
    exact (period _).2 ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 euler.symm)
  · have big : 1 < 2 ^ f.natDegree := Nat.one_lt_two_pow hf.natDegree_pos.ne'
    have : 2 ^ (j + 1) < 2 ^ f.natDegree := calc
      _ ≤ q ^ (j + 1) := Nat.pow_le_pow_left hq.two_le _
      _ ≤ 2 ^ f.natDegree - 1 := Nat.le_of_dvd (by omega) ((period _).1 dvd_rfl)
      _ < _ := by omega
    exact Nat.lt_of_succ_lt ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 this)

/-- If `σ` is squaring in characteristic two, then `(σ + 1) ^ 2 ^ k = σ ^ 2 ^ k + 1`. -/
theorem iterate_sq_add_self (k : ℕ) (y : AlgebraicClosure Bit) : (fun y => y ^ 2 + y)^[2 ^ k] y = y ^ 2 ^ 2 ^ k + y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Nat.two_pow_succ, Function.iterate_add_apply, ih, ih, add_pow_char_pow, ← pow_mul, ← pow_add]
    linear_combination CharTwo.add_self_eq_zero (y ^ 2 ^ 2 ^ k)

/-- For `q = 2`, it takes exactly `j + 1` applications of `σ + 1` to bring a root to zero, so its degree is the first power of
two above `j`. -/
theorem degree_of_dvd_level_two (hf : Irreducible f) (dvd : f ∣ level 2 j) : f.natDegree ∣ 2 ^ j ∧ j < f.natDegree := by
  let ψ (y : AlgebraicClosure Bit) := y ^ 2 + y
  have value (j : ℕ) (y : AlgebraicClosure Bit) : aeval y (level 2 j) = ψ^[j] y - 1 := by
    induction j generalizing y with
    | zero => simp [level, base, sum_range_succ, CharTwo.sub_eq_add, add_comm]
    | succ j ih => rw [level, aeval_comp, ih, Function.iterate_succ_apply]; simp [down, ψ]
  obtain ⟨y, root⟩ := exists_root hf
  have one : ψ^[j] y = 1 := sub_eq_zero.1 (value j y ▸ aeval_eq_zero_of_dvd_aeval_eq_zero dvd root)
  have stays {m n : ℕ} (le : m ≤ n) (zero : ψ^[m] y = 0) : ψ^[n] y = 0 := by
    rw [← Nat.sub_add_cancel le, Function.iterate_add_apply, zero]
    exact Function.iterate_fixed (by simp [ψ]) _
  have period (k : ℕ) : f.natDegree ∣ 2 ^ k ↔ j < 2 ^ k := by
    rw [← pow_two_pow_eq_self_iff hf root, ← sub_eq_zero, CharTwo.sub_eq_add, ← iterate_sq_add_self]
    exact ⟨fun zero => not_le.1 fun le => one_ne_zero (one.symm.trans (stays le zero)), fun lt => stays lt (by
      rw [Function.iterate_succ_apply', one]; simp only [ψ, one_pow, CharTwo.add_self_eq_zero])⟩
  have dvd := (period j).2 Nat.lt_two_pow_self
  obtain ⟨k, -, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 dvd
  exact ⟨dvd, eq ▸ (period k).1 eq.dvd⟩

theorem degree_of_dvd_level (hq : q.Prime) (hf : Irreducible f) (dvd : f ∣ level q j) :
    f.natDegree ∣ q ^ j * (q - 1) ∧ j < f.natDegree := by
  obtain rfl | odd := eq_or_ne q 2
  · simpa using degree_of_dvd_level_two hf dvd
  · exact degree_of_dvd_level_odd hq odd hf dvd

/-! ## Climbing the tower -/

/-- From an irreducible factor of one level to an irreducible factor of the next. -/
def up (q : ℕ) (f : Poly) : Poly := irreducibleFactor (f.comp (down q))

theorem up_spec (hq : q.Prime) (hf : Irreducible f) (dvd : f ∣ level q j) :
    Irreducible (up q f) ∧ up q f ∣ level q (j + 1) ∧ (up q f).natDegree ≤ f.natDegree * q := by
  have degree : (f.comp (down q)).natDegree = f.natDegree * q := by rw [natDegree_comp, natDegree_down]
  have pos : 0 < (f.comp (down q)).natDegree := degree ▸ Nat.mul_pos hf.natDegree_pos hq.pos
  obtain ⟨irreducible, factor⟩ := irreducibleFactor_spec pos
  obtain ⟨g, eq⟩ := dvd
  exact ⟨irreducible, factor.trans ⟨g.comp (down q), by rw [level, eq, mul_comp]⟩,
    (natDegree_le_of_dvd factor (ne_zero_of_natDegree_gt pos)).trans_eq degree⟩

/-- Climbs until the degree is at least `B`, for at most `n` levels. -/
def climb (q B n : ℕ) : Poly :=
  repeatBelow (B * q) (fun _ f => if B ≤ f.natDegree then f else up q f) (irreducibleFactor (base q)) n

theorem climb_spec (hq : q.Prime) (B n : ℕ) :
    Irreducible (climb q B n) ∧ ∃ j, climb q B n ∣ level q j ∧ (j = n ∨ B ≤ (climb q B n).natDegree) := by
  unfold climb
  induction n with
  | zero =>
    have start := irreducibleFactor_spec (f := base q) (by rw [natDegree_base]; exact Nat.sub_pos_of_lt hq.one_lt)
    exact ⟨start.1, 0, start.2, .inl rfl⟩
  | succ n ih =>
    rw [repeatBelow]
    generalize repeatBelow _ _ _ n = f at ih ⊢
    obtain ⟨hf, j, dvd, progress⟩ := ih
    by_cases reached : B ≤ f.natDegree
    · simp only [ite_eq_left reached, ite_self]
      exact ⟨hf, j, dvd, .inr reached⟩
    · obtain ⟨irreducible, dvd', le⟩ := up_spec hq hf dvd
      rw [ite_eq_right reached, ite_eq_left (le.trans (Nat.mul_le_mul_right q (by omega)))]
      exact ⟨irreducible, j + 1, dvd', .inl (by omega)⟩

/-- For a power `d` of the prime `q`, an irreducible polynomial whose degree is a multiple of `d`. -/
def tower (q d : ℕ) : Poly := climb q (d * q) (d * q)

theorem tower_spec (hq : q.Prime) (k : ℕ) : Irreducible (tower q (q ^ k)) ∧ q ^ k ∣ (tower q (q ^ k)).natDegree := by
  obtain ⟨hf, j, dvd, progress⟩ := climb_spec hq (q ^ k * q) (q ^ k * q)
  unfold tower
  generalize climb _ _ _ = f at *
  obtain ⟨shape, lt⟩ := degree_of_dvd_level hq hf dvd
  obtain ⟨_, m, power, hm, eq⟩ := Nat.dvd_mul.1 shape
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hq).1 power
  have small : m ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hm
  have large : q ^ k * q ≤ q ^ i * q := calc
    _ ≤ q ^ i * m := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have le : k ≤ i := (Nat.pow_le_pow_iff_right hq.one_lt).1 (Nat.le_of_mul_le_mul_right large hq.pos)
  exact ⟨hf, eq ▸ (pow_dvd_pow q le).mul_right m⟩

variable {α : Type} {e : α → Complexity.Tree} {q d : α → ℕ}

@[ptime] theorem ptime_base (hq : PTime e q) : PTime e fun a => base (q a) :=
  ptime_of_coeff hq.pred (fun _ => (natDegree_base _).le) (fun a k => ∑ i ∈ range (q a), (X ^ i : Poly).coeff k) (by polytime)
    fun _ _ => finsetSum_coeff ..

@[ptime] theorem ptime_tower (hq : PTime e q) (hd : PTime e d) : PTime e fun a => tower (q a) (d a) := by polytime

end BranchingTimeSpace.Shoup
