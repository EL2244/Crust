import GraphIsomorphism.Strings.Basic

/-!
# The arithmetic of Section 12

Every price in that section has the form `m ^ O(log m) · small + m ^ O(1) · big`, where `big` is the price of a query on
`m / 2` points and `small` that of a query on `m ^ (3 / 4)` points. The form survives polynomially many repetitions
(`mul_allowance_le`), and it solves the recurrence (`allowance_lt`).
-/

noncomputable section

namespace GraphIsomorphism

/-- The price of `m ^ O(log m)` small queries and `m ^ k` big ones. -/
def allowance (C k m big small : ℕ) : ℕ := (m ^ lg m) ^ C * (small + 1) + m ^ k * big

variable {C k m big small : ℕ}

theorem le_self_pow_lg (m : ℕ) : m ≤ m ^ lg m := Nat.le_self_pow (lg_pos m).ne' m

theorem pow_pow_lg_le (pos : 0 < m) (j : ℕ) : (m ^ 8) ^ (j * lg (m ^ 8)) ≤ (m ^ lg m) ^ (64 * j) := by
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right pos
    ((Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left j (lg_le_of_le_pow (by omega) le_rfl))).trans_eq (by ring))

/-- Repeating something `m ^ j` times. -/
theorem mul_allowance_le {r : ℕ} (j : ℕ) (le : r ≤ m ^ j) :
    r * allowance C k m big small ≤ allowance (C + j) (k + j) m big small := by
  rw [allowance, allowance, Nat.mul_add, pow_add, pow_add, ← mul_assoc, ← mul_assoc, mul_comm r, mul_comm r]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le.trans (Nat.pow_le_pow_left (le_self_pow_lg m) j))))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))

/-- The price of one deduction with `s` parts, on an instance of weight `w`. -/
theorem deduction_le_allowance {w s : ℕ} (two : 2 ≤ m) (hw : w ≤ m ^ 8 * (m ^ 8) ^ (3 * lg (m ^ 8))) (hs : s ≤ m) :
    (m ^ 8) ^ 4 * ((m ^ lg m) ^ C * (small + 1) * w) + s ^ 2 * big + (m ^ lg m) ^ C * (small + 1) ≤
      allowance (C + 233) 3 m big small := by
  have le := le_self_pow_lg m
  replace hw := hw.trans (Nat.mul_le_mul (Nat.pow_le_pow_left le 8) (pow_pow_lg_le (by omega) 3))
  rw [allowance, Nat.add_right_comm, pow_add _ C, Nat.mul_right_comm _ (_ ^ 233), Nat.mul_left_comm, ← Nat.mul_succ]
  generalize m ^ lg m = M at le hw
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hs 2).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left le 8) 4) hw) ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_lt_pow_right (two.trans le) (by omega)

/-- The price `m ^ O(log m)` of a query on at most `2 ^ l` points. -/
def queryPrice (C l : ℕ) : ℕ := 2 ^ (16 * (C + 1) * l ^ 2)

theorem queryPrice_mono {l l' : ℕ} (le : l ≤ l') : queryPrice C l ≤ queryPrice C l' :=
  Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))

theorem queryPrice_le (two : 2 ≤ m) : queryPrice C (Nat.clog 2 m) ≤ (m ^ lg m) ^ (32 * (C + 1)) := by
  have base : 2 ^ lg m ≤ m ^ 2 := (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) two).trans_eq (pow_two m).symm
  calc _ ≤ queryPrice C (lg m) := queryPrice_mono (Nat.clog_le_of_le_pow (lt_two_pow_lg m).le)
    _ = (2 ^ lg m) ^ (16 * (C + 1) * lg m) := by rw [queryPrice, ← pow_mul]; exact congrArg _ (by ring)
    _ ≤ (m ^ 2) ^ (16 * (C + 1) * lg m) := Nat.pow_le_pow_left base _
    _ = _ := by rw [← pow_mul m, ← pow_mul m]; exact congrArg _ (by ring)

/-- **The recurrence.** Polynomially many queries of half the size, and quasipolynomially many on `m ^ (3 / 4)` points,
cost less than the query on `m` points. Each kind costs at most a quarter. -/
theorem allowance_lt {l : ℕ} (le : m ≤ 2 ^ l) (four : 4 ≤ l) :
    allowance C 12 m (queryPrice C (l - 1)) (queryPrice C (l - l / 4)) < queryPrice C l := by
  have digits : lg m ≤ 2 * l := lg_le_of_lt (by omega) (le.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  have many : (m ^ lg m) ^ C * (queryPrice C (l - l / 4) + 1) * 2 ^ 2 ≤ queryPrice C l := by
    have base : m ^ lg m ≤ (2 ^ l) ^ (2 * l) :=
      (Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos l) digits)
    have double (x : ℕ) : 2 ^ x + 1 ≤ 2 ^ (x + 1) := Nat.pow_lt_pow_right Nat.one_lt_two x.lt_add_one
    unfold queryPrice
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left base C) (double _))).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right Nat.two_pos ?_
    have square := Nat.pow_le_pow_left (show 8 * (l - l / 4) ≤ 7 * l by omega) 2
    have large := Nat.pow_le_pow_left four 2
    generalize l - l / 4 = s at square
    rw [Nat.mul_pow, Nat.mul_pow] at square
    have gap : 16 * s ^ 2 + 2 * l ^ 2 + 3 ≤ 16 * l ^ 2 := by omega
    calc _ ≤ (C + 1) * (16 * s ^ 2 + 2 * l ^ 2 + 3) := Nat.le.intro (k := 3 * C + 2 * l ^ 2) (by ring)
      _ ≤ (C + 1) * (16 * l ^ 2) := Nat.mul_le_mul_left _ gap
      _ = _ := by ring
  have few : m ^ 12 * queryPrice C (l - 1) * 2 ^ 2 ≤ queryPrice C l := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 12))).trans ?_
    rw [queryPrice, queryPrice, ← pow_mul, ← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right Nat.two_pos ?_
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l by omega)
    rw [Nat.add_sub_cancel]
    exact Nat.le.intro (k := 16 * C * (2 * s + 1) + 20 * s + 2) (by ring)
  have add {a b c : ℕ} (_ : a * 2 ^ 2 ≤ c) (_ : b * 2 ^ 2 ≤ c) (_ : 0 < c) : a + b < c := by omega
  exact add many few (Nat.two_pow_pos _)

end GraphIsomorphism
