import Bisection.Certificate.Program
import Bisection.Certificate.Values

/-! # What the comparison of tables means

The test `exceeds` compares all the entries of a row at once, by one subtraction. -/

namespace Bisection.Certificate

/-- A saved state is zero outside the rows that are compared. -/
theorem State.digit_load_eq_zero {s : Stored} {n : ℕ} {A : Table} (h : A ∈ State.load s n) {i : ℕ}
    (outside : ¬(368 ≤ i ∧ i < 528)) (j : ℕ) : digit (A.rows.row i) j = 0 := by
  cases n with
  | zero => cases h
  | succ n =>
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
    exact Nat.le_zero.1 ((Table.digit_ofList_le ..).trans_eq (ite_eq_right outside))

/-- The two sides of the comparison do not overflow. -/
private theorem digit_blend {P Q : List Table} {t : ℕ} (hP : P.length ≤ 11) (hQ : Q.length ≤ 11) (ht : t ≤ 2000000)
    (i j : ℕ) :
    let d := digit (1000000 * (P.map (·.rows.row i)).sum + t * (Q.map (·.rows.row i)).sum) j
    d < 2 ^ 83 ∧
      d = 1000000 * (P.map fun A => digit (A.rows.row i) j).sum + t * (Q.map fun A => digit (A.rows.row i) j).sum := by
  have spells := Spells.list_sum fun A : Table => spells_digit (A.rows.row i)
  have fits (j : ℕ) : 1000000 * (P.map fun A => digit (A.rows.row i) j).sum +
      t * (Q.map fun A => digit (A.rows.row i) j).sum < 2 ^ 83 := by
    have := Table.sum_digit_le P i j
    have := Nat.mul_le_mul ht (Table.sum_digit_le Q i j)
    omega
  rw [((spells P).const_mul 1000000).add ((spells Q).const_mul t) fun j => (fits j).trans (by decide)]
  exact ⟨fits j, rfl⟩

/-- If the test passes, then at every point the tails `T` are at least those of `(1 - t) P + t Q`. -/
theorem tail_le_of_exceeds {T : List Table} {s s' : Stored} {i j t : ℕ}
    (h : exceeds T (.load s i) (.load s' j) t = true) (ht : t ≤ 2000000) {n : ℕ} (hn : n < 11) (x z : ℤ) :
    (1 - t / 1000000 : ℝ) * (((State.load s i).take (n + 1)).map (·.value x z)).sum +
      t / 1000000 * (((State.load s' j).take (n + 1)).map (·.value x z)).sum ≤ (nth T n .zero).value x z := by
  obtain value | ⟨r, c, hc, value⟩ := Table.place x z
  · simp [value]
  simp only [value, Table.sum_entry]
  by_cases inside : 368 ≤ r ∧ r < 528
  case neg =>
    have zero (s : Stored) (i : ℕ) : (((State.load s i).take (n + 1)).map fun A => digit (A.rows.row r) c).sum = 0 :=
      List.sum_eq_zero <| List.forall_mem_map.2 fun A hA => State.digit_load_eq_zero (List.mem_of_mem_take hA) inside c
    simpa only [zero, Nat.cast_zero, zero_div, mul_zero, add_zero] using entry_nonneg ..
  simp only [exceeds, List.all_eq_true, List.mem_range, force_eq, sumOver_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq,
    Nat.mul_comm _ 1000000, Nat.mul_comm _ t] at h
  have test := congrArg (digit · c) (h n hn (r - 368) (by omega))
  have few (P : State) : (P.take (n + 1)).length ≤ 11 := (List.length_take_le _ _).trans hn
  have left := digit_blend (few (.load s i)) (few (.load s' j)) ht r
  have right := digit_blend (P := [nth T n .zero]) (by simp) (few (.load s i)) ht r
  simp only [List.map_singleton, List.sum_singleton] at left right
  simp only [Nat.add_sub_cancel' inside.1, zero_digit] at test
  rw [Table.guards, digit_monus (fun c => (left c).1) (fun c => (right c).1)
    (fun c hc => (right c).2.trans (by simp [fun A : Table => A.short r c hc])) hc, (left c).2, (right c).2] at test
  have le := Nat.cast_le (α := ℝ).2 (Nat.le_of_sub_eq_zero test)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at le
  rw [entry]
  linarith

end Bisection.Certificate
