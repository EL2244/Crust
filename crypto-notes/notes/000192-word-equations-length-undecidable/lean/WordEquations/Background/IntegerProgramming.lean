import WordEquations.Background.AffineForms

/-!
# A solvable system of linear equations has a small solution in natural numbers

Write a solution in binary. The digits from place `k` upwards contribute a bounded carry to each equation. If there are
many places, then two of them have the same carries, and the digits between the two can be cut out.
-/

namespace WordEquations

namespace AffineForm

variable {ι : Type} (f : AffineForm ι)

/-- The sum of the absolute values of the coefficients. -/
def weight : ℕ := (f.terms.map fun t => t.1.natAbs).sum + f.const.natAbs

theorem abs_eval_le {x : ι → ℕ} {M : ℕ} (pos : 0 < M) (h : ∀ i, x i ≤ M) : |f.eval x| ≤ f.weight * M := by
  obtain ⟨terms, c⟩ := f
  induction terms with
  | nil => simpa [weight] using le_mul_of_one_le_right (abs_nonneg c) (show (1 : ℤ) ≤ M by omega)
  | cons t terms ih =>
    have : |t.1 * x t.2| ≤ |t.1| * M := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (Int.ofNat_le.2 (h _)) (abs_nonneg _)
    simp only [weight, eval_cons, List.map_cons, List.sum_cons, Nat.cast_add, Int.natCast_natAbs] at ih ⊢
    linarith [abs_add_le (t.1 * x t.2) (eval ⟨terms, c⟩ x)]

theorem eval_add_mul (x y : ι → ℕ) (M : ℕ) :
    f.eval (fun i => x i + M * y i) = f.eval x + M * (f.eval y - f.const) := by
  obtain ⟨terms, c⟩ := f
  induction terms with
  | nil => simp
  | cons t terms ih => simp only [eval_cons, ih]; push_cast; ring

/-- What the binary digits from place `k` upwards contribute to the form, in units of `2 ^ k`. -/
def carry (x : ι → ℕ) (k : ℕ) : ℤ := f.eval (fun i => x i / 2 ^ k) - f.const

theorem eval_eq_low_add_carry (x : ι → ℕ) (k : ℕ) :
    f.eval x = f.eval (fun i => x i % 2 ^ k) + (2 ^ k : ℕ) * f.carry x k := by
  simp only [carry, ← eval_add_mul, Nat.mod_add_div]

theorem abs_carry_le {x : ι → ℕ} (h : f.eval x = 0) (k : ℕ) : |f.carry x k| ≤ f.weight := by
  have pos := Nat.two_pow_pos k
  have low := f.abs_eval_le pos fun i => (Nat.mod_lt (x i) pos).le
  rw [f.eval_eq_low_add_carry x k] at h
  rw [eq_neg_of_add_eq_zero_left h, abs_neg, abs_mul, Nat.abs_cast, mul_comm] at low
  exact le_of_mul_le_mul_right low (by omega)

end AffineForm

variable {ι : Type} {L : List (AffineForm ι)}

/-- The number of possible lists of carries. -/
def carryCount (L : List (AffineForm ι)) : ℕ := (L.map fun f => 2 * f.weight + 1).prod

/-- Two of the first `carryCount L + 1` places have the same carries. -/
theorem exists_equal_carries {x : ι → ℕ} (h : ∀ f ∈ L, f.eval x = 0) :
    ∃ j k, j < k ∧ k ≤ carryCount L ∧ ∀ f ∈ L, f.carry x j = f.carry x k := by
  have bounded (i : Fin L.length) (k) := abs_le.1 (L[i.val].abs_carry_le (h _ (by simp)) k)
  let carries (k : Fin (carryCount L + 1)) (i : Fin L.length) : Fin (2 * L[i.val].weight + 1) :=
    ⟨(L[i.val].carry x k + L[i.val].weight).toNat, by have := bounded i k; omega⟩
  obtain ⟨j, k, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt carries <| by
    rw [Fintype.card_fin]
    simp [carryCount, ← List.prod_ofFn, List.ofFn_getElem_eq_map L fun f => 2 * f.weight + 1]
  have equal : ∀ f ∈ L, f.carry x j = f.carry x k := List.forall_mem_iff_forall_getElem.2 fun i hi => by
    have := congrArg Fin.val (congrFun same ⟨i, hi⟩)
    have := bounded ⟨i, hi⟩ j
    have := bounded ⟨i, hi⟩ k
    simp only [carries] at *
    omega
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ⟨j, k, lt, by omega, equal⟩
  · exact ⟨k, j, lt, by omega, fun f hf => (equal f hf).symm⟩

/-- A solution with `n` binary digits can be cut down to `carryCount L` digits. -/
theorem exists_small_solution {x : ι → ℕ} (n : ℕ) (digits : ∀ i, x i < 2 ^ n) (h : ∀ f ∈ L, f.eval x = 0) :
    ∃ y : ι → ℕ, (∀ i, y i < 2 ^ carryCount L) ∧ ∀ f ∈ L, f.eval y = 0 := by
  rcases le_or_gt n (carryCount L) with few | many
  · exact ⟨x, fun i => (digits i).trans_le (Nat.pow_le_pow_right (by omega) few), h⟩
  obtain ⟨j, k, lt, le, same⟩ := exists_equal_carries h
  refine exists_small_solution (x := fun i => x i % 2 ^ j + 2 ^ j * (x i / 2 ^ k)) (j + (n - k)) (fun i => ?_)
    fun f hf => ?_
  · have high : x i / 2 ^ k < 2 ^ (n - k) :=
      Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' (by omega)]; exact digits i)
    calc x i % 2 ^ j + 2 ^ j * (x i / 2 ^ k) < 2 ^ j * (x i / 2 ^ k + 1) := by
          linarith [Nat.mod_lt (x i) (Nat.two_pow_pos j)]
      _ ≤ 2 ^ (j + (n - k)) := pow_add 2 j _ ▸ Nat.mul_le_mul_left _ high
  · rw [f.eval_add_mul, ← h f hf, f.eval_eq_low_add_carry x j, same f hf, AffineForm.carry]
termination_by n

end WordEquations
