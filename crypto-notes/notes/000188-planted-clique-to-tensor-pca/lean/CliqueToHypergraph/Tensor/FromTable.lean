import CliqueToHypergraph.Tensor.CentralLimit
import CliqueToHypergraph.Tensor.Overlap
import CliqueToHypergraph.Table.Problem

/-!
# From a table of signs to a spiked Gaussian tensor

We sum the table over its last `2 (P + 1)` indices. Each sum has so many terms that, after some noise is added, all
`n ^ P` of them are Gaussian at once. The biased terms add up to a spike on the hidden set. Since that set has about
`√n` vertices, the extra indices cost only a constant factor of the signal.
-/

noncomputable section

namespace CliqueToHypergraph.Pca

open Finset MeasureTheory

variable {P n : ℕ}

/-- The tensor that the solver is given, before it is rotated. -/
def tensorOfTable (x : Tensor (P + 2 * (P + 1)) n Bool) (noise : Tensor P n ℝ) : Tensor P n ℝ :=
  fun I => 3 / 5 / n ^ (P + 1) * ∑ J, sgn (x (Fin.append I J)) + 4 / 5 * noise I

/-- The strength of that tensor for each unit of bias, if the hidden set has `s` vertices. -/
def gain (P n s : ℕ) : ℝ := 3 / 5 / n ^ (P + 1) * s ^ (2 * (P + 1)) * √s ^ P

theorem measurable_tensorOfTable (x : Tensor (P + 2 * (P + 1)) n Bool) : Measurable (tensorOfTable x) := by
  unfold tensorOfTable; fun_prop

/-- The array that is `c` on the tuples inside `S` and 0 elsewhere. -/
def block (S : Finset (Fin n)) (c : ℝ) : Tensor P n ℝ := fun I => if ∀ l, I l ∈ S then c else 0

theorem prod_signal (S : Finset (Fin n)) (I : Fin P → Fin n) : ∏ l, signal S (I l) = block S (√S.card ^ P)⁻¹ I := by
  simp [block, signal, Fintype.prod_ite_zero]

theorem block_sq (S : Finset (Fin n)) (c : ℝ) (I : Fin P → Fin n) : block S c I ^ 2 = block S (c ^ 2) I := by
  simp [block]

theorem sum_block (S : Finset (Fin n)) (c : ℝ) : ∑ I : Fin P → Fin n, block S c I = S.card ^ P * c := by
  have inside : (univ.filter fun I : Fin P → Fin n => ∀ l, I l ∈ S) = Fintype.piFinset fun _ => S := by ext; simp
  simp only [block, ← sum_filter, inside]
  simp

/-- A planted table, with its indices split in two groups. -/
theorem plantedTable_map_append (m : ℕ) (θ : ℝ) (S : Finset (Fin n)) :
    ((plantedTable (P + m) θ S).map fun x (k : (Fin P → Fin n) × (Fin m → Fin n)) => x (Fin.append k.1 k.2))
      = signs fun k => block S (block S θ k.1) k.2 := by
  have injective : Function.Injective fun k : (Fin P → Fin n) × (Fin m → Fin n) => Fin.append k.1 k.2 :=
    (Fin.appendEquiv P m).injective
  rw [plantedTable, planted_map_comp _ _ injective, planted_eq]
  simp only [block, Fin.forall_fin_add, Fin.append_left, Fin.append_right, ← ite_and, and_comm]

/-- For large `n`, no test can tell the tensor of a planted table from an instance of tensor PCA. -/
theorem tensorOfTable_close : ∃ K : ℕ, ∀ (P n : ℕ) (S : Finset (Fin n)) (θ : ℝ), K ≤ n → 0 < S.card → S.card ≤ √n →
    |θ| ≤ 1 → ∀ f : Tensor P n ℝ → ℝ, IsTest f →
      |((plantedTable _ θ S).ex fun x => ∫ noise, f (tensorOfTable x noise) ∂stdGaussian (Fin P → Fin n))
        - ∫ noise, f (spiked (θ * gain P n S.card) (signal S) noise) ∂stdGaussian (Fin P → Fin n)| ≤ 0.01 := by
  obtain ⟨C, limit⟩ := central_limit
  refine ⟨100 * (C + 2), fun P n S θ large pos sparse hθ f hf => ?_⟩
  have large : (100 * (C + 2) : ℝ) ≤ n := by exact_mod_cast large
  have hC : (0 : ℝ) ≤ C := C.cast_nonneg
  have hn : (0 : ℝ) < n := by linarith
  have close := limit (Fin P → Fin n) (Fin (2 * (P + 1)) → Fin n) f hf (fun k => block S (block S θ k.1) k.2)
    (fun k => by unfold block; split_ifs <;> simp [hθ]) (3 / 5 / n ^ (P + 1)) (by positivity)
    (by simp only [Fintype.card_fun, Fintype.card_fin]; push_cast; field_simp; ring)
  have spike (noise : Tensor P n ℝ) : spiked (θ * gain P n S.card) (signal S) noise
      = fun I => 3 / 5 / n ^ (P + 1) * (S.card ^ (2 * (P + 1)) * block S θ I) + noise I := by
    have root := Real.sqrt_pos.2 (Nat.cast_pos.2 pos)
    funext I
    simp only [spiked, prod_signal, gain, block]
    generalize √S.card = r at root
    split_ifs
    · field_simp
    · simp
  rw [← plantedTable_map_append, Law.ex_map] at close
  simp only [Fintype.sum_prod_type, sum_add_distrib, ← mul_sum, block_sq, sum_block] at close
  simp only [spike]
  refine close.trans ?_
  have biased : ((S.card : ℝ) ^ (2 * (P + 1))) ≤ n ^ (P + 1) := by
    simpa only [pow_mul, Real.sq_sqrt hn.le] using pow_le_pow_left₀ (Nat.cast_nonneg _) sparse (2 * (P + 1))
  have rows : (S.card : ℝ) ^ P * θ ^ 2 ≤ n ^ P :=
    (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _) ((sq_le_one_iff_abs_le_one θ).2 hθ)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (by simpa using card_le_univ S)) P)
  have both := mul_le_mul biased rows (by positivity) (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left both (by positivity)) le_rfl).trans ?_
  calc _ = (4 * (3 / 5) ^ 2 + C * (3 / 5) ^ 3 : ℝ) / n := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
    _ ≤ _ := (div_le_iff₀ hn).2 (by linarith)

end CliqueToHypergraph.Pca
