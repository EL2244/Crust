import GroupDiameter.Regular
import GroupDiameter.Third
import Shared.Algebra.Representations.Young.LeastDimension

/-! # The whole group (Section 7)

By Fourier inversion, `n! μ(g)` is a sum with one term for each irreducible representation. The trivial representation
gives 1, the sign gives `z sgn g`, and Hölder's inequality bounds the others by Lemma 7.4.

We apply Hölder's inequality in each irreducible representation, where the paper applies it to their direct sum. -/

noncomputable section

open Equiv Filter Finset Matrix Real UnitaryRep YoungDiagram

namespace GroupDiameter

variable {n : ℕ} {Y : YoungDiagram} (μ : Law (Perm (Fin n))) (g : Perm (Fin n))

/-! ## Fourier inversion -/

/-- The term of the diagram `Y` in the Fourier expansion of `n! μ(g)`. -/
def fourierTerm (Y : YoungDiagram) : ℝ := Y.numTableaux * (transform (specht n Y) μ * specht n Y g⁻¹).trace.re

theorem sum_fourierTerm : ∑ Y ∈ ofCard n, fourierTerm μ g Y = n.factorial * μ.mass g := by
  simpa [fourierTerm, transform_apply, UnitaryRep.fourier] using
    congrArg Complex.re (fourier_inversion_specht (μ.mass ·) g)

/-- A single row has only one standard tableau. -/
theorem numTableaux_of_level_zero (h : level Y = 0) : Y.numTableaux = 1 :=
  le_antisymm (by simpa [show Y.tail.card = 0 from h, numTableaux_of_card_eq_zero h] using Y.numTableaux_le_choose_mul)
    Y.numTableaux_pos

/-- The single row is the only diagram of level 0. -/
theorem card_level_zero (n : ℕ) : #{Y ∈ ofCard n | level Y = 0} = 1 := by
  refine card_eq_one.2 ⟨rectangle 1 n, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨by simp, ?_⟩, fun Y hY => ?_⟩⟩
  · exact card_eq_zero.2 (eq_empty_of_forall_notMem (by simp))
  · obtain ⟨card, row⟩ := mem_filter.1 hY
    refine eq_of_le_of_card_le (le_def.2 fun ⟨i, j⟩ cell => mem_rectangle.2 ⟨?_, ?_⟩) (by simp [mem_ofCard.1 card])
    · obtain _ | i := i
      exacts [one_pos, absurd (mem_tail.2 cell) (notMem_of_card_eq_zero (c := (i, j)) row)]
    · exact (Nat.le_add_left j i).trans_lt ((add_lt_card cell).trans_eq (mem_ofCard.1 card))

theorem fourierTerm_row (card : Y.card = n) (row : level Y = 0) : fourierTerm μ g Y = 1 := by
  have trivial := specht_of_rowLen_eq card (by have := Y.card_tail_add_rowLen; unfold level at row; omega)
  rw [fourierTerm, re_trace_transform_mul]
  simp [trivial, StandardTableau.card_ofShape card, numTableaux_of_level_zero row]

theorem fourierTerm_column (card : Y.card = n) (column : level Y.transpose = 0) :
    fourierTerm μ g Y = μ.ex sgn * sgn g := by
  have sign := specht_of_colLen_eq card <| by
    simpa [show Y.transpose.tail.card = 0 from column, card] using Y.transpose.card_tail_add_rowLen
  have dim : Y.numTableaux = 1 := by rw [← numTableaux_transpose, numTableaux_of_level_zero column]
  rw [fourierTerm, re_trace_transform_mul, ← Law.ex_mul_const]
  simp [sign, StandardTableau.card_ofShape card, dim, sgn, mul_comm]

/-- Fourier inversion, with the terms of the trivial and sign representations taken out. -/
theorem deviation_eq_sum (hn : 2 ≤ n) : n.factorial * μ.mass g - 1 - μ.ex sgn * sgn g =
    ∑ Y ∈ ofCard n with level Y ≠ 0 ∧ level Y.transpose ≠ 0, fourierTerm μ g Y := by
  have once (c : ℝ) : ∑ Y ∈ ofCard n, (if level Y = 0 then c else 0) = c := by
    rw [← sum_filter, sum_const, card_level_zero, one_smul]
  rw [← sum_fourierTerm, ← once (μ.ex sgn * sgn g), ← sum_transpose fun Y => if level Y = 0 then _ else 0, ← once 1,
    ← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun Y hY => ?_
  rw [mem_ofCard] at hY
  by_cases row : level Y = 0
  · have wide : (0, 1) ∈ Y := mem_iff_lt_rowLen.2 (by have := Y.card_tail_add_rowLen; unfold level at row; omega)
    have column : level Y.transpose ≠ 0 := fun h => notMem_of_card_eq_zero (c := (0, 0)) h (by simpa using wide)
    simp [row, column, fourierTerm_row μ g hY row]
  by_cases column : level Y.transpose = 0
  · simp [row, column, fourierTerm_column μ g hY column]
  · simp [row, column]

/-- A convolution of `2 k` measures `η` is uniform up to sign, with error `2 k ε`, if each has `tr ρ°(η̃ ^ k) ≤ ε`. -/
theorem uniformUpToSign_remainder (hn : 2 ≤ n) {k : ℕ} (hk : k ≠ 0) {ηs : List (Law (Perm (Fin n)))}
    (length : ηs.length = 2 * k) {ε : ℝ} (small : ∀ η ∈ ηs, remainder (symmetrize η ^ k) ≤ ε) :
    UniformUpToSign (ηs.length * ε) ηs.prod := fun g => by
  have term (Y) : |fourierTerm ηs.prod g Y| ≤ ∑ i, Y.numTableaux * tr (specht n Y) (symmetrize (ηs.get i) ^ k) := by
    obtain ⟨η, mem, bound⟩ := holder (specht n Y) (μs := ηs) 1 hk (by rwa [one_mul])
    obtain ⟨i, rfl⟩ := List.get_of_mem mem
    rw [pow_one, Nat.cast_one, schattenNorm_one] at bound
    rw [fourierTerm, abs_mul, Nat.abs_cast, ← mul_sum, trace_mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc _ ≤ ‖(specht n Y g⁻¹ * transform (specht n Y) ηs.prod).trace‖ := Complex.abs_re_le_norm _
      _ ≤ (transform (specht n Y) ηs.prod).traceNorm :=
          norm_trace_mul_le_traceNorm (opNorm_le_one_of_unitary (UnitaryRep.mem_unitaryGroup _ _)) _
      _ ≤ tr (specht n Y) (symmetrize (ηs.get i) ^ k) := bound
      _ ≤ _ := single_le_sum (fun i _ => ((positiveDefinite_symmetrize (ηs.get i)).pow k).tr_nonneg _) (mem_univ i)
  rw [deviation_eq_sum _ _ hn]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun Y _ => term Y).trans ?_)
  rw [sum_comm]
  exact (sum_le_sum fun i _ => small _ (ηs.get_mem i)).trans (by simp)

/-! ## The theorems -/

/-- From a third of the points to the whole group. The number of factors is `4 K`. -/
theorem third_to_whole_group : ThirdToWholeGroup := by
  have strong := strong_bound
  have hK : 2 ≤ 2 ^ 40 := by norm_num
  generalize 2 ^ 40 = K at strong hK
  obtain ⟨N, strong⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and strong)
  refine ⟨2 * (2 * K), by omega, max ((2 * (2 * K) : ℕ) * 50) ((N.factorial + 2) * N), fun n hn μs each long => ?_⟩
  -- Any further factors are absorbed into the last one.
  obtain ⟨ηs, length, mixes, prod⟩ := exists_blocks (Q := (Mixes · (n / 3))) (a := 1) (b := 2 * (2 * K))
    (fun | μ :: l, mixes, _ => (mixes μ (by simp)).mul_right l.prod) (by omega) each (by omega)
  rw [← prod]
  obtain large | small := le_total N n
  · obtain ⟨two_le, strong⟩ := strong n large
    refine (uniformUpToSign_remainder two_le (by omega) length fun η hη =>
      strong _ (positiveDefinite_symmetrize η) (mixes η hη).fixedTuples_le).mono ?_
    rw [length, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_left _ _) n.cast_nonneg
  · refine (uniformUpToSign_factorial _).mono ((le_div_iff₀ (Nat.cast_pos.2 hn)).2 (le_max_of_le_right ?_))
    exact_mod_cast Nat.mul_le_mul (Nat.add_le_add_right (Nat.factorial_le small) 2) small

/-- **Theorem 1.4.** Cut the factors into blocks, each long enough to mix a third of the points. -/
theorem whole_group : WholeGroup := by
  obtain ⟨r, hr, C, whole⟩ := third_to_whole_group
  refine ⟨max (2 * r) C, fun n t μs h mixes long => ?_⟩
  have one_le : 1 ≤ (log n / log t) ^ (30 * log n) :=
    one_le_rpow ((one_le_div (zero_lt_one.trans_le h.one_le_log_t)).2 h.log_le) (by linarith [h.log_n_pos])
  have third := fun l => third_of_the_points n t l h
  generalize (log n / log t) ^ (30 * log n) = block at one_le third long
  have enough : (r * ⌈block⌉₊ : ℝ) ≤ μs.length :=
    calc (r * ⌈block⌉₊ : ℝ) ≤ r * (2 * block) := by gcongr; linarith [Nat.ceil_lt_add_one (zero_le_one.trans one_le)]
      _ = 2 * r * block := by ring
      _ ≤ max (2 * r : ℝ) C * block := mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans one_le)
      _ ≤ μs.length := long
  obtain ⟨ηs, length, blocks, prod⟩ := exists_blocks (Q := (Mixes · (n / 3))) (a := ⌈block⌉₊)
    (fun l mixes long => third l mixes (Nat.ceil_le.1 long)) hr mixes (by exact_mod_cast enough)
  rw [← prod]
  exact (whole n (Nat.cast_pos.1 h.n_pos) ηs blocks length.ge).mono
    (div_le_div_of_nonneg_right (le_max_right _ _) n.cast_nonneg)

end GroupDiameter
