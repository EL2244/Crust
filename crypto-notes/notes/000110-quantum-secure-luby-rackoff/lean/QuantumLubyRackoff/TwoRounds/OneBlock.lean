import QuantumLubyRackoff.Method.IdealWorld

/-! # One block (Lemma 9.1, Step 1)

The block of a database `D` at an unrecorded point consists of `D` and its extensions at that point. Compression acts on each
block separately. If the amplitudes of the extensions nearly sum to zero, it does little more than spread the amplitude of
`D` evenly over them. Both kinds of query are reduced to this fact. -/

noncomputable section
namespace QuantumLubyRackoff.EvenMansour
open Matrix Finset Shared.Quantum IdealOracle
variable {Φ Z G E : Type} [Fintype E] [DecidableEq E] {O : IdealOracle Φ Z G E} {z x : Z} {D J : Finset E}
  {u u' h : Ket (Finset E)} {m t : ℕ}

local notation "N" => Fintype.card G

/-- The triangle inequality, for squared norms. -/
theorem normSq_mulVec_sub_le {U : Op (Finset E)} (unitary : IsUnitary U) {a b : ℝ} (first : normSq (h - u) ≤ a)
    (second : normSq (U *ᵥ u - u') ≤ b) : normSq (U *ᵥ h - u') ≤ 2 * a + 2 * b := by
  have triangle := norm₂_triangle (U *ᵥ h) (U *ᵥ u) u'
  rw [← mulVec_sub, unitary.norm₂_mulVec] at triangle
  rw [← norm₂_sq] at first second ⊢
  linarith [pow_le_pow_left₀ (norm₂_nonneg _) triangle 2, sq_nonneg (‖h - u‖₂ - ‖U *ᵥ u - u'‖₂)]

/-- The squared norm of `u` on the block of `D` at `z`. -/
def onBlock (O : IdealOracle Φ Z G E) (z : Z) (u : Ket (Finset E)) (D : Finset E) : ℝ := outcomeProb u (O.forget z · = D)

omit [DecidableEq E] in
theorem onBlock_nonneg : 0 ≤ onBlock O z u D := outcomeProb_nonneg _ _

omit [DecidableEq E] in
theorem sum_onBlock (O : IdealOracle Φ Z G E) (z : Z) (u : Ket (Finset E)) : ∑ D, onBlock O z u D = normSq u :=
  sum_outcomeProb _ _

omit [DecidableEq E] in
theorem exists_of_onBlock_ne_zero (ne : onBlock O z u D ≠ 0) : ∃ I, D ⊆ I ∧ u I ≠ 0 := by
  obtain ⟨I, -, term⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨rfl, occurs⟩ : O.forget z I = D ∧ u I ≠ 0 := by simpa using term
  exact ⟨I, O.forget_subset z I, occurs⟩

/-- The errors of different blocks are orthogonal. -/
theorem normSq_le_of_blocks {ι : Type} [Fintype ι] (root : ι → Finset E) {bound : ι → ℝ} (nonneg : ∀ i, 0 ≤ bound i)
    (each : ∀ I, u I ≠ 0 ∨ u' I ≠ 0 → ∃ i, O.forget z I = root i ∧ onBlock O z (O.compress z *ᵥ u - u') (root i) ≤ bound i) :
    normSq (O.compress z *ᵥ u - u') ≤ ∑ i, bound i := by
  rw [← sum_onBlock O z, ← sum_fiberwise univ root]
  refine sum_le_sum fun D _ => ?_
  by_cases occurs : ∃ I, O.forget z I = D ∧ (u I ≠ 0 ∨ u' I ≠ 0)
  · obtain ⟨I, rfl, ne⟩ := occurs
    obtain ⟨i, same, le⟩ := each I ne
    rw [same]
    exact le.trans (single_le_sum (fun i _ => nonneg i) (by simp))
  · simp only [not_exists, not_and, not_or, not_not] at occurs
    rw [onBlock, outcomeProb_eq]
    refine (sum_eq_zero fun I _ => ite_eq_right_iff.2 fun inBlock => ?_).trans_le (sum_nonneg fun i _ => nonneg i)
    have zero : (O.compress z *ᵥ u) I = 0 :=
      compressAlong_mulVec_eq_zero (O.forget_forget z) fun I' same => (occurs I' (same.trans inBlock)).1
    simp [zero, (occurs I inBlock).2]

variable [Fintype G]

theorem onBlock_eq (free : ¬O.Defined z D) (u : Ket (Finset E)) :
    onBlock O z u D = ‖u D‖ ^ 2 + ∑ y ∈ O.answers z D, ‖u (insert (O.entry z y) D)‖ ^ 2 := by
  rw [← sum_extensions_forget free fun I => ‖u I‖ ^ 2, onBlock, outcomeProb_eq, ← sum_filter,
    ← add_sum_erase {I | O.forget z I = D} _ (mem_filter.2 ⟨mem_univ D, forget_of_not_defined free⟩)]
  exact congrArg _ (sum_congr (by ext; simp [and_comm]) fun _ _ => rfl)

variable [DecidableEq G] {Y Y' : Finset G}

theorem norm_sum_sdiff_sq_le (free : ¬O.Defined z D) (u : Ket (Finset E)) (Y : Finset G) :
    ‖∑ y ∈ O.answers z D \ Y, u (insert (O.entry z y) D)‖ ^ 2 ≤ #Yᶜ * onBlock O z u D := by
  refine (norm_sum_sq_le _ _).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact mod_cast card_le_card fun y hy => mem_compl.2 (mem_sdiff.1 hy).2
  · rw [onBlock_eq free]
    exact le_add_of_nonneg_of_le (by positivity) (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity)

/-- The uniform superposition over `B` is close to that over `Y'`, cut down to a large common subset. -/
theorem uniform_close {B : Finset G} (hB : B.Nonempty) (hY' : Y'.Nonempty) (sub : Y ⊆ B) (sub' : Y ⊆ Y') :
    ∑ y ∈ B, ((√(#B : ℝ))⁻¹ - if y ∈ Y then (√(#Y' : ℝ))⁻¹ else 0) ^ 2 ≤ 2 * (#Yᶜ / N) := by
  have pos : (0 : ℝ) < N := mod_cast hB.card_pos.trans_le (card_le_univ B)
  have large {S : Finset G} (hS : S.Nonempty) : (√(N : ℝ))⁻¹ ≤ (√(#S : ℝ))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 (mod_cast hS.card_pos)) (Real.sqrt_le_sqrt (mod_cast card_le_univ S))
  have unit {S S' : Finset G} (sub : S ⊆ S') : #S * (√(#S' : ℝ))⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (mod_cast card_le_card sub) (Nat.cast_nonneg _)
  have overlap := mul_le_mul_of_nonneg_left (mul_le_mul (large hB) (large hY') (by positivity) (by positivity))
    (Nat.cast_nonneg (α := ℝ) #Y)
  rw [← mul_inv, Real.mul_self_sqrt pos.le] at overlap
  have rest : #Y * (N : ℝ)⁻¹ + #Yᶜ / N = 1 := by
    rw [← div_eq_mul_inv, ← add_div, ← Nat.cast_add, card_add_card_compl, div_self pos.ne']
  have expand (β γ : ℝ) (y : G) : (β - if y ∈ Y then γ else 0) ^ 2 = β ^ 2 + if y ∈ Y then γ ^ 2 - 2 * (β * γ) else 0 := by
    split_ifs <;> ring
  simp only [expand, sum_add_distrib, sum_ite_mem, inter_eq_right.2 sub, sum_const, nsmul_eq_mul]
  linarith [unit (subset_refl B), unit sub']

/-- Let `u'` arise from `u` by spreading the amplitude of `D` over all but `m` of the answers. If the amplitudes of the
extensions have a small sum, then decompression nearly turns `u` into `u'`. Here `F` bounds the weight of the block. -/
theorem onBlock_le {F : ℝ} (database : O.IsDatabase D) (free : ¬O.Defined z D) (sub : Y ⊆ O.answers z D) (sub' : Y ⊆ Y')
    (nonempty : Y'.Nonempty) (few : F ≠ 0 → #Yᶜ ≤ m) (half : 2 * m ≤ N) (root : u' D = 0)
    (spread : ∀ y, u' (insert (O.entry z y) D) =
      u (insert (O.entry z y) D) + if y ∈ Y then ((√(#Y' : ℝ))⁻¹ : ℝ) * u D else 0)
    (root_le : ‖u D‖ ^ 2 ≤ F) (sum_le : ‖∑ y ∈ O.answers z D, u (insert (O.entry z y) D)‖ ^ 2 ≤ #Yᶜ * F) :
    onBlock O z (O.compress z *ᵥ u - u') D ≤ 10 * m / N * F := by
  have base := compressAlong_mulVec_base (O.forget_forget z) u (extensions_forget_nonempty.2 ⟨database, free⟩)
  have extension {y} (hy : y ∈ O.answers z D) :=
    compressAlong_mulVec_extension (O.forget_forget z) u (insert_mem_extensions free hy)
  simp only [sum_extensions_forget free, extensionAmp_forget free] at base extension
  have close := uniform_close (database.answers_nonempty z) nonempty sub sub'
  have pos : (0 : ℝ) < #(O.answers z D) := mod_cast (database.answers_nonempty z).card_pos
  have square : (√(#(O.answers z D) : ℝ))⁻¹ ^ 2 = (#(O.answers z D) : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt pos.le]
  rw [onBlock_eq free]
  generalize ∑ y ∈ O.answers z D, u (insert (O.entry z y) D) = S at *
  generalize O.answers z D = B at *
  generalize (√(#B : ℝ))⁻¹ = β at *
  generalize (√(#Y' : ℝ))⁻¹ = γ at *
  -- At an extension, the error comes from the difference of the two superpositions and from the sum `S`.
  have entry (y) (hy : y ∈ B) : ‖(O.compress z *ᵥ u - u') (insert (O.entry z y) D)‖ ^ 2 ≤
      2 * ‖u D‖ ^ 2 * (β - if y ∈ Y then γ else 0) ^ 2 + 2 * ((β ^ 2) ^ 2 * ‖S‖ ^ 2) := by
    have split : (O.compress z *ᵥ u - u') (insert (O.entry z y) D) =
        u D * (β - if y ∈ Y then γ else 0 : ℝ) - (β ^ 2 : ℝ) * S := by
      rw [Pi.sub_apply, compress, extension hy, spread]
      split_ifs <;> push_cast <;> ring
    rw [split]
    refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le).trans_eq ?_
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc, mul_add]
  have nonneg : 0 ≤ F := (sq_nonneg _).trans root_le
  calc _ ≤ _ := add_le_add le_rfl (sum_le_sum entry)
    _ = 3 * (‖S‖ ^ 2 / #B) + 2 * ‖u D‖ ^ 2 * ∑ y ∈ B, (β - if y ∈ Y then γ else 0) ^ 2 := by
      rw [Pi.sub_apply, compress, base, root, sub_zero, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        sum_add_distrib, sum_const, ← mul_sum, square, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ 3 * (#Yᶜ * F / #B) + 2 * F * (2 * (#Yᶜ / N)) := by gcongr
    _ ≤ _ := by
      rcases eq_or_ne F 0 with rfl | ne
      · simp
      have few := few ne
      have many : N ≤ #B * 2 := by have := card_add_card_compl Y; have := card_le_card sub; omega
      have many : (N / 2 : ℝ) ≤ #B := (div_le_iff₀ two_pos).2 (mod_cast many)
      have : (0 : ℝ) < N := pos.trans_le (mod_cast card_le_univ B)
      calc _ ≤ 3 * (m * F / (N / 2)) + 2 * F * (2 * (m / N)) := by gcongr
        _ = _ := by field_simp; ring

/-- Equation (9.6). Suppose that `T` copies the ideal block of `J` to the real block of `D`, with the factor `w`, but leaves
out the answers that are not in `Y`. Then it nearly intertwines the two compressions. The reason is validity: the sum of the
amplitudes over `Y` is minus their sum over the few other answers. -/
theorem onBlock_copy_le (ideal : IdealState O x t h) (T : Ket (Finset E) → Ket (Finset E)) {w : ℂ}
    (hD : O.IsDatabase D ∧ ¬O.Defined z D) (hJ : O.IsDatabase J ∧ ¬O.Defined x J)
    (sub : ∀ y ∈ Y, O.IsDatabase (insert (O.entry z y) D) ∧ O.IsDatabase (insert (O.entry x y) J))
    (few : #Yᶜ ≤ 2 * #J) (small : 4 * t ≤ N) (root : ∀ h, T h D = w * h J)
    (copy : ∀ h y, T h (insert (O.entry z y) D) = if y ∈ Y then w * h (insert (O.entry x y) J) else 0) :
    onBlock O z (O.compress z *ᵥ T h - T (O.compress x *ᵥ h)) D ≤ 20 * t / N * (‖w‖ ^ 2 * onBlock O x h J) := by
  have subD : Y ⊆ O.answers z D := fun y hy => mem_answers.2 (sub y hy).1
  have subJ : Y ⊆ O.answers x J := fun y hy => mem_answers.2 (sub y hy).2
  rw [show (20 * t : ℝ) = 10 * (2 * t : ℕ) by push_cast; ring]
  refine onBlock_le hD.1 hD.2 subD subJ (hJ.1.answers_nonempty x) (fun ne => ?_) (by omega) ?_ (fun y => ?_) ?_ ?_
  · obtain ⟨I, sub, ne⟩ := exists_of_onBlock_ne_zero (right_ne_zero_of_mul ne)
    have := (card_le_card sub).trans (ideal.card_le ne)
    omega
  · rw [root, compress_mulVec_of_not_defined ideal.valid hJ.1 hJ.2, mul_zero]
  · rw [copy, copy, root]
    split_ifs with hy
    · rw [compress_mulVec_insert ideal.valid hJ.2 (subJ hy)]
      ring
    · rw [add_zero]
  · rw [root, norm_mul, mul_pow, onBlock_eq hJ.2]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have valid := validAlong_forget.1 ideal.valid J hJ.2
    rw [← sum_sdiff subJ] at valid
    simp only [copy, sum_ite_mem, inter_eq_right.2 subD, ← mul_sum]
    rw [eq_neg_of_add_eq_zero_right valid, norm_mul, norm_neg, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_sum_sdiff_sq_le hJ.2 h Y) (by positivity)

end QuantumLubyRackoff.EvenMansour
