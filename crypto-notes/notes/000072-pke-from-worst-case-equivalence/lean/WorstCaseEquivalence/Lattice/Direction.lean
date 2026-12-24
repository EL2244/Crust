import WorstCaseEquivalence.Lattice.Coordinates
import WorstCaseEquivalence.Lattice.DualLattice
import WorstCaseEquivalence.Lattice.Pieces

/-!
# Directions that run along all the stripes (Proposition 7.4)

The paper bounds a determinant to show that the short vectors of `L` do not span. We argue in the dual lattice. Many equations
make `L*` so dense that two of its points are very close. Their difference is orthogonal to every short vector of `L`, since
the inner product is an integer below 1. Its products with character values are still tiny, and they reach every irreducible
piece of the component.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix Module

variable {n q : ℕ} [Fact q.Prime] {G : Subgroup (Perm (Fin n))} {E : Square ℚ n} {D : LinearCode (𝔽 q) (Fin n)}
  {B : Coordinates n}

/-! ## Lengths -/

/-- The sum of the absolute values of the entries. -/
def entrySum (X : Square ℚ n) : ℚ := ∑ p : Position n, |X p.1 p.2|

theorem entrySum_nonneg (X : Square ℚ n) : 0 ≤ entrySum X := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem entrySum_smul (c : ℚ) (X : Square ℚ n) : entrySum (c • X) = |c| * entrySum X := by
  simp [entrySum, Finset.mul_sum, abs_mul]

theorem entrySum_sum_le {ι : Type} [Fintype ι] {X : ι → Square ℚ n} {b : ℚ} (h : ∀ i, entrySum (X i) ≤ b) :
    entrySum (∑ i, X i) ≤ Fintype.card ι * b := by
  simp only [entrySum, Matrix.sum_apply]
  exact (Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_comm.trans_le ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)))

theorem entrySum_permMatrix_mul (g : Perm (Fin n)) (X : Square ℚ n) : entrySum (permMatrix ℚ g * X) = entrySum X := by
  simp only [entrySum, permMatrix_mul_apply, Fintype.sum_prod_type]
  exact Equiv.sum_comp g⁻¹ fun i => ∑ j, |X i j|

private theorem entrySum_basis_le (B : Coordinates n) (i : Fin (n ^ 2)) : entrySum (B.basis i) ≤ n := by
  rw [Coordinates.basis]
  cases B.slot i with
  | none => simp [entrySum]
  | some g =>
    rw [slotMatrix_some, castMatrix_permMatrix, ← mul_one (permMatrix ℚ g), entrySum_permMatrix_mul]
    simp [entrySum, Fintype.sum_prod_type, Matrix.one_apply, apply_ite, -Finset.sum_boole]

private theorem entrySum_characterValue_mul_le (h : Perm (Fin n)) (X : Square ℚ n) :
    entrySum (characterValue G E h * X) ≤ frameRatio G E * entrySum X := by
  classical
  rw [characterValue, Matrix.smul_mul, entrySum_smul, abs_of_nonneg frameRatio_nonneg, classAverage, groupAverage.mul_right,
    groupAverage, entrySum_smul, abs_inv, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (Nat.cast_pos.2 Nat.card_pos)).2 ?_) frameRatio_nonneg
  rw [Nat.card_eq_fintype_card]
  exact entrySum_sum_le fun g => by simp only [← permMatrix_mul, entrySum_permMatrix_mul, le_rfl]

/-! ## The pigeonhole argument -/

private theorem exists_lift {Y : Square (𝔽 q) n} (hY : Y ∈ groupAlgebra (𝔽 q) G) :
    ∃ Z ∈ groupAlgebra ℤ G, castMatrix (𝔽 q) Z = Y :=
  groupAlgebra.induction hY (fun g hg => ⟨_, groupAlgebra.perm_mem hg, castMatrix_permMatrix g⟩)
    (fun _ _ ⟨Z, hZ, h⟩ ⟨Z', hZ', h'⟩ => ⟨_, add_mem hZ hZ', by rw [map_add, h, h']⟩)
    fun c _ ⟨Z, hZ, h⟩ => ⟨_, nsmul_mem hZ c.val, by rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (𝔽 q), 𝔽.cast_val, h]⟩

/-- Among more than `R ^ d` points of a torus of dimension `d`, two are within `1 / R` of each other in every coordinate. -/
private theorem exists_close_pair {ι κ : Type} [Finite ι] [Fintype κ] {R : ℕ} [NeZero R] (x : ι → κ → ℚ)
    (many : R ^ Fintype.card κ < Nat.card ι) : ∃ a b, a ≠ b ∧ ∀ i, ∃ z : ℤ, |x a i - x b i - z| ≤ 1 / R := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, b, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a i => (⌊R * x a i⌋ : ZMod R)) (by simpa using many)
  refine ⟨a, b, ne, fun i => ?_⟩
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun eq i).symm
  have hz : (⌊R * x a i⌋ - ⌊R * x b i⌋ : ℚ) = R * z := by exact_mod_cast hz
  have pos : (0 : ℚ) < R := Nat.cast_pos.2 (NeZero.pos R)
  refine ⟨z, (le_div_iff₀ pos).2 ?_⟩
  rw [← abs_of_pos pos, ← abs_mul, abs_le]
  constructor <;> linarith [Int.floor_le (R * x a i), Int.lt_floor_add_one (R * x a i), Int.floor_le (R * x b i),
    Int.lt_floor_add_one (R * x b i)]

/-- **Many equations give a tiny nonzero point of the dual lattice.** -/
theorem exists_tiny_dual_point (hB : B.IsBasis G E) (hq : n < q) (many : Constrains G D E) :
    ∃ ξ ∈ dualLattice G D D, E * ξ ≠ 0 ∧ ∀ i, |B.coord i ξ| ≤ 1 / n ^ 17 := by
  have hE := hB.isComponent
  have q_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  have : NeZero (n ^ 17) := ⟨pow_ne_zero _ (hE.rank_pos.trans_le E.rank_le_width).ne'⟩
  -- Each equation on the component gives a point of the dual lattice.
  have lift (τ : (equations G D D).map (LinearMap.mulLeft (𝔽 q) (reduce q E))) :
      ∃ Y ∈ groupAlgebra ℤ G, castMatrix (𝔽 q) Y ∈ equations G D D ∧ reduce q E * castMatrix (𝔽 q) Y = τ.1 := by
    obtain ⟨_, equation, eq⟩ := τ.2
    obtain ⟨Y, hY, rfl⟩ := exists_lift equation.1
    exact ⟨Y, hY, equation, eq⟩
  choose Y hY equation image using lift
  obtain ⟨τ, τ', ne, close⟩ :=
    exists_close_pair (R := n ^ 17) (fun τ (i : B.used) => B.coord i ((q : ℚ)⁻¹ • castMatrix ℚ (Y τ))) <| by
      rwa [Fintype.card_coe, hB.card_used, Module.natCard_eq_pow_finrank (K := 𝔽 q), Nat.card_eq_fintype_card, 𝔽.card]
  choose! z hz using fun i hi => close ⟨i, hi⟩
  -- Subtract two close points, and the nearest point of `Λ`.
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y τ - Y τ' - q • ∑ i, z i • slotMatrix (B.slot i) := ⟨_, rfl⟩
  have residue : castMatrix (𝔽 q) Z = castMatrix (𝔽 q) (Y τ) - castMatrix (𝔽 q) (Y τ') := by
    rw [hZ, map_sub, map_sub, map_nsmul, ← Nat.cast_smul_eq_nsmul (𝔽 q), CharP.cast_eq_zero, zero_smul, sub_zero]
  refine ⟨_, ⟨Z, hZ ▸ sub_mem (sub_mem (hY τ) (hY τ')) (nsmul_mem (sum_mem fun i _ => zsmul_mem (hB.slot_mem i) _) q),
    residue ▸ sub_mem (equation τ) (equation τ'), rfl⟩, fun zero => ne (Subtype.ext ?_), fun i => ?_⟩
  · rw [← image, ← image, ← sub_eq_zero, ← mul_sub, ← residue]
    exact ((hE.isReduction hE.idem hq).mul (.cast Z)).transfer .zero (by simpa [q_ne] using zero)
  by_cases hi : i ∈ B.used
  · have sum : castMatrix ℚ (∑ i, z i • slotMatrix (B.slot i)) = ∑ i, (z i : ℚ) • B.basis i := by
      simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul, Coordinates.basis]
    rw [hZ, map_sub, map_sub, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_sub, smul_sub, inv_smul_smul₀ q_ne, sum, map_sub,
      map_sub, hB.coord_sum, ite_eq_left hi]
    simpa only [Nat.cast_pow] using hz i hi
  · rw [(hB.expand _).2 i hi, abs_zero]
    positivity

/-! ## From one direction to all the pieces -/

/-- Some character values form a basis of the center. By inequality (7.2) there are few of them. -/
private theorem exists_character_basis (hE : IsComponent G E) : ∃ s : Finset G, s.card * frameRatio G E ≤ n ∧
    Submodule.span ℚ (Set.range fun h : s => characterValue G E h.1.1 * E) = centerOf G E := by
  have pos : (0 : ℚ) < E.rank := Nat.cast_pos.2 hE.rank_pos
  have span : Submodule.span ℚ (Set.range fun h : G => characterValue G E h.1 * E) = centerOf G E := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun h =>
      (isCentral_characterValue h.2).mul_mem_centerOf hE.mem_centerOf)) fun z hz => ?_
    have self : classAverageMap ℚ G z * E = z := by
      rw [classAverageMap_apply, classAverage, groupAverage.eq_const charAbove_rat (x := z) fun g hg => by
        rw [hz.1.comm _ (G.inv_mem hg), mul_assoc, permMatrix_inv_mul, mul_one], hE.commute hz.1.mem, hz.2]
    rw [← self]
    refine groupAlgebra.induction hz.1.mem (fun h hh => ?_) (fun _ _ h h' => by simpa only [map_add, add_mul] using add_mem h h')
      fun c _ h => by simpa only [map_smul, Matrix.smul_mul] using Submodule.smul_mem _ c h
    rw [← Submodule.smul_mem_iff _ (mul_ne_zero (inv_ne_zero pos.ne') (hE.finrank_ne_zero charAbove_rat)), classAverageMap_apply]
    exact Submodule.subset_span ⟨⟨h, hh⟩, Matrix.smul_mul ..⟩
  obtain ⟨s, -, -, same, card⟩ := exists_finset_extension_span_eq (K := ℚ) (fun h : G => characterValue G E h.1 * E) (s := ∅)
    linearIndependent_empty_type
  refine ⟨s, le_trans ?_ (Nat.cast_le.2 E.rank_le_width), same.trans span⟩
  rw [card, span, frameRatio, mul_left_comm, inv_mul_le_iff₀ pos, ← sq, ← trace_eq_rank_of_mul_self hE.idem]
  exact hE.finrank_centerOf_mul_le

/-- A common denominator of the dual basis. -/
def Coordinates.denominator (B : Coordinates n) : ℕ := ∏ i, commonDenominator (B.dual i)

/-- **In place of Proposition 7.4.** If `D` imposes many equations on the component, then there are matrices of total length at
most `n⁻¹³` that project to periods, and that meet every irreducible piece of the component. Their denominators are known in
advance. -/
theorem exists_directions (hB : B.IsBasis G E) (hq : n < q) (many : Constrains G D E) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Square ℚ n), ∑ i, entrySum (t i) ≤ 1 / n ^ 13 ∧
      (∀ i, ∃ period ∈ periodLattice G E D D, componentProjection G E (t i) = componentProjection G E period) ∧
      (∀ V : Submodule ℚ (Position n → ℚ), (∀ i, entriesOf (t i) ∈ V) → (∀ X, entriesOf (X - componentProjection G E X) ∈ V) →
        MeetsEveryPiece G V) ∧
      ∀ i, ((n.factorial ^ 2 * (B.denominator * q) : ℕ) : ℚ) • t i ∈ integerMatrices := by
  have hE := hB.isComponent
  have n_pos : (0 : ℚ) < n := Nat.cast_pos.2 (hE.rank_pos.trans_le E.rank_le_width)
  obtain ⟨ξ, hξ, ne, tiny⟩ := exists_tiny_dual_point hB hq many
  obtain ⟨s, few, span⟩ := exists_character_basis hE
  -- `v` has the same projection as `ξ`, and is short even before it is projected.
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ i, B.coord i ξ • B.basis i := ⟨_, rfl⟩
  have mem : v ∈ groupAlgebra ℚ G := hv ▸ hB.sum_mem _
  have same : componentProjection G E ξ = E * v := hv ▸ (hB.expand ξ).1
  have short : entrySum v ≤ n ^ 2 * (1 / n ^ 17 * n) := by
    simpa only [hv, Fintype.card_fin, Nat.cast_pow] using entrySum_sum_le fun i =>
      (entrySum_smul _ _).trans_le (mul_le_mul (tiny i) (entrySum_basis_le B i) (entrySum_nonneg _) (by positivity))
  have project (h : G) (X) :
      componentProjection G E (characterValue G E h.1 * X) = characterValue G E h.1 * componentProjection G E X :=
    hE.invariant_projection.mul_left (isCentral_characterValue h.2).mem X
  obtain ⟨Y, hY, -, eq⟩ := id hξ
  refine ⟨s, inferInstance, fun h => characterValue G E h.1.1 * v, ?_, fun h => ⟨_, characterValue_mul_mem h.1.2 hξ, ?_⟩,
    fun V inside outside => ?_, fun h => ?_⟩
  · calc _ ≤ ∑ _h : s, frameRatio G E * entrySum v := Finset.sum_le_sum fun h _ => entrySum_characterValue_mul_le _ _
      _ = s.card * frameRatio G E * entrySum v := by simp [mul_assoc]
      _ ≤ n * (n ^ 2 * (1 / n ^ 17 * n)) := mul_le_mul few short (entrySum_nonneg _) n_pos.le
      _ = 1 / n ^ 13 := by field_simp
  · rw [project, project, same, hE.projection_of_mem mem]
  · refine hE.meetsEveryPiece (U := (centerOf G E).map (LinearMap.mulRight ℚ v)) ?_ ?_ ?_ ?_ outside
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z * v, (groupAlgebra ℚ G).mul_mem hz.1.mem mem, by simp [← mul_assoc, hz.2]⟩
    · refine (Submodule.ne_bot_iff _).2 ⟨E * v, ⟨E, hE.mem_centerOf, rfl⟩, ?_⟩
      rwa [← same, hE.projection_of_mem (eq ▸ Subalgebra.smul_mem _ (groupAlgebra.map_mem (Int.castRingHom ℚ) hY) _)]
    · rintro y hy _ ⟨z, hz, rfl⟩
      exact ⟨y * z, hy.mul_mem_centerOf hz, mul_assoc ..⟩
    · show _ ≤ V.comap entriesOf
      rw [← span, Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      simpa [project, hE.projection_of_mem mem, mul_assoc] using sub_mem (inside h) (outside (characterValue G E h.1.1 * v))
  · rw [Nat.cast_mul, ← smul_mul_smul_comm, hv, Finset.smul_sum]
    refine mul_mem (hE.denominator_characterValue _) (sum_mem fun i _ => ?_)
    have dual := smul_mem_integerMatrices_of_dvd (b := B.denominator) (commonDenominator_smul_mem (B.dual i))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rw [smul_smul]
    refine smul_mem_integerMatrices ?_ (mem_integerMatrices.2 ⟨_, rfl⟩)
    simpa [← eq, Coordinates.coord_apply, mul_assoc, (Fact.out : q.Prime).ne_zero] using
      trace_mem_integers (mul_mem dual (mem_integerMatrices.2 ⟨Y, rfl⟩))

end WorstCaseEquivalence
