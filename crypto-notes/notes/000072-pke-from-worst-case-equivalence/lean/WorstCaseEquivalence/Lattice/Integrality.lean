import WorstCaseEquivalence.Lattice.Reduction
import Shared.LinearAlgebra.Rank

/-!
# Rational components have integer traces, and can be reduced modulo `q`

This is Lemma 7.3(a), and what Section 7.1 needs of Lemma 7.1. Schur's orthogonality relation writes `E` as in equation (7.1),
with denominators that have no prime factor above `n`.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix Module

variable {n q : ℕ} [Fact q.Prime] {G : Subgroup (Perm (Fin n))} {E X : Square ℚ n} {g : Perm (Fin n)}

theorem trace_mul_transpose_eq_sum (X Y : Square ℚ n) : (X * Yᵀ).trace = ∑ p : Fin n × Fin n, X p.1 p.2 * Y p.1 p.2 :=
  (Fintype.sum_prod_type fun p : Fin n × Fin n => X p.1 p.2 * Y p.1 p.2).symm

theorem entry_mul_self_le_trace (X : Square ℚ n) (i j : Fin n) : X i j * X i j ≤ (X * Xᵀ).trace :=
  (Finset.single_le_sum (f := fun p : Fin n × Fin n => X p.1 p.2 * X p.1 p.2) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ (i, j))).trans_eq (trace_mul_transpose_eq_sum X X).symm

theorem eq_zero_of_trace_mul_transpose (h : (X * Xᵀ).trace = 0) : X = 0 :=
  trace_mul_conjTranspose_self_eq_zero_iff.1 h

namespace IsCentral
variable (hE : IsCentral G E) (idem : E * E = E)
include hE idem

/-- A central idempotent is an orthogonal projection. -/
theorem mul_transpose_self : E * Eᵀ = E := by
  have comm : Eᵀ * E = E * Eᵀ := hE.commute hE.transpose.mem
  have idem' : Eᵀ * Eᵀ = Eᵀ := by rw [← transpose_mul, idem]
  have kills : (E - E * Eᵀ) * Eᵀ = 0 := by rw [sub_mul, mul_assoc, idem', sub_self]
  refine (sub_eq_zero.1 (eq_zero_of_trace_mul_transpose ?_)).symm
  rw [transpose_sub, transpose_mul, transpose_transpose, mul_sub]
  conv_lhs => enter [1, 2, 2]; rw [← comm]
  rw [← mul_assoc, kills, zero_mul, sub_self, trace_zero]

theorem transpose_eq : Eᵀ = E := by rw [← hE.mul_transpose_self idem, transpose_mul, transpose_transpose]

theorem abs_entry_le (i j : Fin n) : |E i j| ≤ 1 := by
  have le (j) : E i j * E i j ≤ E i i := (Finset.single_le_sum (f := fun j => E i j * E i j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ j)).trans_eq (congrFun₂ (hE.mul_transpose_self idem) i i)
  have := le i
  have := le j
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (E i i - 1)], by nlinarith [sq_nonneg (E i i - 1)]⟩

/-- **Lemma 7.3(a).** -/
theorem exists_trace_eq_int (hg : g ∈ G) : ∃ t : ℤ, (E * permMatrix ℚ g).trace = t ∧ |t| ≤ n := by
  obtain ⟨t, ht⟩ := Subring.mem_bot.1 <| trace_mem_integers_of_isIntegral <|
    isIntegral_projection_mul idem (isOfFinOrder_permMatrix g) (hE.comm g hg).symm
  have : |(E * permMatrix ℚ g).trace| ≤ n := (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ => (1 : ℚ)) fun i _ => by
      simpa [mul_permMatrix_apply] using hE.abs_entry_le idem i (g i)).trans_eq (by simp)
  rw [← ht] at this
  exact ⟨t, ht.symm, by exact_mod_cast this⟩

end IsCentral

namespace IsComponent
variable (hE : IsComponent G E)
include hE

theorem rank_pos : 0 < E.rank := Nat.pos_of_ne_zero fun h => hE.ne_zero (rank_eq_zero_iff.1 h)

/-- **Equation (7.1).** -/
theorem eq_average : E = ((E.rank : ℚ)⁻¹ * finrank ℚ (component G E)) •
    groupAverage ℚ G fun g => (E * permMatrix ℚ g⁻¹).trace • permMatrix ℚ g := by
  have move := (IsCentral.one (G := G)).invariant_frameOperator.mul_left hE.mem 1
  have frame := hE.tight_frame charAbove_rat (one_mem _)
  simp only [frameOperator_apply, groupAverage.mul_left, mul_one, one_mul, Matrix.mul_smul] at move frame
  rw [move, mul_smul, frame, trace_eq_rank_of_mul_self hE.idem, inv_smul_smul₀ (Nat.cast_ne_zero.2 hE.rank_pos.ne')]

end IsComponent

namespace IsCentral
variable (hE : IsCentral G E) (idem : E * E = E) (hq : n < q)
include hE idem hq

private theorem exists_reduction : ∃ Y ∈ groupAlgebra (𝔽 q) G, IsReduction E Y := by
  refine hE.idempotent_induction (p := fun E => ∃ Y ∈ groupAlgebra (𝔽 q) G, IsReduction E Y) ⟨0, zero_mem _, .zero⟩
    (fun E hE => ?_) (fun _ _ _ _ _ _ _ ⟨Y, hY, h⟩ ⟨Y', hY', h'⟩ => ⟨_, add_mem hY hY', h.add h'⟩) idem
  choose! t ht using fun g => hE.exists_trace_eq_int hE.idem (g := g)
  refine ⟨((E.rank : 𝔽 q)⁻¹ * finrank ℚ (component G E)) • groupAverage (𝔽 q) G fun g => (t g⁻¹ : 𝔽 q) • permMatrix (𝔽 q) g,
    (groupAlgebra _ G).toSubmodule.smul_mem _ (groupAverage.mem fun g hg => Submodule.smul_mem _ _ (groupAlgebra.perm_mem hg)), ?_⟩
  conv => enter [1]; rw [hE.eq_average]
  exact .smul ((IsResidue.inv_natCast (charAbove_of_lt hq _ hE.rank_pos E.rank_le_width)).mul (.natCast _))
    (.average hq fun g hg => .smul ((ht _ (G.inv_mem hg)).1 ▸ .intCast _) (.perm g))

theorem reducible : Reducible q E := let ⟨_, _, h⟩ := hE.exists_reduction idem hq; h.reducible

theorem isReduction : IsReduction E (reduce q E) := (hE.reducible idem hq).isReduction

theorem isCentral_reduce : IsCentral G (reduce q E) := by
  obtain ⟨Y, hY, h⟩ := hE.exists_reduction idem hq
  rw [h.reduce_eq]
  exact ⟨hY, fun g hg => ((IsReduction.perm g).mul h).transfer (h.mul (.perm g)) (hE.comm g hg)⟩

theorem reduce_idem : reduce q E * reduce q E = reduce q E :=
  have h := hE.isReduction idem hq
  (h.mul h).transfer h idem

end IsCentral

/-- The frame stays tight modulo `q`, although the component may split there. -/
theorem IsComponent.tight_frame_reduce (hE : IsComponent G E) (hq : n < q) {X : Square (𝔽 q) n} (hX : X ∈ groupAlgebra (𝔽 q) G) :
    (finrank ℚ (component G E) : 𝔽 q) • frameOperator G (reduce q E) X = (E.rank : 𝔽 q) • (reduce q E * X) := by
  have reduction := hE.isReduction hE.idem hq
  refine groupAlgebra.induction hX (fun h hh => ?_) (fun X Y h h' => by simp only [map_add, mul_add, smul_add, h, h'])
    fun c X h => by rw [map_smul, smul_comm, h, Matrix.mul_smul, smul_comm]
  have frame := hE.tight_frame charAbove_rat (groupAlgebra.perm_mem hh)
  rw [trace_eq_rank_of_mul_self hE.idem] at frame
  rw [frameOperator_apply] at frame ⊢
  exact IsReduction.transfer
    (.smul (.natCast _) (.average hq fun g _ => .smul ((IsReduction.perm _).mul (.perm _)).trace (reduction.mul (.perm g))))
    (.smul (.natCast _) (reduction.mul (.perm h))) frame

end WorstCaseEquivalence
