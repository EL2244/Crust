import MaskedHiding.LeafStepDefs
open Finset Classical Module Polynomial
noncomputable section
namespace MaskedHiding.LeafRounds.Prog
variable {F K : Type} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K] (P : Prog F K)
variable {L : Type} [Field L] [Algebra F L] (ξ : Fin P.ϱ → L × L)

theorem al_low (s : ℕ → Ans K) (p : ℕ) (h : p < 32) : P.al s p = 0 := by
  simp [al, w7, fold, w6, frob, wt, h]
theorem rows_add (o o' : Rw P.na → F) (π π' μ μ' : K) (i) :
    P.rows (o + o') (π + π') (μ + μ') i = P.rows o π μ i + P.rows o' π' μ' i := by
  rcases i with i | i | i <;> simp [rows]
theorem gpoly_add (x y) : P.gpoly ξ (x + y) = P.gpoly ξ x + P.gpoly ξ y := by
  have := fun p => P.rows_add (x.1 · p) (y.1 · p) (x.2.1 p) (y.2.1 p) (x.2.2.1 p) (y.2.2.1 p)
  have e : ∀ p i, P.rows ((x + y).1 · p) ((x + y).2.1 p) ((x + y).2.2.1 p) i = _ := this
  simp only [gpoly, e]
  simp only [map_add, add_mul, mul_add, sum_add_distrib, Prod.snd_add, Pi.add_apply]
  ring
theorem XL_deg (c) : (P.XL c : L[X]).natDegree = c := by rw [XL, natDegree_map, (P.hX c).2]
theorem g_onto (τ : Fin (P.k + P.ϱ - 1) → L) :
    ∃ f0, (fun n : Fin (P.k + P.ϱ - 1) => (P.gpoly ξ (0, 0, 0, f0)).coeff n) = τ := by
  have d := Matrix.det_matrixOfPolynomials (fun j : Fin (P.k + P.ϱ - 1) => (P.XL j : L[X]))
    (fun j => P.XL_deg j) fun j => (P.hX j).1.map _
  obtain ⟨f0, h⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (d ▸ isUnit_one)) τ
  refine ⟨f0, h ▸ funext fun n => ?_⟩
  have : ∀ i, P.rows (fun _ => 0) 0 0 i = 0 := fun i => by rcases i with i | i | i <;> simp [rows]
  simp [gpoly, this, Matrix.mulVec, dotProduct, mul_comm]
theorem g_deg (x) : (P.gpoly ξ x).natDegree < P.k + P.ϱ - 1 := by
  have a : ∀ (m : ℕ) (c : Fin m → L), (∑ p, C (c p) * P.XL p : L[X]).natDegree ≤ m - 1 := fun m c =>
    natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (by rw [XL_deg]; omega)
  have := P.hk; have := P.hϱ
  refine lt_of_le_of_lt (natDegree_add_le_of_degree_le (n := P.k + P.ϱ - 2) (a _ _)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
      ((add_le_add (a _ _) (a _ _)).trans (by omega)))) (by omega)
theorem g_back (a : F) (f π μ f0) : ∑ p : Fin (P.k + P.ϱ - 1), algebraMap F L ((P.X p).eval a) * f0 p
    = ∑ n : Fin (P.k + P.ϱ - 1), (P.gpoly ξ (f, π, μ, f0)).coeff n * algebraMap F L a ^ n.val
      - ∑ i, (P.zz ξ (P.num i)).eval (algebraMap F L a) * algebraMap F L (P.rows
        (fun r => ∑ p : Fin P.k, (P.X p).eval a * f r p) (∑ p : Fin P.k, (P.X p).eval a • π p)
        (∑ p : Fin P.k, (P.X p).eval a • μ p) i) := by
  have e : ∀ c, (P.XL c : L[X]).eval (algebraMap F L a) = algebraMap F L ((P.X c).eval a) := fun c => by
    rw [XL, eval_map, eval₂_at_apply]
  have r : ∀ i, P.rows (fun r => ∑ p : Fin P.k, (P.X p).eval a * f r p) (∑ p : Fin P.k, (P.X p).eval a • π p)
      (∑ p : Fin P.k, (P.X p).eval a • μ p) i = ∑ p : Fin P.k, P.rows (f · p) (π p) (μ p) i * (P.X p).eval a := by
    rintro (i | i | i) <;> simp [rows, mul_comm]
  rw [Fin.sum_univ_eq_sum_range fun n => (P.gpoly ξ (f, π, μ, f0)).coeff n * algebraMap F L a ^ n,
    ← eval_eq_sum_range' (P.g_deg ξ _)]
  simp only [gpoly, eval_add, eval_finsetSum, eval_mul, eval_C, e, r, map_sum, map_mul, add_sub_cancel_right,
    mul_comm (f0 _)]
end MaskedHiding.LeafRounds.Prog
