import HalvingChain
/-! H is invertible over F_2 for any generator x of K = GF(2^N) inside any F; the fields used. -/
open Finset
namespace HashRowRounds
theorem dual_of_basis {K F : Type} [Field K] [Finite K] [Algebra (ZMod 2) K] [Field F] (f : K →+* F)
    (p : PowerBasis (ZMod 2) K) {m : ℕ} (hd : p.dim = 2 ^ m) :
    ∃ Hi : ℕ → ℕ → F, (∀ i k, Hi i k = 0 ∨ Hi i k = 1) ∧ Dual m (f p.gen) Hi := by
  have := p.finite
  let M := Algebra.traceMatrix (ZMod 2) p.basis
  have hM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (Algebra.discr_not_zero_of_basis (ZMod 2) p.basis))
  let g : ZMod 2 →+* F := f.comp (algebraMap _ K)
  have ht : ∀ u, tr p.dim (f u) = g (Algebra.trace (ZMod 2) K u) := fun u => by
    simp [g, tr, FiniteField.algebraMap_trace_eq_sum_pow, p.finrank]
  refine ⟨fun i k => if h : i < p.dim ∧ k < p.dim then g (M⁻¹ ⟨i, h.1⟩ ⟨k, h.2⟩) else 0, fun i k => ?_, ?_, ?_⟩
  · have : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    beta_reduce
    split_ifs with h
    · rcases this (M⁻¹ ⟨i, h.1⟩ ⟨k, h.2⟩) with e | e <;> simp [e]
    · simp
  · have := Fintype.ofFinite K
    have hc : Fintype.card K = 2 ^ 2 ^ m := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, p.finrank, hd]
    rw [← map_pow, ← hc, FiniteField.pow_card]
  · rw [← hd]
    intro i hi j hj
    have e := congrArg (fun A => g (A ⟨i, hi⟩ ⟨j, hj⟩)) hM
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply, Fin.mk.injEq, apply_ite g, map_one, map_zero] at e
    rw [← e, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [dif_pos (And.intro hi k.2), ← map_pow, ht]
    simp [M, Algebra.traceMatrix_apply, pow_add, mul_comm]

theorem dual_192 : ∃ (x : GaloisField 2 192) (Hi : ℕ → ℕ → GaloisField 2 192), Dual 6 x Hi := by
  let p := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 64)
  have hd : p.dim = 2 ^ 6 := by rw [← p.finrank, GaloisField.finrank 2 (by norm_num)]; norm_num
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 64) (L := GaloisField 2 192)
    (by rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num)
  obtain ⟨Hi, _, h⟩ := dual_of_basis f.toRingHom p hd
  exact ⟨_, Hi, h⟩
end HashRowRounds
