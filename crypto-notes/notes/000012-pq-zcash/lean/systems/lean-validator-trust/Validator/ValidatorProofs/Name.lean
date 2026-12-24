import RowLevels.TowerSoundness
import ProjectedQuotients.PolynomialCommitmentReading
import LayoutProtocol.Decoder
/-! The table that the last level names is the polynomial part of the fraction, by plain division. -/
open Finset Polynomial BlockRowFolds
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace ByteValidator.SealLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]
section
variable {I W : Type} [Fintype I] [Fintype W] {μ : ℕ} (σ : PolyMultLevels.Split B B I μ)
theorem cmp_split (g p q : B[X]) (u) : σ.cmp (aeval σ.sg g * p + q) u = g * σ.cmp p u + σ.cmp q u :=
  congrFun ((congrArg _ (by
    conv_lhs => rw [← σ.asm_cmp p, ← σ.asm_cmp q]
    simp only [PolyMultLevels.Split.asm, map_add, map_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm])).trans (σ.cmp_asm fun u => g * σ.cmp p u + σ.cmp q u)) u
theorem cmp_div {g : B[X]} (m : g.Monic) (p : B[X]) {q : B[X]} (h : q.degree < (μ * g.natDegree : ℕ)) (u) :
    σ.cmp (aeval σ.sg g * p + q) u /ₘ g = σ.cmp p u ∧ σ.cmp (aeval σ.sg g * p + q) u %ₘ g = σ.cmp q u :=
  div_modByMonic_unique _ _ m ⟨(add_comm _ _).trans (cmp_split ..).symm, (σ.cmp_deg h u).trans_eq (degree_eq_natDegree m.ne_zero).symm⟩
theorem part_div {φ : ProjQuotientTest.Vec B W} (m : φ.1.Monic) (H i) : (σ.asm fun u => (ProjQuotientTest.readPart σ H φ).getD 0 (i, u)) = φ.2 i /ₘ φ.1 %ₘ σ.sg ^ H := by
  obtain ⟨d, -, E, e⟩ := ProjQuotientTest.Delta_spec σ m
  have n : (aeval σ.sg (ProjQuotientTest.Delta σ m)).degree = (μ * (ProjQuotientTest.Delta σ m).natDegree : ℕ) := by
    rw [← comp_eq_aeval, degree_eq_natDegree (d.comp σ.monic (σ.deg.trans_ne σ.pos.ne')).ne_zero, natDegree_comp, σ.deg, mul_comm]
  have E0 : E ≠ 0 := fun z => by rw [e, z, mul_zero] at n; cases n
  rw [← σ.asm_cmp (_ %ₘ _)]
  refine congrArg _ (funext fun u => ?_)
  have a : aeval σ.sg (ProjQuotientTest.Delta σ m) * φ.2 i /ₘ φ.1 = aeval σ.sg (ProjQuotientTest.Delta σ m) * (φ.2 i /ₘ φ.1) + E * (φ.2 i %ₘ φ.1) := by
    rw [e, mul_assoc, mul_divByMonic_cancel_left _ m]; linear_combination (-E) * modByMonic_add_div (φ.2 i) φ.1
  have b := (cmp_div σ (monic_X_pow H) (φ.2 i /ₘ φ.1 /ₘ σ.sg ^ H) ((degree_modByMonic_lt (φ.2 i /ₘ φ.1) (σ.monic.pow H)).trans_eq (by
    rw [degree_eq_natDegree (σ.monic.pow H).ne_zero, σ.monic.natDegree_pow, σ.deg, natDegree_X_pow, mul_comm])) u).2
  rw [map_pow, aeval_X, add_comm, modByMonic_add_div] at b
  rw [ProjQuotientTest.readPart, dif_pos m, Option.getD_some, ProjQuotientTest.Ptil, a, (cmp_div σ d _ (by
    rw [← n, e, mul_comm, degree_mul, degree_mul]; exact WithBot.add_lt_add_right (degree_ne_bot.2 E0) (degree_modByMonic_lt _ m)) u).1, b]
end
theorem last_frac (L : Last B F) {U : B → Fin L.w → F} {m : ℕ} {S : Finset B} {φ χ : ProjQuotientTest.Vec B L.W} (hφ : ProjQuotientTest.IsFrac φ)
    (hs : L.Solves U m S χ) (e : ∀ i, χ.1 * φ.2 i = φ.1 * χ.2 i) (r : Fin L.w) :
    (∀ u, (L.pp φ r u).degree < L.H) ∧ ∃ D P : F[X], D ≠ 0 ∧ D.natDegree ≤ m ∧ P.natDegree ≤ L.d + m ∧
      (∀ x ∈ S, D.eval (algebraMap B F x) * U x r = P.eval (algebraMap B F x)) ∧
      ∑ u, (L.σ.b u : B[X]).map (algebraMap B F) * (L.pp φ r u).comp (L.σ.sg.map (algebraMap B F)) =
        P / D % L.σ.sg.map (algebraMap B F) ^ L.H := by
  obtain ⟨s1, s2, s3⟩ := hs
  have D0 := (Polynomial.map_ne_zero_iff (algebraMap B F).injective).2 s1
  have M := hφ.1.map (algebraMap B F)
  refine ⟨fun u => ?_,
    _, ∑ a, L.θ a • (χ.2 (r, a)).map (algebraMap B F), D0, natDegree_map_le.trans ((le_max_left _ _).trans s2),
    natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_smul_le _ _).trans (natDegree_map_le.trans ?_), fun x h => ?_, ?_⟩
  · rw [Last.pp, PolyMultLevels.fold, ProjQuotientTest.readPart, dif_pos hφ.1]
    refine mem_degreeLT.1 (Submodule.sum_mem _ fun a _ => ?_)
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_map_le.trans_lt ?_))
    exact (degree_modByMonic_lt _ (monic_X_pow _)).trans_eq (degree_X_pow _)
  · have := (le_sup (f := fun i => (χ.2 i).natDegree - L.d) (mem_univ (r, a))).trans ((le_max_right _ _).trans s2)
    omega
  · rw [eval_finset_sum, ← L.θ.sum_repr (U x r), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [eval_smul, eval_map_apply, eval_map_apply, ← show _ = (χ.2 (r, a)).eval x from s3 x h (r, a), map_mul, Algebra.smul_def, smul_eq_mul, ← mul_assoc, mul_comm]
    rfl
  · rw [ClaimLayer.LayerProofs.div_of_cross (P' := ∑ a, L.θ a • (φ.2 (r, a)).map (algebraMap B F)) D0 M.ne_zero (by
      simp only [mul_sum, mul_smul_comm, ← Polynomial.map_mul, e]),
      ← divByMonic_eq_div _ M, ← modByMonic_eq_mod _ ((L.σ.monic.map _).pow _), ← divByMonicHom_apply, ← modByMonicHom_apply, map_sum, map_sum]
    simp only [Last.pp, PolyMultLevels.fold, Polynomial.sum_comp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, divByMonicHom_apply, modByMonicHom_apply, ← map_divByMonic _ hφ.1, ← Polynomial.map_pow, ← map_modByMonic _ (L.σ.monic.pow _),
      ← part_div _ hφ.1, PolyMultLevels.Split.asm, Polynomial.map_sum, smul_sum]
    exact sum_congr rfl fun u _ => by rw [mul_comp, C_comp, Polynomial.map_mul, ← comp_eq_aeval, map_comp, smul_eq_C_mul, mul_left_comm]
end ByteValidator.SealLevels
