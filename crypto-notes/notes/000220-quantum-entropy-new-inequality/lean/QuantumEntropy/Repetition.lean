import QuantumEntropy.Typical
import QuantumEntropy.Systems.Entropy
import Shared.Quantum.Entropy.Typical

/-!
# Many repetitions of a state have typical projectors

This is the law of large numbers, in Schumacher's form.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]

/-- `N` repetitions of `Ω`. Each system is replaced by its `N`-th tensor power. -/
def repeated (Ω : Ket (Config d)) (N : ℕ) : Ket (Config fun a => Fin N → d a) := fun z => ∏ n, Ω fun a => z a n

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {f : Config d → A} {g : Config d → B} {J : Finset α}

theorem Reads.repeated (hf : Reads f J) (N : ℕ) : Reads (fun (z : Config fun a => Fin N → d a) n => f fun a => z a n) J where
  eq_iff x y := by
    simp only [funext_iff, hf.eq_iff]
    exact ⟨fun h a ha n => h n a ha, fun h n a ha => h a ha n⟩
  surjective p := by
    choose s hs using hf.surjective
    exact ⟨fun a n => s (p n) a, funext fun n => hs (p n)⟩

theorem repeated_ofMatrix (M : Matrix A B ℂ) (N : ℕ) : repeated (ofMatrix f g M) N =
    ofMatrix (d := fun a => Fin N → d a) (fun z n => f fun a => z a n) (fun z n => g fun a => z a n) (tensorPi fun _ => M) := rfl

/-- A spectral projector of the marginal is typical if it has nearly all the weight. -/
theorem IsCut.isTypical (h : IsCut J f g) {M : Matrix A B ℂ} (density : IsDensity (M * Mᴴ)) {k δ e : ℝ} (he : 0 ≤ e)
    (weight : 1 - e ^ 2 ≤ expectation (spectralWindow (M * Mᴴ) (2 ^ (-(k + δ))) (2 ^ (-(k - δ)))) (M * Mᴴ)) :
    IsTypical (ofMatrix f g M) J (lift f g (spectralWindow (M * Mᴴ) (2 ^ (-(k + δ))) (2 ^ (-(k - δ))))) k δ e := by
  have projection := h.isProjection_lift (isProjection_spectralWindow density.isHermitian (2 ^ (-(k + δ))) (2 ^ (-(k - δ))))
  have diag := density.isHermitian.isDiagonalization
  have window : (spectralWindow (M * Mᴴ) (2 ^ (-(k + δ))) (2 ^ (-(k - δ)))).IsDiagonalization _ _ := diag.cfc _
  generalize spectralWindow (M * Mᴴ) _ _ = P at *
  have conj : lift f g P * reduced (ofMatrix f g M) J * (lift f g P)ᴴ = lift f g (P * (M * Mᴴ) * P) := by
    rw [projection.isHermitian.eq, h.reduced_eq, h.lift_mul, h.lift_mul]
  refine ⟨h.actsOn_lift P, projection, le_of_sq_le_sq ?_ he, ?_, ?_, ?_⟩
  · have total := normSq_projection_add projection (ofMatrix f g M)
    rw [normSq_projection_mulVec projection, ((h.isState_iff M).2 density).normSq_eq, ← norm₂_sq, norm₂_sub_comm] at total
    rw [expectation, ← Matrix.mul_assoc, trace_mul_comm, ← h.braket_ofMatrix, ← h.lift_mulVec] at weight
    linarith
  · rw [conj, h.reduced_eq]
    refine lift_mono ((((window.mul diag).mul window).le_iff diag).2 fun i => ?_)
    split_ifs <;> simp [density.eigenvalues_nonneg i]
  · rw [conj, ← h.lift_one, ← lift_smul]
    refine lift_mono (((window.mul diag).mul window).le_smul_one_iff.2 fun i => ?_)
    split_ifs with typical
    · linarith [typical.2]
    · linarith [two_rpow_pos (-(k - δ))]
  · rw [projection.isHermitian.eq, projection.mul_self, h.reduced_eq, ← lift_smul]
    refine lift_mono ((window.le_iff (diag.smul _)).2 fun i => ?_)
    split_ifs with typical
    · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left typical.1 (two_rpow_pos _).le)
      rw [two_rpow_mul, add_neg_cancel, Real.rpow_zero]
    · exact mul_nonneg (two_rpow_pos _).le (density.eigenvalues_nonneg i)

/-- Enough repetitions have typical projectors, of any width per repetition and with any error. -/
theorem eventually_hasTypicalProjectors {Ω : Ket (Config d)} (unit : IsState Ω) {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) :
    ∀ᶠ N : ℕ in Filter.atTop, HasTypicalProjectors (repeated Ω N) (fun J => N * pureEntropy Ω J) (N * δ) e := by
  suffices ∀ J, ∀ᶠ N : ℕ in Filter.atTop,
      IsState (repeated Ω N) ∧ ∃ P, IsTypical (repeated Ω N) J P (N * pureEntropy Ω J) (N * δ) e from
    (Filter.eventually_all.2 this).mono fun N all => ⟨(all ∅).1, fun J => (all J).2⟩
  intro J
  obtain ⟨A, _, _, f, hf⟩ := exists_reads d J
  obtain ⟨B, _, _, g, hg⟩ := exists_reads d Jᶜ
  have h := IsCut.mk hf hg
  obtain ⟨M, rfl⟩ := h.exists_matrix Ω
  have density := (h.isState_iff M).1 unit
  filter_upwards [(tendsto_expectation_typicalProjector density hδ).eventually
    (lt_mem_nhds (sub_lt_self 1 (pow_pos he 2)))] with N weight
  have cut := IsCut.mk (hf.repeated N) (hg.repeated N)
  have gram : tensorPi (fun _ : Fin N => M) * (tensorPi fun _ : Fin N => M)ᴴ = tensorPi fun _ => M * Mᴴ := by
    rw [conjTranspose_tensorPi, tensorPi_mul]
  have many : IsDensity (tensorPi (fun _ : Fin N => M) * (tensorPi fun _ : Fin N => M)ᴴ) := by
    have diag := isDiagonalization_tensorPi_mass fun _ : Fin N => density
    rw [gram]
    exact ⟨diag.posSemidef_iff.2 (Law.mass_nonneg _), by rw [diag.trace_eq, ← RCLike.ofReal_sum, Law.sum_mass, RCLike.ofReal_one]⟩
  rw [h.pureEntropy_eq, repeated_ofMatrix]
  refine ⟨(cut.isState_iff _).2 many, _, cut.isTypical many he.le ?_⟩
  rw [gram, ← mul_add, ← mul_sub, ← typicalProjector]
  exact weight.le

end QuantumEntropy
