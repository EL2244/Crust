import NoQuantumKEM.Background.Outputs
import Shared.LinearAlgebra.Subspaces

/-!
# Few queries reach few dimensions

Over all oracles, the final states of an algorithm with no input and `q` queries span at most `(|X| |Y|) ^ q`
dimensions. The reason is that a query is a linear combination of `|X| |Y|` fixed operators, one for each point and
value.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped Kronecker

variable {K R R' : Type} {N : ℕ}

/-- The dimension of the span of the vectors `ψ k`. -/
abbrev spanDim (ψ : K → Ket R) : ℕ := (Set.range ψ).finrank ℂ

variable [Fintype R]

theorem spanDim_const_le (φ : Ket R) : spanDim (fun _ : K => φ) ≤ 1 :=
  (Set.finrank_mono Set.range_const_subset).trans ((finrank_span_le_card {φ}).trans (by simp))

theorem spanDim_comp_le (f : Ket R →ₗ[ℂ] Ket R') (ψ : K → Ket R) : spanDim (fun k => f (ψ k)) ≤ spanDim ψ := by
  rw [spanDim, Set.finrank, Set.range_comp', Submodule.span_image]
  exact Submodule.finrank_map_le _ _

theorem spanDim_mulVec_le (A : Matrix R' R ℂ) (ψ : K → Ket R) : spanDim (fun k => A *ᵥ ψ k) ≤ spanDim ψ :=
  spanDim_comp_le A.mulVecLin ψ

variable [DecidableEq R]

/-- Vectors that span few dimensions can be stored in a small register. -/
theorem exists_isometry_of_spanDim_le [Nonempty R] [NeZero N] {ψ : K → Ket R} (h : spanDim ψ ≤ N) :
    ∃ (W : Register) (V : Matrix R W ℂ) (c : K → Ket W), Fintype.card W ≤ N ∧ IsIsometry V ∧ ∀ k, ψ k = V *ᵥ c k := by
  obtain small | large := le_total (Fintype.card R) N
  · exact ⟨⟨R⟩, (1 : Op R), ψ, small, isUnitary_one, fun k => (one_mulVec _).symm⟩
  let span := Submodule.span ℂ (Set.range ψ)
  obtain ⟨f, onto⟩ : ∃ f : Ket (Fin N) →ₗ[ℂ] span, Function.Surjective f :=
    have coordinates := (Module.finBasis ℂ span).equivFun
    ⟨coordinates.symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ (Fin.castLE h),
      coordinates.symm.surjective.comp (Fin.castLE_injective h).surjective_comp_right⟩
  choose c hc using fun k => onto ⟨ψ k, Submodule.subset_span ⟨k, rfl⟩⟩
  let B := (span.subtype ∘ₗ f).toMatrix'
  obtain ⟨V, isometry, polar⟩ := exists_polar_isometry B ((Fintype.card_fin N).trans_le large)
  refine ⟨⟨Fin N⟩, V, fun k => (Bᴴ * B).sqrt *ᵥ c k, (Fintype.card_fin N).le, isometry, fun k => ?_⟩
  rw [mulVec_mulVec, ← polar, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hc, Submodule.subtype_apply]

/-- One query multiplies the dimension by at most `|X| |Y|`. -/
theorem spanDim_query_le {X Y : Register} [AddCommGroup Y] (ψ : (X → Y) → Ket ((X × Y) × R)) :
    spanDim (fun H => standardOracle H ⊗ₖ (1 : Op R) *ᵥ ψ H) ≤ Fintype.card Y * Fintype.card X * spanDim ψ := by
  let part (y : Y) (x : X) : Op ((X × Y) × R) := proj (·.1.1 = x) * standardOracle (fun _ : X => y) ⊗ₖ (1 : Op R)
  let image (j : Y × X) := (Submodule.span ℂ (Set.range ψ)).map (part j.1 j.2).mulVecLin
  have combination (H : X → Y) : standardOracle H ⊗ₖ (1 : Op R) *ᵥ ψ H = ∑ x, part (H x) x *ᵥ ψ H := by
    ext z
    simp [part, ← mulVec_mulVec, proj, mulVec_diagonal, kronecker_one_mulVec, standardOracle_mulVec]
  calc _ ≤ Module.finrank ℂ ↥(⨆ j, image j) := by
        refine Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun H => ?_))
        rw [combination]
        exact sum_mem fun x _ =>
          Submodule.mem_iSup_of_mem (H x, x) (Submodule.mem_map_of_mem (Submodule.subset_span ⟨H, rfl⟩))
    _ ≤ ∑ _ : Y × X, spanDim ψ :=
        (Submodule.finrank_iSup_le image).trans (sum_le_sum fun _ _ => Submodule.finrank_map_le _ _)
    _ = _ := by simp

variable {X Y : Register} [AddCommGroup Y] {Out : Type} [Fintype Out] (A : QueryChannel (X × Y) Unit Out)

/-- The final state of an algorithm, before anything is measured or discarded. -/
def finalState (H : X → Y) : Ket (Out × A.Discarded) := A.isometry (standardOracle H) *ᵥ ket ()

theorem isState_finalState (H : X → Y) : IsState (finalState A H) :=
  (A.isIsometry_isometry (isUnitary_standardOracle H)).isState_mulVec (isState_ket ())

theorem run_eq_finalState (H : X → Y) :
    A.run (standardOracle H) 1 = traceRight (ketbra (finalState A H) (finalState A H)) := by
  rw [QueryChannel.run, show (1 : Op Unit) = ketbra (ket ()) (ket ()) by ext; simp [ketbra_apply], conj_ketbra]
  rfl

theorem spanDim_finalState_le : spanDim (finalState A) ≤ (Fintype.card Y * Fintype.card X) ^ A.queries := by
  have after (t : ℕ) : spanDim (fun H : X → Y =>
      evolve (fun s => A.step s * standardOracle H ⊗ₖ (1 : Op A.Work)) t *ᵥ A.prepare *ᵥ ket ()) ≤
        (Fintype.card Y * Fintype.card X) ^ t := by
    induction t with
    | zero => simpa only [evolve_zero, pow_zero] using spanDim_const_le _
    | succ t ih =>
      simp only [evolve_succ, ← mulVec_mulVec, pow_succ']
      grw [spanDim_mulVec_le, spanDim_query_le, ih]
  unfold finalState
  simpa only [QueryChannel.isometry, ← mulVec_mulVec] using (spanDim_mulVec_le A.finish _).trans (after A.queries)

end NoQuantumKEM
