import QuantumSponge.Definitions.Model
import Shared.Quantum.Algorithms.Realization

/-! # Counting a party's queries

`UsesQueries` is equivalent to the shared library's `QueryImplements`, for which there are rules of composition. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
open scoped Kronecker
variable {K F In Out : Type} [Fintype F] [DecidableEq F] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  {O : K → Op F} {V : K → Matrix Out In ℂ} {n : ℕ}

/-- The operator depends on `k` only through the oracle. -/
theorem UsesQueries.eq_of_oracle_eq (h : UsesQueries O V n) {k k' : K} (same : O k = O k') : V k = V k' := by
  obtain ⟨w, enter, leave, U, -, isometry, -, run⟩ := h
  have solve (k) : V k = leaveᴴ * (leave * V k) := by rw [← Matrix.mul_assoc, isometry.conjTranspose_mul, Matrix.one_mul]
  rw [solve k, solve k', ← run, ← run, same]

variable [Fintype In]

theorem UsesQueries.queryImplements (h : UsesQueries O V n) : QueryImplements O V n := by
  obtain ⟨w, enter, leave, U, hE, hL, hU, run⟩ := h
  have round (s : ℕ) := ((QueryImplements.oracle O).kronecker_one (Fin w)).const_mul (hU s)
  exact ((QueryImplements.evolve (U := fun k s => U s * O k ⊗ₖ (1 : Op (Fin w))) round n).of_ancillas hE hL run).cast (by simp)

theorem usesQueries_of_queryImplements [Nonempty F] (h : QueryImplements O V n) : UsesQueries O V n := by
  obtain ⟨w, run⟩ := QuerySteps.exists_run (h (K × In) Prod.fst fun j => ket j.2)
  have room (T : Type) [Fintype T] [DecidableEq T] (le : Fintype.card T ≤ w + Fintype.card In + Fintype.card Out) :
      ∃ J : Matrix (F × Fin (w + Fintype.card In + Fintype.card Out)) T ℂ, IsIsometry J :=
    ⟨basisMap fun x => (Classical.arbitrary F, (Fintype.equivFin T x).castLE le), isIsometry_basisMap fun _ _ e =>
      (Fintype.equivFin T).injective (Fin.ext (congrArg (·.2.val) e :))⟩
  obtain ⟨enter, hE⟩ := room In (by omega)
  obtain ⟨leave, hL⟩ := room Out (by omega)
  obtain ⟨U₀, U, hU₀, hU, e⟩ := run _ (by rw [Fintype.card_fin]; omega) (fun j => enter *ᵥ ket j.2) (fun j => leave *ᵥ V j.1 *ᵥ ket j.2)
    (funext fun _ => funext fun _ => hE.braket_mulVec _ _) (funext fun _ => funext fun _ => hL.braket_mulVec _ _)
  exact ⟨_, U₀ * enter, leave, U, hU₀.mul hE, hL, hU, fun k => ext_ket fun i => by simpa only [← mulVec_mulVec] using e (k, i)⟩

/-- A query that may be left unused can also be used. -/
theorem queryImplements_either_one (O : K → Op F) : QueryImplements (fun k => either (1 : Op Unit) (O k)) O 1 :=
  have inr : IsIsometry (basisMap (Sum.inr : F → Unit ⊕ F)) := isIsometry_basisMap Sum.inr_injective
  (QueryImplements.oracle _).of_ancillas inr inr fun k => by
    ext (_ | _) _ <;> simp [Matrix.mul_apply, basisMap_apply, either]

omit [DecidableEq Out] in
theorem queryImplements_unused (O : K → Op F) {U : Matrix Out In ℂ} (hU : IsIsometry U) (n : ℕ) :
    QueryImplements (fun k => either (1 : Op Unit) (O k)) (fun _ => U) n :=
  (QueryImplements.const hU).mono_of_idle (isState_ket (Sum.inl ()))
    (fun k => by rw [mulVec_ket]; funext x; cases x <;> simp [either, ket_def]) n.zero_le

/-- It is enough to implement the operator after each outcome of a measurement. -/
theorem queryImplements_of_measurement {I T : Type} [Fintype I] [Fintype T] {V' : K → I → Op T}
    (h : ∀ i, QueryImplements O (fun k => V' k i) n) (A : I → Matrix T In ℂ) (B : I → Matrix T Out ℂ)
    (hA : ∀ ψ, ∑ i, normSq (A i *ᵥ ψ) = normSq ψ) (hB : ∀ ψ, ∑ i, normSq (B i *ᵥ ψ) = normSq ψ)
    (commutes : ∀ k i, B i * V k = V' k i * A i) : QueryImplements O V n := by
  classical
  refine (QueryImplements.controlled h).of_ancillas (A := of fun x => A x.1 x.2) (B := of fun x => B x.1 x.2)
    (isIsometry_of_normSq fun ψ => (normSq_eq_sum_fst _).trans (hA ψ))
    (isIsometry_of_normSq fun ψ => (normSq_eq_sum_fst _).trans (hB ψ)) fun k => ?_
  ext x j
  exact (controlled_mulVec (V' k) (fun x => A x.1 x.2 j) x).trans (congrFun (congrFun (commutes k x.1) x.2) j).symm

end QuantumSponge
