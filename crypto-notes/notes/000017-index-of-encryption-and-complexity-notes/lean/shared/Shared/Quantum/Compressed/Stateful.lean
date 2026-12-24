import Shared.Quantum.Queries.Basic

/-! # Oracles with a memory

The oracle does not touch the workspace of the algorithm, and the algorithm does not touch the memory of the oracle. So a fact
about one call holds for the whole run, and an isometry on the memory cannot be noticed. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker

/-! ## Fixing the workspace -/

section Slices
variable {Q W M M' : Type}

/-- The part of a joint state in which the workspace holds `w`. -/
def workSlice (w : W) (Ψ : Ket ((Q × W) × M)) : Ket (Q × M) := fun p => Ψ ((p.1, w), p.2)

theorem workSlice_ext {Φ Ψ : Ket ((Q × W) × M)} (h : ∀ w, workSlice w Φ = workSlice w Ψ) : Φ = Ψ :=
  funext fun z => congrFun (h z.1.2) (z.1.1, z.2)

theorem workSlice_sub (w : W) (Φ Ψ : Ket ((Q × W) × M)) : workSlice w (Φ - Ψ) = workSlice w Φ - workSlice w Ψ := rfl

theorem conjTranspose_onOuter [DecidableEq W] (O : Op (Q × M)) : (onOuter (W := W) O)ᴴ = onOuter Oᴴ := by
  ext a b
  by_cases h : a.1.2 = b.1.2
  · simp [onOuter, h]
  · simp [onOuter, h, Ne.symm h]

variable [Fintype Q] [Fintype W] [Fintype M]

theorem normSq_eq_sum_workSlice (Ψ : Ket ((Q × W) × M)) : normSq Ψ = ∑ w, normSq (workSlice w Ψ) := by
  simp only [normSq, workSlice, Fintype.sum_prod_type]; exact sum_comm

/-- A bound that holds for each value of the workspace holds for the joint state. -/
theorem norm₂_le_of_workSlice [Fintype M'] {Φ : Ket ((Q × W) × M')} {Ψ : Ket ((Q × W) × M)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ w, ‖workSlice w Φ‖₂ ≤ ε * ‖workSlice w Ψ‖₂) : ‖Φ‖₂ ≤ ε * ‖Ψ‖₂ := by
  rw [← Real.sqrt_sq hε]
  apply norm₂_le_sqrt_mul
  rw [normSq_eq_sum_workSlice, normSq_eq_sum_workSlice, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← norm₂_sq, ← norm₂_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm₂_nonneg _) (h w) 2

variable [DecidableEq W]

theorem workSlice_onOuter (w : W) (O : Op (Q × M)) (Ψ : Ket ((Q × W) × M)) :
    workSlice w (onOuter O *ᵥ Ψ) = O *ᵥ workSlice w Ψ := by
  ext p
  simp only [workSlice, mulVec, dotProduct, onOuter, of_apply, Fintype.sum_prod_type]
  exact sum_congr rfl fun q _ => by rw [sum_comm]; simp

variable [DecidableEq Q]

theorem workSlice_one_kronecker (w : W) (Γ : Matrix M' M ℂ) (Ψ : Ket ((Q × W) × M)) :
    workSlice w ((1 : Op (Q × W)) ⊗ₖ Γ *ᵥ Ψ) = (1 : Op Q) ⊗ₖ Γ *ᵥ workSlice w Ψ :=
  funext fun p => (one_kronecker_mulVec Γ Ψ _).trans (one_kronecker_mulVec Γ (workSlice w Ψ) p).symm

variable [DecidableEq M]

theorem workSlice_proj (w : W) (E : (Q × W) × M → Prop) (Ψ : Ket ((Q × W) × M)) :
    workSlice w (proj E *ᵥ Ψ) = proj (fun p : Q × M => E ((p.1, w), p.2)) *ᵥ workSlice w Ψ := by
  classical
  exact funext fun p => (proj_mulVec E Ψ _).trans (proj_mulVec (fun p : Q × M => E ((p.1, w), p.2)) (workSlice w Ψ) p).symm

theorem onOuter_mul (O O' : Op (Q × M)) : onOuter (W := W) (O * O') = onOuter O * onOuter O' :=
  ext_ket fun _ => workSlice_ext fun _ => by simp only [← mulVec_mulVec, workSlice_onOuter]

@[simp] theorem onOuter_one : onOuter (W := W) (1 : Op (Q × M)) = 1 :=
  ext_ket fun _ => workSlice_ext fun _ => by simp only [one_mulVec, workSlice_onOuter]

theorem IsIsometry.onOuter {O : Op (Q × M)} (h : IsIsometry O) : IsUnitary (onOuter (W := W) O) :=
  isIsometry_of_normSq fun Ψ => by
    rw [normSq_eq_sum_workSlice, normSq_eq_sum_workSlice Ψ]; simp only [workSlice_onOuter, h.normSq_mulVec]

end Slices

/-! ## No signalling -/

section NoSignalling
variable {R R' M M' : Type} [Fintype R] [DecidableEq R] [Fintype M] [DecidableEq M]

/-- An isometry on the second register does not affect a measurement of the first. -/
theorem IsIsometry.outcomeProb_fst [Fintype M'] {Γ : Matrix M' M ℂ} (h : IsIsometry Γ) (Ψ : Ket (R × M)) (E : R → Prop) :
    outcomeProb ((1 : Op R) ⊗ₖ Γ *ᵥ Ψ) (fun z => E z.1) = outcomeProb Ψ fun z => E z.1 := by
  rw [outcomeProb_eq_sum_fst, outcomeProb_eq_sum_fst]
  refine sum_congr rfl fun r _ => ?_
  by_cases hE : E r
  · simp only [hE, outcomeProb_true, one_kronecker_mulVec]; exact h.normSq_mulVec _
  · simp only [hE, outcomeProb_false]

/-- An isometry on the first register does not affect a measurement of the second. -/
theorem IsIsometry.outcomeProb_snd [Fintype R'] {U : Matrix R' R ℂ} (h : IsIsometry U) (Ψ : Ket (R × M)) (E : M → Prop) :
    outcomeProb (U ⊗ₖ (1 : Op M) *ᵥ Ψ) (fun z => E z.2) = outcomeProb Ψ fun z => E z.2 := by
  rw [outcomeProb_eq_sum_snd, outcomeProb_eq_sum_snd]
  refine sum_congr rfl fun m _ => ?_
  by_cases hE : E m
  · simp only [hE, outcomeProb_true, kronecker_one_mulVec]; exact h.normSq_mulVec _
  · simp only [hE, outcomeProb_false]

/-- Operators on different registers commute. -/
theorem one_kronecker_mulVec_comm [Fintype M'] [DecidableEq M'] (U : Op R) (Γ : Matrix M' M ℂ) (Ψ : Ket (R × M)) :
    (1 : Op R) ⊗ₖ Γ *ᵥ U ⊗ₖ (1 : Op M) *ᵥ Ψ = U ⊗ₖ (1 : Op M') *ᵥ (1 : Op R) ⊗ₖ Γ *ᵥ Ψ := by
  simp only [mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end NoSignalling

/-! ## Simulators are valid oracles -/

variable {Q F Out : Type} [Fintype Q] [DecidableEq Q] [Fintype F] [DecidableEq F]

theorem Simulator.isValid_withOracle (S : Simulator Q F) {O : Op F} (hO : IsUnitary O) : (S.withOracle O).IsValid :=
  ⟨S.start_isState, fun _ => IsIsometry.mul (isUnitary_evolve (fun s =>
    (S.step_isUnitary (s + 1)).mul (isUnitary_one.kronecker (hO.kronecker isUnitary_one))) _) (S.step_isUnitary 0)⟩

theorem StatefulOracle.IsValid.beside {S : StatefulOracle Q} (h : S.IsValid) {O : Op F} (hO : IsUnitary O) :
    (S.beside O).IsValid := by
  refine ⟨h.start_isState, fun t => ?_⟩
  have := ((h.call_isUnitary t).either (hO.kronecker (isUnitary_one (ι := S.Memory)))).conjTranspose_mul
  show (Matrix.submatrix _ _ _)ᴴ * Matrix.submatrix _ _ _ = 1
  rw [conjTranspose_submatrix, submatrix_mul_equiv, this, submatrix_one_equiv]

/-! ## The joint state -/

namespace QueryAlgorithm
variable (A : QueryAlgorithm Q Out) {S S' : StatefulOracle Q}

@[simp] theorem jointState_zero (S : StatefulOracle Q) : A.jointState S 0 = tensor A.start S.start := one_mulVec _

theorem jointState_succ (S : StatefulOracle Q) (t : ℕ) :
    A.jointState S (t + 1) = A.step t ⊗ₖ (1 : Op S.Memory) *ᵥ onOuter (S.call t) *ᵥ A.jointState S t := by
  simp only [jointState, evolve_succ, mulVec_mulVec, Matrix.mul_assoc]

theorem jointState_isState (hS : S.IsValid) (t : ℕ) : IsState (A.jointState S t) :=
  (isUnitary_evolve (fun s => ((A.step_isUnitary s).kronecker isUnitary_one).mul (hS.call_isUnitary s).onOuter)
    t).isState_mulVec (A.start_isState.tensor hS.start_isState)

theorem probAgainst_nonneg (S : StatefulOracle Q) (E : Out → Prop) : 0 ≤ A.probAgainst S E := outcomeProb_nonneg _ _

theorem probAgainst_le_one (hS : S.IsValid) (E : Out → Prop) : A.probAgainst S E ≤ 1 :=
  (A.jointState_isState hS _).outcomeProb_le_one _

theorem probAgainst_not (hS : S.IsValid) (E : Out → Prop) : A.probAgainst S (fun o => ¬E o) = 1 - A.probAgainst S E :=
  (A.jointState_isState hS _).outcomeProb_not _

theorem probAgainst_mono (S : StatefulOracle Q) {E E' : Out → Prop} (h : ∀ o, E o → E' o) :
    A.probAgainst S E ≤ A.probAgainst S E' := outcomeProb_mono _ fun _ => h _

/-- An oracle that ignores its memory is an ordinary oracle. -/
theorem probAgainst_of_stateless {O : Op Q} (start : IsState S.start) (call : ∀ t, S.call t = O ⊗ₖ (1 : Op S.Memory))
    (E : Out → Prop) : A.probAgainst S E = A.prob O E := by
  have outer : onOuter (O ⊗ₖ (1 : Op S.Memory)) = (O ⊗ₖ (1 : Op A.Work)) ⊗ₖ (1 : Op S.Memory) := by
    ext a b
    by_cases h : a.1.2 = b.1.2 <;> simp [onOuter, one_apply, h]
  have joint (t : ℕ) : A.jointState S t = tensor (A.state O t) S.start := by
    induction t with
    | zero => simp
    | succ t ih => simp only [jointState_succ, state_succ, ih, call, outer, kronecker_mulVec_tensor, one_mulVec]
  simpa [probAgainst, prob, joint, start.normSq_eq] using
    outcomeProb_tensor (A.state O A.queries) S.start (fun z => E (A.output z)) fun _ => True

/-- A map between the memories of two oracles that matches their first states and their calls matches the runs. -/
theorem jointState_of_intertwines {Γ : Matrix S'.Memory S.Memory ℂ} (start : Γ *ᵥ S.start = S'.start)
    (call : ∀ t, (1 : Op Q) ⊗ₖ Γ * S.call t = S'.call t * (1 : Op Q) ⊗ₖ Γ) (t : ℕ) :
    A.jointState S' t = (1 : Op (Q × A.Work)) ⊗ₖ Γ *ᵥ A.jointState S t := by
  induction t with
  | zero => rw [jointState_zero, jointState_zero, kronecker_mulVec_tensor, one_mulVec, start]
  | succ t ih =>
    rw [jointState_succ, jointState_succ, one_kronecker_mulVec_comm, ih]
    refine congrArg _ (workSlice_ext fun w => ?_)
    rw [workSlice_onOuter, workSlice_one_kronecker, workSlice_one_kronecker, workSlice_onOuter, mulVec_mulVec,
      mulVec_mulVec, call]

/-- If that map is an isometry, then the two oracles cannot be told apart. -/
theorem probAgainst_of_intertwines {Γ : Matrix S'.Memory S.Memory ℂ} (hΓ : IsIsometry Γ) (start : Γ *ᵥ S.start = S'.start)
    (call : ∀ t, (1 : Op Q) ⊗ₖ Γ * S.call t = S'.call t * (1 : Op Q) ⊗ₖ Γ) (E : Out → Prop) :
    A.probAgainst S' E = A.probAgainst S E := by
  rw [probAgainst, A.jointState_of_intertwines start call]
  exact hΓ.outcomeProb_fst _ fun z => E (A.output z)

end QueryAlgorithm

end Shared.Quantum
