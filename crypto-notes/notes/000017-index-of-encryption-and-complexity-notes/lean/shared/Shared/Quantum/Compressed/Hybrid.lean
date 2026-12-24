import Shared.Quantum.Compressed.Stateful

/-! # From one call to a whole run

Three inductions over the queries to an oracle with a memory: the memory stays in given subspaces, the amplitude of a property of
the memory grows slowly, and a map that nearly matches the calls of two oracles nearly matches their runs. The hypotheses do
not mention the algorithm. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker

/-! ## Subspaces of the memory -/

section Subspaces
variable {R R' Q W M : Type}

/-- The vector `Ψ` of two registers lies in ℂ^R ⊗ V. -/
def MemoryIn (V : Submodule ℂ (Ket M)) (Ψ : Ket (R × M)) : Prop := ∀ r, (fun m => Ψ (r, m)) ∈ V

/-- The span of the basis vectors in `P`. -/
def basisSpan (P : M → Prop) : Submodule ℂ (Ket M) := .pi {m | ¬P m} fun _ => ⊥

theorem mem_basisSpan {P : M → Prop} {ψ : Ket M} : ψ ∈ basisSpan P ↔ ∀ m, ψ m ≠ 0 → P m :=
  forall_congr' fun _ => not_imp_comm

theorem memoryIn_basisSpan {P : M → Prop} {Ψ : Ket (R × M)} : MemoryIn (basisSpan P) Ψ ↔ ∀ z, Ψ z ≠ 0 → P z.2 := by
  simp only [MemoryIn, mem_basisSpan, Prod.forall]

theorem memoryIn_top (Ψ : Ket (R × M)) : MemoryIn ⊤ Ψ := fun _ => Submodule.mem_top

variable {V : Submodule ℂ (Ket M)}

theorem memoryIn_tensor (φ : Ket R) {σ : Ket M} (h : σ ∈ V) : MemoryIn V (tensor φ σ) := fun r => V.smul_mem (φ r) h

theorem MemoryIn.mono {V' : Submodule ℂ (Ket M)} {Ψ : Ket (R × M)} (h : MemoryIn V Ψ) (hV : V ≤ V') : MemoryIn V' Ψ :=
  fun r => hV (h r)

theorem MemoryIn.kronecker_one [Fintype R] [Fintype M] [DecidableEq M] {Ψ : Ket (R × M)} (h : MemoryIn V Ψ)
    (U : Matrix R' R ℂ) : MemoryIn V (U ⊗ₖ (1 : Op M) *ᵥ Ψ) := fun r' => by
  have : (fun m => (U ⊗ₖ (1 : Op M) *ᵥ Ψ) (r', m)) = ∑ r, U r' r • fun m => Ψ (r, m) := by
    ext m; rw [kronecker_one_mulVec, Finset.sum_apply]; rfl
  rw [this]
  exact V.sum_mem fun r _ => V.smul_mem _ (h r)

theorem memoryIn_iff_workSlice {Ψ : Ket ((Q × W) × M)} : MemoryIn V Ψ ↔ ∀ w, MemoryIn V (workSlice w Ψ) :=
  ⟨fun h w q => h (q, w), fun h r => h r.2 r.1⟩

end Subspaces

variable {Q Out : Type} [Fintype Q]

/-- After `t` calls the memory of `S` lies in the subspace `V t`. -/
structure StatefulOracle.StaysIn (S : StatefulOracle Q) (V : ℕ → Submodule ℂ (Ket S.Memory)) : Prop where
  start : S.start ∈ V 0
  call : ∀ t φ, MemoryIn (V t) φ → MemoryIn (V (t + 1)) (S.call t *ᵥ φ)

theorem StatefulOracle.staysIn_top (S : StatefulOracle Q) : S.StaysIn fun _ => ⊤ :=
  ⟨Submodule.mem_top, fun _ _ _ => memoryIn_top _⟩

namespace QueryAlgorithm
variable [DecidableEq Q] (A : QueryAlgorithm Q Out) {S S' : StatefulOracle Q} {V : ℕ → Submodule ℂ (Ket S.Memory)}

theorem memoryIn_jointState (hV : S.StaysIn V) : ∀ t, MemoryIn (V t) (A.jointState S t)
  | 0 => A.jointState_zero S ▸ memoryIn_tensor _ hV.start
  | t + 1 => by
    rw [jointState_succ]
    refine MemoryIn.kronecker_one (memoryIn_iff_workSlice.2 fun w => ?_) _
    rw [workSlice_onOuter]
    exact hV.call t _ (memoryIn_iff_workSlice.1 (memoryIn_jointState hV t) w)

/-! ## The growth of a property of the memory -/

/-- The probability that measuring the memory after `t` queries would give a value in `P`. -/
def memoryProb (S : StatefulOracle Q) (t : ℕ) (P : S.Memory → Prop) : ℝ := outcomeProb (A.jointState S t) fun z => P z.2

theorem memoryProb_nonneg (S : StatefulOracle Q) (t : ℕ) (P : S.Memory → Prop) : 0 ≤ A.memoryProb S t P :=
  outcomeProb_nonneg _ _

theorem memoryProb_le_one (hS : S.IsValid) (t : ℕ) (P : S.Memory → Prop) : A.memoryProb S t P ≤ 1 :=
  (A.jointState_isState hS t).outcomeProb_le_one _

theorem memoryProb_zero (S : StatefulOracle Q) (P : S.Memory → Prop) : A.memoryProb S 0 P = outcomeProb S.start P := by
  simpa [memoryProb, A.start_isState.normSq_eq] using outcomeProb_tensor A.start S.start (fun _ => True) P

/-- One query. If a call moves amplitude into `P'` from outside `P` only at the rate `ε`, and only from `R`, then the amplitude
of `P'` afterwards is at most that of `P` plus `ε` times that of `R`. -/
theorem sqrt_memoryProb_succ_le (hS : S.IsValid) (hV : S.StaysIn V) {P P' R : S.Memory → Prop} {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ φ : Ket (Q × S.Memory), MemoryIn (V t) φ →
      ‖proj (fun z : Q × S.Memory => P' z.2) *ᵥ S.call t *ᵥ proj (fun z : Q × S.Memory => ¬P z.2) *ᵥ φ‖₂ ≤
        ε * ‖proj (fun z : Q × S.Memory => R z.2) *ᵥ φ‖₂) :
    √(A.memoryProb S (t + 1) P') ≤ √(A.memoryProb S t P) + ε * √(A.memoryProb S t R) := by
  simp only [memoryProb]
  rw [jointState_succ, (A.step_isUnitary t).outcomeProb_snd _ P']
  simp only [sqrt_outcomeProb]
  conv_lhs => rw [← proj_mulVec_add_not (fun z => P z.2) (A.jointState S t), mulVec_add, mulVec_add]
  refine (norm₂_add_le _ _).trans (add_le_add ?_ (norm₂_le_of_workSlice hε fun w => ?_))
  · exact (norm₂_proj_mulVec_le _ _).trans ((hS.call_isUnitary t).onOuter.norm₂_mulVec _).le
  · simp only [workSlice_proj, workSlice_onOuter]
    exact h _ (memoryIn_iff_workSlice.1 (A.memoryIn_jointState hV t) w)

/-- The amplitude of a property of the memory is at most its first amplitude plus the sum of the rates. -/
theorem sqrt_memoryProb_le (hS : S.IsValid) (hV : S.StaysIn V) {P : S.Memory → Prop} {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) {q : ℕ}
    (h : ∀ t < q, ∀ φ : Ket (Q × S.Memory), MemoryIn (V t) φ →
      ‖proj (fun z : Q × S.Memory => P z.2) *ᵥ S.call t *ᵥ proj (fun z : Q × S.Memory => ¬P z.2) *ᵥ φ‖₂ ≤ ε t * ‖φ‖₂) :
    √(A.memoryProb S q P) ≤ √(outcomeProb S.start P) + ∑ t ∈ range q, ε t := by
  induction q with
  | zero => simp [memoryProb_zero]
  | succ q ih =>
    have step := A.sqrt_memoryProb_succ_le hS hV (P := P) (P' := P) (R := fun _ => True) (hε q) fun φ hφ => by
      rw [← sqrt_outcomeProb φ, outcomeProb_true, ← norm₂_eq_sqrt]; exact h q q.lt_succ_self φ hφ
    have one : A.memoryProb S q (fun _ => True) = 1 := (outcomeProb_true _).trans (A.jointState_isState hS q)
    rw [one, Real.sqrt_one] at step
    rw [sum_range_succ]
    linarith [ih fun t ht => h t (Nat.lt_succ_of_lt ht)]

/-! ## Two oracles whose calls nearly match -/

/-- The hybrid argument. If the maps `Γ t` between the memories match call `t` of the two oracles up to the error `ε t`, on the
vectors that can occur, then they match the runs up to the sum of the errors. -/
theorem norm₂_jointState_sub_le (hS : S.IsValid) (hS' : S'.IsValid) (hV : S.StaysIn V) (Γ : ℕ → Matrix S'.Memory S.Memory ℂ)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) {q : ℕ}
    (h : ∀ t < q, ∀ φ : Ket (Q × S.Memory), MemoryIn (V t) φ →
      ‖(1 : Op Q) ⊗ₖ Γ (t + 1) *ᵥ S.call t *ᵥ φ - S'.call t *ᵥ (1 : Op Q) ⊗ₖ Γ t *ᵥ φ‖₂ ≤ ε t * ‖φ‖₂) :
    ‖(1 : Op (Q × A.Work)) ⊗ₖ Γ q *ᵥ A.jointState S q - A.jointState S' q‖₂ ≤
      ‖Γ 0 *ᵥ S.start - S'.start‖₂ + ∑ t ∈ range q, ε t := by
  induction q with
  | zero =>
    rw [jointState_zero, jointState_zero, kronecker_mulVec_tensor, one_mulVec, ← tensor_sub_right]
    simp [norm₂_eq_sqrt, normSq_tensor, A.start_isState.normSq_eq]
  | succ q ih =>
    rw [jointState_succ, jointState_succ, one_kronecker_mulVec_comm, ← mulVec_sub,
      ((A.step_isUnitary q).kronecker isUnitary_one).norm₂_mulVec, sum_range_succ, ← add_assoc, add_comm _ (ε q)]
    refine (norm₂_triangle _ (onOuter (S'.call q) *ᵥ (1 : Op (Q × A.Work)) ⊗ₖ Γ q *ᵥ A.jointState S q) _).trans
      (add_le_add ?_ ?_)
    · refine (norm₂_le_of_workSlice (Ψ := A.jointState S q) (hε q) fun w => ?_).trans_eq
        (by rw [(A.jointState_isState hS q).norm₂_eq, mul_one])
      simp only [workSlice_sub, workSlice_one_kronecker, workSlice_onOuter]
      exact h q q.lt_succ_self _ (memoryIn_iff_workSlice.1 (A.memoryIn_jointState hV q) w)
    · rw [← mulVec_sub, (hS'.call_isUnitary q).onOuter.norm₂_mulVec]
      exact ih fun t ht => h t (Nat.lt_succ_of_lt ht)

/-- If a contraction on the memory takes the last state with `S` close to that with `S'`, then no output is much more likely
with `S'`. -/
theorem sqrt_probAgainst_le {Γ : Matrix S'.Memory S.Memory ℂ} (hΓ : ∀ σ, ‖Γ *ᵥ σ‖₂ ≤ ‖σ‖₂) (E : Out → Prop) :
    √(A.probAgainst S' E) ≤ √(A.probAgainst S E) +
      ‖(1 : Op (Q × A.Work)) ⊗ₖ Γ *ᵥ A.jointState S A.queries - A.jointState S' A.queries‖₂ := by
  have close := (abs_le.1 (abs_sqrt_outcomeProb_sub_le ((1 : Op (Q × A.Work)) ⊗ₖ Γ *ᵥ A.jointState S A.queries)
    (A.jointState S' A.queries) fun z => E (A.output z.1))).1
  have less : outcomeProb ((1 : Op (Q × A.Work)) ⊗ₖ Γ *ᵥ A.jointState S A.queries) (fun z => E (A.output z.1)) ≤
      A.probAgainst S E := by
    rw [probAgainst, outcomeProb_eq_sum_fst, outcomeProb_eq_sum_fst (A.jointState S _)]
    refine sum_le_sum fun r _ => ?_
    by_cases hE : E (A.output r)
    · simp only [hE, outcomeProb_true, one_kronecker_mulVec]; exact norm₂_le_norm₂.1 (hΓ _)
    · simp only [hE, outcomeProb_false, le_refl]
  have := Real.sqrt_le_sqrt less
  unfold probAgainst at *
  linarith

/-- The advantage is then at most twice the distance. -/
theorem abs_probAgainst_sub_le (hS : S.IsValid) (hS' : S'.IsValid) {Γ : Matrix S'.Memory S.Memory ℂ}
    (hΓ : ∀ σ, ‖Γ *ᵥ σ‖₂ ≤ ‖σ‖₂) (E : Out → Prop) : |A.probAgainst S' E - A.probAgainst S E| ≤
      2 * ‖(1 : Op (Q × A.Work)) ⊗ₖ Γ *ᵥ A.jointState S A.queries - A.jointState S' A.queries‖₂ := by
  have oneSide (E : Out → Prop) := A.sqrt_probAgainst_le hΓ E
  have hδ := norm₂_nonneg ((1 : Op (Q × A.Work)) ⊗ₖ Γ *ᵥ A.jointState S A.queries - A.jointState S' A.queries)
  generalize ‖(1 : Op (Q × A.Work)) ⊗ₖ Γ *ᵥ A.jointState S A.queries - A.jointState S' A.queries‖₂ = δ at *
  have key (E : Out → Prop) : A.probAgainst S' E - A.probAgainst S E ≤ 2 * δ := by
    have a1 := Real.sqrt_le_sqrt (A.probAgainst_le_one hS' E)
    have b1 := Real.sqrt_le_sqrt (A.probAgainst_le_one hS E)
    rw [Real.sqrt_one] at a1 b1
    have := mul_le_mul (sub_le_iff_le_add'.2 (oneSide E)) (add_le_add a1 b1) (by positivity) hδ
    linarith [Real.mul_self_sqrt (A.probAgainst_nonneg S' E), Real.mul_self_sqrt (A.probAgainst_nonneg S E)]
  have other := key fun o => ¬E o
  rw [A.probAgainst_not hS, A.probAgainst_not hS'] at other
  exact abs_le.2 ⟨by linarith, key E⟩

end QueryAlgorithm

end Shared.Quantum
