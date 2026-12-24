import Shared.Quantum.Programs.Rules
import Shared.Quantum.Programs.Wiring
import Shared.Quantum.Programs.Assertion
import Shared.LinearAlgebra.OperatorNormBounds

/-! # Programs, and a Hoare logic with errors

A program is a circuit that may leave junk beside its output. `p.Sends H ε P Q` says that, with the oracle `H`, the program
takes every state that satisfies `P` to within distance `ε` of a state that satisfies `Q`. So a test of `Q` then fails with
probability at most `ε²`. When programs are composed, their costs add and so do their errors. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Assertion
open scoped Kronecker
variable [Model] {α β γ J K : Type} [Register α] [Register β] [Register γ] [Register J] [Register K]

/-- A circuit with input `α`, output `β` and some junk. -/
structure Program (α β : Type) [Register α] [Register β] : Type 1 where
  Junk : Type
  [register : Register Junk]
  op : Oracle → Matrix (β × Junk) α ℂ
  cost : ℝ
  runs : Runs cost op

attribute [instance] Program.register

namespace Program
variable {p : Program α β} {q : Program β γ} {H : Oracle} {c ε ε' : ℝ} {P P' : Assertion α} {Q Q' : Assertion β}

/-- The part of the result that satisfies `Q`. -/
def part (p : Program α β) (H : Oracle) (Q : Assertion β) : Matrix (β × p.Junk) α ℂ := (Q.op ⊗ₖ (1 : Op p.Junk)) * p.op H

/-- From `P` the program reaches `Q`, up to an error of length `ε`. -/
def Sends (p : Program α β) (H : Oracle) (ε : ℝ) (P : Assertion α) (Q : Assertion β) : Prop :=
  (p.part H Q.not * P.op).opNorm ≤ ε

theorem cost_nonneg (p : Program α β) : 0 ≤ p.cost := p.runs.nonneg

theorem part_not (p : Program α β) (H : Oracle) (Q : Assertion β) : p.part H Q.not = p.op H - p.part H Q := by
  rw [eq_sub_iff_add_eq, part, part, ← Matrix.add_mul, ← add_kronecker, Assertion.not, sub_add_cancel, one_kronecker_one,
    Matrix.one_mul]

theorem opNorm_op_le (p : Program α β) (H : Oracle) : (p.op H).opNorm ≤ 1 :=
  opNorm_le_one_iff.2 fun ψ => ((p.runs.isIsometry H).norm₂_mulVec ψ).le

theorem opNorm_part_le (p : Program α β) (H : Oracle) (Q : Assertion β) : (p.part H Q).opNorm ≤ 1 :=
  opNorm_mul_le_one ((opNorm_kronecker_one_le _).trans Q.isProjection.opNorm_le_one) (p.opNorm_op_le H)

theorem normSq_part_among (p : Program α β) (H : Oracle) (E : β → Prop) (ψ : Ket α) :
    normSq (p.part H (among E) *ᵥ ψ) = outcomeProb (p.op H *ᵥ ψ) fun y => E y.1 := by
  have := congrArg Assertion.op (among_and E fun _ : p.Junk => True)
  simp only [among_true, and_true] at this
  rw [outcomeProb_eq_normSq, part, ← mulVec_mulVec]
  exact congrArg (fun M => normSq (M *ᵥ _)) this

theorem Sends.nonneg (h : p.Sends H ε P Q) : 0 ≤ ε := (opNorm_nonneg _).trans h

theorem Sends.norm_le (h : p.Sends H ε P Q) {ψ : Ket α} (hψ : P.Holds ψ) : ‖p.part H Q.not *ᵥ ψ‖₂ ≤ ε * ‖ψ‖₂ := by
  have := (opNorm_le_iff h.nonneg).1 h ψ
  rwa [← mulVec_mulVec, hψ] at this

theorem Sends.of_norm_le (hε : 0 ≤ ε) (h : ∀ ψ, P.Holds ψ → ‖p.part H Q.not *ᵥ ψ‖₂ ≤ ε * ‖ψ‖₂) : p.Sends H ε P Q :=
  opNorm_le_bound hε fun ψ => by
    rw [← mulVec_mulVec]
    exact (h _ (P.holds_op ψ)).trans (mul_le_mul_of_nonneg_left (norm₂_projection_mulVec_le P.isProjection ψ) hε)

theorem Sends.of_state {φ : Ket α} (hε : 0 ≤ ε) (h : ‖p.part H Q.not *ᵥ φ‖₂ ≤ ε * ‖φ‖₂) : p.Sends H ε (state φ) Q :=
  .of_norm_le hε fun ψ hψ => by
    obtain ⟨z, rfl⟩ := holds_state.1 hψ
    rw [mulVec_smul, norm₂_smul, norm₂_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg z)

theorem Sends.outcomeProb_le {φ : Ket α} {b : β} (h : p.Sends H ε (state φ) (value b)) (unit : IsState φ) :
    outcomeProb (p.op H *ᵥ φ) (fun y => ¬y.1 = b) ≤ ε ^ 2 := by
  have := h.norm_le (holds_state_self φ)
  rw [unit.norm₂_eq, mul_one, value, not_among] at this
  rw [← normSq_part_among p H (¬· = b), ← norm₂_sq]
  exact pow_le_pow_left₀ (norm₂_nonneg _) this 2

theorem sends_one (p : Program α β) : p.Sends H 1 P Q := opNorm_mul_le_one (p.opNorm_part_le H _) P.isProjection.opNorm_le_one

theorem sends_anything (p : Program α β) (H : Oracle) (P : Assertion α) : p.Sends H 0 P anything := by
  simp [Sends, part, Assertion.not, anything]

theorem Sends.weaken (h : p.Sends H ε P Q) (error : ε ≤ ε') : p.Sends H ε' P Q := le_trans h error

theorem Sends.pre (h : p.Sends H ε P Q) (hP : P' ≤ P) : p.Sends H ε P' Q :=
  .of_norm_le h.nonneg fun ψ hψ => h.norm_le (le_iff.1 hP ψ hψ)

theorem Sends.post (h : p.Sends H ε P Q) (hQ : Q ≤ Q') : p.Sends H ε P Q' := by
  have : p.part H Q'.not = (Q'.not.op ⊗ₖ (1 : Op p.Junk)) * p.part H Q.not := by
    rw [part, part, ← Matrix.mul_assoc, ← mul_kronecker_mul]
    simp [Assertion.not, mul_sub, sub_mul, show Q'.op * Q.op = Q.op from hQ]
  rw [Sends, this, Matrix.mul_assoc]
  exact (opNorm_mul_le_right ((opNorm_kronecker_one_le _).trans Q'.not.isProjection.opNorm_le_one) _).trans h

/-! ## Building programs -/

/-- Declares a part of the result of a circuit to be the output. -/
def withOutput {V : Oracle → Matrix K α ℂ} (h : Runs c V) (e : β × J ≃ K) (he : IsWiring e) : Program α β :=
  ⟨J, _, c, h.rewire he .refl⟩

theorem withOutput_mulVec {V : Oracle → Matrix K α ℂ} (h : Runs c V) (e : β × J ≃ K) (he : IsWiring e) (ψ : Ket α) (y : β × (withOutput h e he).Junk) :
    ((withOutput h e he).op H *ᵥ ψ) y = (V H *ᵥ ψ) (e y) := rfl

theorem sends_withOutput {V : Oracle → Matrix K α ℂ} {h : Runs c V} {e : β × J ≃ K} {he : IsWiring e} (N : Op K)
    (hN : ∀ x y, N (e x) (e y) = if x.2 = y.2 then Q.op x.1 y.1 else 0) (hε : (V H * P.op - N * (V H * P.op)).opNorm ≤ ε) :
    (withOutput h e he).Sends H ε P Q := by
  have hN : Q.op ⊗ₖ (1 : Op J) = N.submatrix e e := by ext x y; simp [hN, one_apply]
  rw [← opNorm_submatrix_equiv _ e (.refl α), ← Matrix.mul_assoc, ← Matrix.sub_mul] at hε
  rw [Sends, part_not]
  change (((V H).submatrix e (Equiv.refl α) - Q.op ⊗ₖ (1 : Op J) * (V H).submatrix e (Equiv.refl α)) * P.op).opNorm ≤ ε
  rw [hN, submatrix_mul_equiv]
  exact hε

/-- A circuit that leaves no junk. -/
def of {V : Oracle → Matrix β α ℂ} (h : Runs c V) : Program α β := withOutput h _ IsWiring.withUnit.symm

theorem sends_of {V : Oracle → Matrix β α ℂ} (h : Runs c V) (hV : ∀ ψ, P.Holds ψ → Q.Holds (V H *ᵥ ψ)) :
    (of h).Sends H 0 P Q :=
  sends_withOutput Q.op (by simp) <| le_of_eq <| opNorm_eq_zero.2 <| sub_eq_zero.2 <| ext_ket fun a => by
    simp only [← mulVec_mulVec]
    exact (hV _ (P.holds_op _)).symm

theorem sends_of_state {V : Oracle → Matrix β α ℂ} (h : Runs c V) {φ : Ket α} {ψ : Ket β} (hV : V H *ᵥ φ = ψ) :
    (of h).Sends H 0 (state φ) (state ψ) :=
  sends_of h fun _ hχ => by obtain ⟨z, rfl⟩ := holds_state.1 hχ; exact holds_state.2 ⟨z, by rw [mulVec_smul, hV]⟩

/-- Regroups the registers. -/
def wire {e : α ≃ β} (he : IsWiring e) : Program α β := of he.runs

theorem sends_equiv {e : α ≃ β} (h : Runs c fun _ => basisMap e) (hQ : ∀ x y, Q.op (e x) (e y) = P.op x y) :
    (of h).Sends H 0 P Q :=
  sends_of _ fun ψ hψ => funext fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [basisMap_equiv_mulVec, Function.comp, e.symm_apply_apply, ← congrFun hψ x]
    exact (Fintype.sum_equiv e _ _ fun y => by simp [hQ]).symm

theorem sends_wire {e : α ≃ β} (he : IsWiring e) (h : ∀ x y, Q.op (e x) (e y) = P.op x y) : (wire he).Sends H 0 P Q :=
  sends_equiv _ h

/-- Runs `p` and then `q`. -/
def andThen (p : Program α β) (q : Program β γ) : Program α γ :=
  withOutput (p.runs.andThen (q.runs.kronecker runs_one)) _ IsWiring.assoc.symm

/-- **Errors add.** -/
theorem Sends.andThen {R : Assertion γ} (h : p.Sends H ε P Q) (h' : q.Sends H ε' Q R) :
    (p.andThen q).Sends H (ε + ε') P R := by
  refine sends_withOutput ((R.op ⊗ₖ (1 : Op q.Junk)) ⊗ₖ (1 : Op p.Junk)) (fun x y => ?_) ?_
  · by_cases h₁ : x.2.1 = y.2.1 <;> simp [one_apply, Prod.ext_iff, h₁]
  calc _ = ((q.part H R.not ⊗ₖ (1 : Op p.Junk)) * (p.part H Q.not * P.op) +
          ((q.part H R.not * Q.op) ⊗ₖ (1 : Op p.Junk)) * (p.op H * P.op)).opNorm := by
        have e {m n l : Type} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
            (A * B) ⊗ₖ (1 : Op p.Junk) = A ⊗ₖ (1 : Op p.Junk) * B ⊗ₖ (1 : Op p.Junk) := by
          rw [← mul_kronecker_mul, Matrix.one_mul]
        have : q.part H R.not ⊗ₖ (1 : Op p.Junk) = q.op H ⊗ₖ (1 : Op p.Junk) - q.part H R ⊗ₖ (1 : Op p.Junk) := by
          rw [eq_sub_iff_add_eq, ← add_kronecker, part_not, sub_add_cancel]
        rw [e, this, part_not, part, part, e]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        congr 1; abel
    _ ≤ ε + ε' := (opNorm_add_le _ _).trans <| add_le_add
        ((opNorm_mul_le_right ((opNorm_kronecker_one_le _).trans (q.opNorm_part_le H _)) _).trans h)
        ((opNorm_mul_le_left _ (opNorm_mul_le_one (p.opNorm_op_le H) P.isProjection.opNorm_le_one)).trans
          ((opNorm_kronecker_one_le _).trans h'))

/-- Runs `p` beside a register that it leaves alone. -/
def frame (p : Program α β) (γ : Type) [Register γ] : Program (α × γ) (β × γ) :=
  withOutput (p.runs.kronecker runs_one) _ (IsWiring.assoc.trans ((IsWiring.refl.prod .comm).trans IsWiring.assoc.symm))

theorem Sends.frame (h : p.Sends H ε P Q) (F : Assertion γ) : (p.frame γ).Sends H ε (P ⊠ F) (Q ⊠ F) := by
  refine sends_withOutput ((Q.op ⊗ₖ (1 : Op p.Junk)) ⊗ₖ F.op) (fun x y => by simp [one_apply, Assertion.and]) ?_
  calc _ = ((p.part H Q.not * P.op) ⊗ₖ F.op).opNorm := by
        congr 1
        simp only [Assertion.and, ← mul_kronecker_mul, Matrix.one_mul, F.isProjection.mul_self]
        rw [sub_eq_iff_eq_add, ← add_kronecker, part_not, Matrix.sub_mul, part, Matrix.mul_assoc, sub_add_cancel]
    _ ≤ ε := by
        rw [opNorm_kronecker]
        exact (mul_le_of_le_one_right (opNorm_nonneg _) F.isProjection.opNorm_le_one).trans h

/-- Discards the second register. -/
def fst : Program (α × β) α := withOutput runs_one _ IsWiring.refl

theorem sends_fst (P : Assertion α) (Q : Assertion β) : fst.Sends H 0 (P ⊠ Q) P :=
  sends_withOutput (P.op ⊗ₖ (1 : Op β)) (by simp [one_apply]) (by
    simp [Assertion.and, ← mul_kronecker_mul, P.isProjection.mul_self])

/-- If the junk is kept, the result is a pure state. The error appears when the junk is discarded. -/
theorem Sends.discard {φ : Ket α} (h : p.Sends H ε (state φ) Q) : fst.Sends H ε (state (p.op H *ᵥ φ)) Q := by
  refine .of_state h.nonneg ?_
  have := h.norm_le (holds_state_self φ)
  rw [(p.runs.isIsometry H).norm₂_mulVec]
  change ‖(Q.not.op ⊗ₖ (1 : Op p.Junk) * (1 : Op (β × p.Junk))) *ᵥ _‖₂ ≤ _
  rwa [Matrix.mul_one, mulVec_mulVec]

@[simp] theorem cost_of {V : Oracle → Matrix β α ℂ} (h : Runs c V) : (of h).cost = c := rfl
@[simp] theorem cost_wire {e : α ≃ β} (he : IsWiring e) : (wire he).cost = 0 := rfl
@[simp] theorem cost_andThen : (p.andThen q).cost = p.cost + q.cost := congrArg (p.cost + ·) (add_zero _)
@[simp] theorem cost_frame : (p.frame γ).cost = p.cost := add_zero _
@[simp] theorem cost_fst : (fst : Program (α × β) α).cost = 0 := rfl

end Program
end Shared.Quantum
