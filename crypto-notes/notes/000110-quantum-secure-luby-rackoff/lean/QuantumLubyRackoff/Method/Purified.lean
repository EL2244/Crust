import QuantumLubyRackoff.Definitions
import QuantumLubyRackoff.Method.Rms
import Shared.LinearAlgebra.OperatorNorm

/-! # Purified worlds

A world draws `ω` uniformly from `Ω` and gives the attacker the oracle `O ω`. Instead of drawing `ω`, we keep all its values
in superposition, in a memory that the attacker cannot touch (Sections 2 and 8.2). -/

noncomputable section
namespace QuantumLubyRackoff
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {X Y W M M' Ω : Type}

/-! ## The degree of a state of the memory -/

section Degree
variable [DecidableEq Y] {O : Ω → X → Y} {t : ℕ} {ψ : Ket Ω}

/-- `ψ ω` is a polynomial of degree at most `t` in the indicators of the events `O ω x = y` (Definition 8.2). -/
inductive DegreeLE (O : Ω → X → Y) : ℕ → Ket Ω → Prop
  | const (t : ℕ) (c : ℂ) : DegreeLE O t fun _ => c
  | add {t : ℕ} {φ ψ : Ket Ω} : DegreeLE O t φ → DegreeLE O t ψ → DegreeLE O t fun ω => φ ω + ψ ω
  | test {t : ℕ} {ψ : Ket Ω} (x : X) (y : Y) : DegreeLE O t ψ → DegreeLE O (t + 1) fun ω => if O ω x = y then ψ ω else 0

theorem DegreeLE.mono (h : DegreeLE O t ψ) : ∀ {t'}, t ≤ t' → DegreeLE O t' ψ := by
  induction h with
  | const _ c => exact fun _ => .const _ c
  | add _ _ hφ hψ => exact fun le => .add (hφ le) (hψ le)
  | test x y _ ih =>
    rintro (_ | t') le
    · omega
    · exact .test x y (ih (by omega))

theorem DegreeLE.const_mul (h : DegreeLE O t ψ) (c : ℂ) : DegreeLE O t fun ω => c * ψ ω := by
  induction h with
  | const => exact .const _ _
  | add _ _ hφ hψ => simpa only [mul_add] using hφ.add hψ
  | test x y _ ih => simpa only [mul_ite, mul_zero] using ih.test x y

theorem DegreeLE.sum {α : Type} (s : Finset α) {ψ : α → Ket Ω} (h : ∀ a, DegreeLE O t (ψ a)) :
    DegreeLE O t fun ω => ∑ a ∈ s, ψ a ω := by
  induction s using Finset.cons_induction with
  | empty => exact .const t 0
  | cons a s _ ih => simpa only [sum_cons] using (h a).add ih

/-- The degree does not grow when the events are written in terms of an oracle from which one query determines them. -/
theorem DegreeLE.of_wrap {X' Y' : Type} [Fintype Y] [DecidableEq Y'] {pre : X' → X} {post : X' → Y → Y'}
    (h : DegreeLE (fun ω x => post x (O ω (pre x))) t ψ) : DegreeLE O t ψ := by
  induction h with
  | const => exact .const _ _
  | add _ _ hφ hψ => exact hφ.add hψ
  | test x y _ ih => simpa using DegreeLE.sum {a | post x a = y} fun a => ih.test (pre x) a

end Degree

/-! ## The attacker beside a memory -/

/-- The query register, the response register, the attacker's workspace and the oracle's memory. -/
abbrev Joint (X Y W M : Type) : Type := ((X × Y) × W) × M

variable [DecidableEq X] [DecidableEq Y] [DecidableEq W]

/-- Applies `T x` to the memory when the query register holds `x`. The paper writes T_•. -/
def atQuery (T : X → Matrix M' M ℂ) : Matrix (Joint X Y W M') (Joint X Y W M) ℂ := controlled fun w => T w.1.1

/-- Applies `T` to the memory. -/
abbrev onMemory (T : Matrix M' M ℂ) : Matrix (Joint X Y W M') (Joint X Y W M) ℂ := atQuery fun _ => T

variable [DecidableEq M] [DecidableEq M'] [DecidableEq Ω]

/-- Applies `U` to the attacker's registers. -/
def onAttacker (U : Op ((X × Y) × W)) : Op (Joint X Y W M) := U ⊗ₖ 1

/-- Adds to the response register the answer that `read` finds in the memory. -/
def answer [AddCommGroup Y] (read : M → X → Y) : Op (Joint X Y W M) :=
  let add : Joint X Y W M ≃ Joint X Y W M :=
    ⟨fun (((x, y), w), m) => (((x, y + read m x), w), m), fun (((x, y), w), m) => (((x, y - read m x), w), m),
      fun _ => by simp, fun _ => by simp⟩
  basisMap add

variable [Fintype X] [Fintype Y] [Fintype W] [Fintype M] [Fintype M'] [Fintype Ω]
set_option linter.unusedSectionVars false

theorem atQuery_mulVec (T : X → Matrix M' M ℂ) (ζ : Ket (Joint X Y W M)) (p : Joint X Y W M') :
    (atQuery T *ᵥ ζ) p = (T p.1.1.1 *ᵥ fun m => ζ (p.1, m)) p.2 := controlled_mulVec _ _ _

theorem atQuery_atQuery {M'' : Type} (S : X → Matrix M'' M' ℂ) (T : X → Matrix M' M ℂ) (ζ : Ket (Joint X Y W M)) :
    atQuery S *ᵥ atQuery T *ᵥ ζ = atQuery (fun x => S x * T x) *ᵥ ζ := by
  simp only [mulVec_mulVec, atQuery, controlled_mul]

theorem atQuery_sub (S T : X → Matrix M' M ℂ) (ζ : Ket (Joint X Y W M)) :
    atQuery (fun x => S x - T x) *ᵥ ζ = atQuery S *ᵥ ζ - atQuery T *ᵥ ζ := by
  ext p
  simp only [atQuery_mulVec, sub_mulVec, Pi.sub_apply]

theorem isIsometry_atQuery {T : X → Matrix M' M ℂ} (h : ∀ x, IsIsometry (T x)) : IsIsometry (atQuery (Y := Y) (W := W) T) :=
  isIsometry_controlled fun _ => h _

theorem norm₂_onMemory_le {T : Matrix M' M ℂ} (h : T.opNorm ≤ 1) (ζ : Ket (Joint X Y W M)) : ‖onMemory T *ᵥ ζ‖₂ ≤ ‖ζ‖₂ := by
  rw [norm₂_le_norm₂, normSq_eq_sum_fst, normSq_eq_sum_fst ζ]
  simp only [atQuery_mulVec]
  exact sum_le_sum fun w _ => norm₂_le_norm₂.1 (opNorm_le_one_iff.1 h _)

theorem isUnitary_onAttacker {U : Op ((X × Y) × W)} (h : IsUnitary U) : IsUnitary (onAttacker (M := M) U) :=
  h.kronecker isUnitary_one

theorem onAttacker_onMemory (U : Op ((X × Y) × W)) (T : Matrix M' M ℂ) (ζ : Ket (Joint X Y W M)) :
    onAttacker U *ᵥ onMemory T *ᵥ ζ = onMemory T *ᵥ onAttacker U *ᵥ ζ := by
  simp only [mulVec_mulVec, onAttacker, atQuery, controlled_const, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

variable [AddCommGroup Y]

theorem isUnitary_answer (read : M → X → Y) : IsUnitary (answer (W := W) read) :=
  isIsometry_basisMap (Equiv.injective _)

theorem answer_mulVec (read : M → X → Y) (ζ : Ket (Joint X Y W M)) (x y w m) :
    (answer read *ᵥ ζ) (((x, y), w), m) = ζ (((x, y - read m x), w), m) := by
  rw [answer, basisMap_equiv_mulVec]
  rfl

/-- A map between two memories that keeps the answer to the query commutes with reading that answer. -/
theorem answer_atQuery {read : M → X → Y} {read' : M' → X → Y} {T : X → Matrix M' M ℂ}
    (keeps : ∀ x m' m, T x m' m ≠ 0 → read' m' x = read m x) (ζ : Ket (Joint X Y W M)) :
    answer read' *ᵥ atQuery T *ᵥ ζ = atQuery T *ᵥ answer read *ᵥ ζ := by
  ext ⟨⟨⟨x, y⟩, w⟩, m'⟩
  simp only [answer_mulVec, atQuery_mulVec]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : T x m' m = 0
  · simp [h]
  · rw [keeps x m' m h]

/-! ## The states of a purified world -/

/-- The joint state after `t` queries. -/
def purified (A : Attacker X Y) (O : Ω → X → Y) (t : ℕ) : Ket (Joint X Y A.Work Ω) :=
  fun (w, ω) => A.state (standardOracle (O ω)) t w * uniformKet Ω ω

theorem purified_zero (A : Attacker X Y) (O : Ω → X → Y) : purified A O 0 = tensor A.start (uniformKet Ω) := by
  ext
  simp [purified]

theorem purified_succ (A : Attacker X Y) (O : Ω → X → Y) (t : ℕ) :
    purified A O (t + 1) = onAttacker (A.step t) *ᵥ answer O *ᵥ purified A O t := by
  ext ⟨v, ω⟩
  rw [onAttacker, kronecker_one_mulVec, purified, A.state_succ]
  refine (sum_mul _ _ _).trans (sum_congr rfl fun ⟨⟨x, y⟩, w⟩ _ => ?_)
  simp only [answer_mulVec, kronecker_one_mulVec, standardOracle_mulVec, purified, mul_assoc]

/-- The joint states that some attacker can reach with `t` queries. -/
inductive Reachable (O : Ω → X → Y) : ℕ → Ket (Joint X Y W Ω) → Prop
  | start {ψ} : IsState ψ → Reachable O 0 (tensor ψ (uniformKet Ω))
  | query {t ζ} : Reachable O t ζ → Reachable O (t + 1) (answer O *ᵥ ζ)
  | unitary {t ζ U} : IsUnitary U → Reachable O t ζ → Reachable O t (onAttacker U *ᵥ ζ)

theorem reachable_purified (A : Attacker X Y) (O : Ω → X → Y) : ∀ t, Reachable O t (purified A O t)
  | 0 => purified_zero A O ▸ .start A.start_isState
  | t + 1 => purified_succ A O t ▸ .unitary (A.step_isUnitary t) (reachable_purified A O t).query

variable {O : Ω → X → Y} {t : ℕ} {ζ : Ket (Joint X Y W Ω)}

theorem Reachable.isState [Nonempty Ω] (h : Reachable O t ζ) : IsState ζ := by
  induction h with
  | start hψ => exact hψ.tensor isState_uniformKet
  | query _ ih => exact (isUnitary_answer O).isState_mulVec ih
  | unitary hU _ ih => exact (isUnitary_onAttacker hU).isState_mulVec ih

/-- A query raises the degree by at most one. -/
theorem Reachable.degreeLE (h : Reachable O t ζ) : ∀ w, DegreeLE O t fun ω => ζ (w, ω) := by
  induction h with
  | @start ψ _ => exact fun w => .const 0 (ψ w * ((√(Fintype.card Ω))⁻¹ : ℝ))
  | query _ ih =>
    rintro ⟨⟨x, y⟩, w⟩
    simpa [answer_mulVec] using DegreeLE.sum univ fun a => (ih ((x, y - a), w)).test x a
  | unitary _ _ ih =>
    intro w
    simp only [onAttacker, kronecker_one_mulVec]
    exact .sum univ fun w' => (ih w').const_mul _

end QuantumLubyRackoff
