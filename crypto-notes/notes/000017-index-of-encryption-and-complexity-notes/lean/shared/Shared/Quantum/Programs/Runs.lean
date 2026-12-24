import Shared.Quantum.Programs.Realizes

/-! # Running an isometry

Amplitude amplification runs a circuit backwards on states that the circuit never produced. A circuit that merely realizes an
isometry could then leave bit strings that stand for no value. So `Runs c V` asks for a little more: `V` comes from a unitary
between registers, whose extra registers start blank and end blank. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity
open scoped Kronecker
variable [Model] {α β γ δ A A' X ι : Type} [Register α] [Register β] [Register γ] [Register δ] [Register A] [Register A']
  [Register X] [Fintype ι] [DecidableEq ι] {c c' : ℝ} {V : Oracle → Matrix β α ℂ}

/-- Circuits of cost `c` realize the unitary and its inverse. -/
structure Reversible (c : ℝ) (U : Oracle → Matrix β α ℂ) : Prop where
  forward : Realizes c U
  backward : Realizes c fun H => (U H)ᴴ

/-- One circuit of at most `c` gates applies the isometry `V H` when the oracle is `H`, and restores its ancillas. -/
structure Runs (c : ℝ) (V : Oracle → Matrix β α ℂ) : Prop where
  dilation : ∃ (A A' : Type) (_ : Register A) (_ : Register A') (a₀ : A) (a₀' : A') (U : Oracle → Matrix (β × A') (α × A) ℂ),
    Blank a₀ ∧ Blank a₀' ∧ Reversible c U ∧ ∀ H b a' a, U H (b, a') (a, a₀) = if a' = a₀' then V H b a else 0

/-- The circuit reads a register `x` and applies `V H x`. -/
def Reads (c : ℝ) (V : Oracle → X → Matrix β α ℂ) : Prop := Runs c fun H => controlled (V H)

/-- A circuit of `c` gates prepares the state `u`. -/
def Creates (c : ℝ) (u : Ket α) : Prop := Runs c fun _ => (of fun a _ => u a : Matrix α Unit ℂ)

omit [Model] in
theorem IsWiring.rightComm : IsWiring (⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl,
    fun _ => rfl⟩ : (α × β) × γ ≃ (α × γ) × β) :=
  IsWiring.assoc.trans ((IsWiring.refl.prod .comm).trans IsWiring.assoc.symm)

namespace Reversible

theorem inverse (h : Reversible c V) : Reversible c fun H => (V H)ᴴ := ⟨h.backward, h.forward.congr (by simp)⟩

theorem andThen {W : Oracle → Matrix γ β ℂ} (h : Reversible c V) (h' : Reversible c' W) :
    Reversible (c + c') fun H => W H * V H :=
  ⟨h.forward.andThen h'.forward, ((h'.backward.andThen h.backward).mono (add_comm _ _).le).congr (by simp)⟩

theorem frame (h : Reversible c V) (γ : Type) [Register γ] : Reversible c fun H => V H ⊗ₖ (1 : Op γ) :=
  ⟨h.forward.frame γ, (h.backward.frame γ).congr (by simp [conjTranspose_kronecker])⟩

theorem rewire (h : Reversible c V) {e : γ ≃ β} {f : δ ≃ α} (he : IsWiring e) (hf : IsWiring f) :
    Reversible c fun H => (V H).submatrix e f := ⟨h.forward.rewire he hf, h.backward.rewire hf he⟩

theorem runs (h : Reversible c V) : Runs c V :=
  ⟨_, _, _, _, (), (), _, .unit, .unit, h.frame Unit, by simp⟩

end Reversible

theorem Realizes.runs {U : Oracle → Op α} (h : Realizes c U) : Runs c U :=
  Reversible.runs ⟨h, h.inverse fun H => (h.isIsometry H).mul_conjTranspose⟩

/-- **The way in:** any circuit of the model runs at its own cost. -/
theorem Exactly.runs {U : Oracle → Op (ι → Bool)} (h : Exactly c U) : Runs c U := h.realizes.runs

theorem runs_circuit (C : QOracleCircuit Model.gates Model.Query ι) :
    Runs (Model.cost C) fun H => C.op fun _ => xorOracle H := Exactly.runs ⟨C, le_rfl, fun _ => rfl⟩

theorem runs_one : Runs 0 fun _ => (1 : Op α) := realizes_one.runs

namespace Runs

theorem exists_unitary (h : Runs c V) :
    ∃ (A A' : Type) (_ : Register A) (_ : Register A') (a₀ : A) (a₀' : A') (U : Oracle → Matrix (β × A') (α × A) ℂ),
      Blank a₀ ∧ Blank a₀' ∧ Reversible c U ∧
      ∀ H, U H * basisMap (fun a : α => (a, a₀)) = basisMap (fun b : β => (b, a₀')) * V H := by
  obtain ⟨_, _, _, _, a₀, a₀', U, h₀, h₀', h, e⟩ := h
  refine ⟨_, _, _, _, a₀, a₀', U, h₀, h₀', h, fun H => ?_⟩
  ext ⟨b, a'⟩ a
  by_cases h : a' = a₀' <;> simp [mul_apply, basisMap_apply, e, h]

theorem realizes (h : Runs c V) : Realizes c V :=
  have ⟨_, _, _, _, _, _, _, h₀, h₀', h, e⟩ := h.exists_unitary
  h.forward.restrict_of_eq h₀.isPadding h₀'.isPadding e

theorem nonneg (h : Runs c V) : 0 ≤ c := h.realizes.nonneg

theorem isIsometry (h : Runs c V) (H : Oracle) : IsIsometry (V H) := h.realizes.isIsometry H

theorem mono (h : Runs c V) (hc : c ≤ c') : Runs c' V :=
  have ⟨_, _, _, _, _, _, _, h₀, h₀', h, e⟩ := h
  ⟨_, _, _, _, _, _, _, h₀, h₀', ⟨h.forward.mono hc, h.backward.mono hc⟩, e⟩

theorem congr {W : Oracle → Matrix β α ℂ} (h : Runs c V) (e : ∀ H, V H = W H) : Runs c W := funext e ▸ h

theorem andThen {W : Oracle → Matrix γ β ℂ} (h : Runs c V) (h' : Runs c' W) : Runs (c + c') fun H => W H * V H := by
  obtain ⟨A, A', _, _, a₀, a₀', U, ha, ha', h, e⟩ := h
  obtain ⟨B, B', _, _, b₀, b₀', U', hb, hb', h', e'⟩ := h'
  refine ⟨_, _, _, _, (a₀, b₀), (b₀', a₀'), _, ha.pair hb, hb'.pair ha',
    ((h.frame B).rewire .refl IsWiring.assoc.symm).andThen ((h'.frame A').rewire IsWiring.assoc.symm .rightComm), ?_⟩
  rintro H g ⟨b', a'⟩ a
  by_cases h₁ : b' = b₀' <;> by_cases h₂ : a' = a₀' <;> simp [mul_apply, Fintype.sum_prod_type, one_apply, e, e', h₁, h₂]

theorem rewire (h : Runs c V) {e : γ ≃ β} {f : δ ≃ α} (he : IsWiring e) (hf : IsWiring f) :
    Runs c fun H => (V H).submatrix e f :=
  have ⟨_, _, _, _, _, _, _, h₀, h₀', h, eq⟩ := h
  ⟨_, _, _, _, _, _, _, h₀, h₀', h.rewire (he.prod .refl) (hf.prod .refl), fun H b a' a => eq H (e b) a' (f a)⟩

theorem frame (h : Runs c V) (γ : Type) [Register γ] : Runs c fun H => V H ⊗ₖ (1 : Op γ) :=
  have ⟨_, _, _, _, _, _, _, h₀, h₀', h, e⟩ := h
  ⟨_, _, _, _, _, _, _, h₀, h₀', (h.frame γ).rewire .rightComm .rightComm, by simp [e]⟩

theorem kronecker {W : Oracle → Matrix δ γ ℂ} (h : Runs c V) (h' : Runs c' W) : Runs (c + c') fun H => V H ⊗ₖ W H := by
  have : Runs c' fun H => (1 : Op β) ⊗ₖ W H :=
    ((h'.frame β).rewire .comm .comm).congr fun _ => Matrix.ext fun _ _ => mul_comm _ _
  exact ((h.frame γ).andThen this).congr (by simp [← mul_kronecker_mul])

theorem pow {U : Oracle → Op α} (h : Runs c U) (t : ℕ) : Runs (t * c) fun H => U H ^ t := by
  induction t with
  | zero => simpa using runs_one
  | succ t ih => exact ((h.andThen ih).mono (by push_cast; linarith)).congr fun _ => (pow_succ _ _).symm

/-- The inverse of a unitary has the same cost. -/
theorem inverse (h : Runs c V) (hV : ∀ H, V H * (V H)ᴴ = 1) : Runs c fun H => (V H)ᴴ :=
  (Reversible.inverse ⟨h.realizes, h.realizes.inverse hV⟩).runs

theorem conjTranspose {U : Oracle → Op α} (h : Runs c U) : Runs c fun H => (U H)ᴴ :=
  h.inverse fun H => (h.isIsometry H).mul_conjTranspose

theorem symm {e : α ≃ β} (h : Runs c fun _ => basisMap e) : Runs c fun _ => basisMap e.symm :=
  (h.inverse (by simp [conjTranspose_basisMap, basisMap_mul_basisMap])).congr fun _ => conjTranspose_basisMap e

/-- Registers that start blank and end blank can be left out of the description. -/
theorem hide {U : Oracle → Matrix (β × A') (α × A) ℂ} (h : Runs c U) {a₀ : A} {a₀' : A'} (ha : Blank a₀) (ha' : Blank a₀')
    (e : ∀ H b a' a, U H (b, a') (a, a₀) = if a' = a₀' then V H b a else 0) : Runs c V := by
  obtain ⟨B, B', _, _, b₀, b₀', W, hb, hb', h, e'⟩ := h
  refine ⟨_, _, _, _, (a₀, b₀), (a₀', b₀'), _, ha.pair hb, ha'.pair hb', h.rewire IsWiring.assoc.symm IsWiring.assoc.symm, ?_⟩
  rintro H b ⟨a', b'⟩ a
  by_cases h : b' = b₀' <;> simp [e, e', h]

/-- An isometry can be undone on the states that it produces. -/
theorem cancel {W : Oracle → Matrix α γ ℂ} (h : Runs c V) (h' : Runs c' fun H => V H * W H) : Runs (c' + c) W := by
  obtain ⟨A, A', _, _, a₀, a₀', U, h₀, h₀', hU, e⟩ := h.exists_unitary
  refine ((h'.frame A').andThen hU.inverse.runs).hide h₀' h₀ fun H a x g => ?_
  have : (U H)ᴴ * (basisMap (fun b : β => (b, a₀')) * (V H * W H)) = basisMap (fun a : α => (a, a₀)) * W H := by
    rw [← Matrix.mul_assoc _ (V H), ← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (hU.forward.isIsometry H).conjTranspose_mul, Matrix.one_mul]
  refine Eq.trans ?_ ((congrFun (congrFun this (a, x)) g).trans ?_)
  · rw [mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun ⟨b, y⟩ _ => congrArg _ ?_
    by_cases h : y = a₀' <;> simp [mul_apply, basisMap_apply, h]
  · by_cases h : x = a₀ <;> simp [mul_apply, basisMap_apply, h]

/-- Running backwards, as an isometry on all states. -/
theorem undo (h : Runs c V) : ∃ (A : Type) (_ : Register A) (a₀ : A) (U : Oracle → Matrix (α × A) β ℂ),
    Runs c U ∧ ∀ H ψ, U H *ᵥ V H *ᵥ ψ = tensor ψ (ket a₀) := by
  obtain ⟨A, A', _, _, a₀, a₀', U, -, h₀', hU, e⟩ := h.exists_unitary
  refine ⟨A, _, a₀, fun H => (U H)ᴴ * basisMap fun b : β => (b, a₀'),
    (hU.inverse.runs.rewire IsWiring.withUnit.symm .refl).hide h₀' .unit (by simp [mul_basisMap]), fun H ψ => ?_⟩
  rw [mulVec_mulVec, Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, (hU.forward.isIsometry H).conjTranspose_mul, Matrix.one_mul]
  ext ⟨a, x⟩
  by_cases h : x = a₀ <;> simp [mulVec, dotProduct, basisMap_apply, ket_apply, h]

end Runs

theorem IsWiring.runs {e : α ≃ β} (h : IsWiring e) : Runs 0 fun _ => basisMap e :=
  (runs_one.rewire .refl h).congr fun _ => by ext; simp [basisMap_apply, one_apply]

end Shared.Quantum
