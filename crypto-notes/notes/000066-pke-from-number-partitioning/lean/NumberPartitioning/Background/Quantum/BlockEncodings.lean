import Shared.Quantum.Circuits.Attackers
import Shared.Quantum.Circuits.Phases
import Shared.Quantum.Programs.Padding
import Shared.LinearAlgebra.OperatorNorm

/-!
# The part of a circuit with clean ancillas

Both quantum steps of the paper follow only the amplitudes of those outcomes in which all ancillas have returned to zero.
These amplitudes form a matrix, which need not be unitary, and the circuit is called a *block encoding* of it. Block
encodings can be multiplied by giving each its own ancillas, and a measurement at the end yields every outcome with at least
the probability that the matrix predicts.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Function Shared.Quantum
open Complexity (Bits Idx len HasCirc IsProj)
open Fintype (card)

/-- The gates are unitary, are closed under inverses, and include NOT, CNOT, Toffoli and Hadamard. -/
class Sufficient (G : Set QGate) : Prop where
  contains : toffoliHadamard ⊆ G
  invertible : InvertibleGates G

instance : Sufficient toffoliHadamard := ⟨subset_rfl, invertibleGates_toffoliHadamard⟩
instance : Sufficient (gatesOn 3) := ⟨toffoliHadamard_subset_gatesOn, invertibleGates_gatesOn 3⟩

variable {ι κ μ : Type}

/-! ## The corner of a matrix -/

/-- The amplitudes of `V` when the qubits `κ` start and end as zeros. -/
def corner (V : Op (ι ⊕ κ → Bool)) : Op (ι → Bool) := V.submatrix (Sum.elim · fun _ => false) (Sum.elim · fun _ => false)

theorem corner_apply (V : Op (ι ⊕ κ → Bool)) (y x : ι → Bool) :
    corner V y x = V (Sum.elim y fun _ => false) (Sum.elim x fun _ => false) := rfl

theorem pad_inl (x : ι → Bool) : pad (.inl : ι ↪ ι ⊕ κ) x = Sum.elim x fun _ => false :=
  pad_eq (fun _ => rfl) fun | .inl i, outside => (outside ⟨i, rfl⟩).elim | .inr _, _ => rfl

theorem submatrix_eq_mul {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (M : Matrix α β ℂ)
    (f : γ → α) (g : δ → β) : M.submatrix f g = (basisMap f)ᴴ * M * basisMap g := by
  rw [mul_basisMap]
  ext c d
  simp [Matrix.mul_apply, basisMap_apply]

theorem corner_onWires (w : ι ↪ μ) (V : Op (ι ⊕ κ → Bool)) :
    corner (onWires (w.sumMap (.refl κ)) V) = onWires w (corner V) := by
  ext y x
  have coe : ⇑(w.sumMap (.refl κ)) = Sum.map w id := rfl
  have agree : (∀ i, i ∉ Set.range (w.sumMap (.refl κ)) → Sum.elim y (fun _ => false) i = Sum.elim x (fun _ => false) i) ↔
      ∀ i, i ∉ Set.range w → y i = x i := by simp [coe]
  rw [corner_apply]
  by_cases h : ∀ i, i ∉ Set.range w → y i = x i
  · rw [onWires_of_agree _ V (agree.2 h), onWires_of_agree w _ h, coe, Sum.elim_comp_map, Sum.elim_comp_map]
    rfl
  · rw [onWires_of_not_agree _ V (mt agree.1 h), onWires_of_not_agree w _ h]

theorem onWires_inl_sumElim [Fintype κ] (U : Op (ι → Bool)) (y x : ι → Bool) (v u : κ → Bool) :
    onWires .inl U (Sum.elim y v) (Sum.elim x u) = if v = u then U y x else 0 :=
  (onWires_inl_apply U _ _).trans (show U y x * (1 : Op (κ → Bool)) v u = _ by simp [Matrix.one_apply])

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

theorem corner_mul_inl (V : Op (ι ⊕ κ → Bool)) (A : Op (ι → Bool)) : corner (V * onWires .inl A) = corner V * A := by
  ext y x
  simp [corner_apply, Matrix.mul_apply, sum_sumElim, onWires_inl_sumElim]

theorem corner_inl_mul (A : Op (ι → Bool)) (V : Op (ι ⊕ κ → Bool)) : corner (onWires .inl A * V) = A * corner V := by
  ext y x
  simp [corner_apply, Matrix.mul_apply, sum_sumElim, onWires_inl_sumElim]

/-! ## Block encodings -/

/-- Some circuit with at most `s` gates and ancillas has the amplitudes `A` on the outcomes with clean ancillas. -/
def BlockEncoded (G : Set QGate) (A : Op (ι → Bool)) (s : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (C : QCircuit G (ι ⊕ κ)), C.length + card κ ≤ s ∧ corner C.op = A

namespace BlockEncoded
variable {G : Set QGate} {A B : Op (ι → Bool)} {s t u : ℕ}

theorem mono : BlockEncoded G A s → s ≤ t → BlockEncoded G A t
  | ⟨κ, _, _, C, size, eq⟩, le => ⟨κ, _, _, C, size.trans le, eq⟩

protected theorem congr (h : BlockEncoded G A s) (eq : A = B) : BlockEncoded G B s := eq ▸ h

theorem of_implementable {a d : ℕ} : Implementable G A s a d → BlockEncoded G A (s + a)
  | ⟨C, size, _, h⟩ =>
    ⟨Fin a, _, _, C, by simpa using size,
      Matrix.ext fun y x => by rw [corner_apply, implements_iff.1 h, zeros, ket_self, mul_one]⟩

protected theorem one : BlockEncoded G (1 : Op (ι → Bool)) s := of_implementable (a := 0) (d := 0) .one

/-- Idle qubits cost nothing. -/
protected theorem onWires (w : ι ↪ μ) : BlockEncoded G A s → BlockEncoded G (onWires w A) s
  | ⟨κ, _, _, C, size, eq⟩ =>
    ⟨κ, _, _, C.relabel (w.sumMap (.refl κ)), by simpa using size, by rw [QCircuit.op_relabel, corner_onWires, eq]⟩

/-- Some of the qubits can be counted among the ancillas. -/
theorem hide {V : Op (ι ⊕ κ → Bool)} : BlockEncoded G V s → BlockEncoded G (corner V) (s + card κ)
  | ⟨α, _, _, C, size, eq⟩ => by
    refine ⟨κ ⊕ α, inferInstance, inferInstance, C.relabel (Equiv.sumAssoc ι κ α).toEmbedding, by simp; omega, ?_⟩
    ext y x
    rw [← eq, QCircuit.op_relabel, corner_apply, onWires_equiv_apply]
    exact congrArg₂ C.op (by ext ((_ | _) | _) <;> rfl) (by ext ((_ | _) | _) <;> rfl)

protected theorem mul (hA : BlockEncoded G A s) (hB : BlockEncoded G B t) : BlockEncoded G (A * B) (s + t) := by
  obtain ⟨β, _, _, first, size₁, rfl⟩ := hB
  obtain ⟨α, _, _, second, size₂, eq⟩ := hA.onWires (.inl : ι ↪ ι ⊕ β)
  have both : BlockEncoded G (onWires .inl A * first.op) (s + first.length) :=
    ⟨α, _, _, first.relabel .inl ++ second, by simp; omega,
      by rw [QCircuit.op_append, QCircuit.op_relabel, corner_mul_inl, eq]⟩
  exact (both.hide.mono (by omega)).congr (corner_inl_mul _ _)

variable [Sufficient G]

protected theorem conjTranspose : BlockEncoded G A s → BlockEncoded G Aᴴ s
  | ⟨κ, _, _, C, size, eq⟩ => ⟨κ, _, _, C.inv Sufficient.invertible, by simpa using size, by rw [QCircuit.op_inv, ← eq]; rfl⟩

theorem opNorm_le_one : BlockEncoded G A s → A.opNorm ≤ 1
  | ⟨κ, _, _, C, _, eq⟩ => by
    have blank : (basisMap fun x : ι → Bool => Sum.elim x fun _ : κ => false).opNorm ≤ 1 :=
      opNorm_le_one_of_isometry (isIsometry_basisMap fun _ _ h => (Sum.elim_eq_iff.1 h).1)
    rw [← eq, corner, submatrix_eq_mul]
    exact opNorm_mul_le_one (opNorm_mul_le_one (by rwa [opNorm_conjTranspose])
      (opNorm_le_one_of_isometry (C.isUnitary_op Sufficient.invertible.unitary))) blank

/-! ## Three uses of ancillas -/

/-- Add `f'` of the input and `f` of the output to the ancillas. They end clean only if the two values agree. -/
theorem filter {f f' : (ι → Bool) → κ → Bool} (h : BlockEncoded G A s) (hf : HasCirc f t) (hf' : HasCirc f' u) :
    BlockEncoded G (of fun y x => if f y = f' x then A y x else 0) (s + 9 * (t + u) + 3 * card κ) := by
  have after := of_implementable (implementable_xorOracle (G := G) Sufficient.contains hf)
  have before := of_implementable (implementable_xorOracle (G := G) Sufficient.contains hf')
  refine (((after.conjTranspose.mul (h.onWires .inl)).mul before).hide.mono (by omega)).congr ?_
  ext y x
  rw [xorOracle, xorOracle, ← submatrix_eq_mul, corner_apply, submatrix_apply, onWires_inl_apply]
  simp [Matrix.one_apply]

/-- Hadamard gates before and after average over the values of the qubits `κ`. -/
theorem average {V : Op (ι ⊕ κ → Bool)} (h : BlockEncoded G V s) :
    BlockEncoded G (of fun y x => (∑ v, ∑ v', V (Sum.elim y v') (Sum.elim x v)) / 2 ^ card κ) (s + 3 * card κ) := by
  have hadamard := (of_implementable (implementable_hadamardTransform (G := G) (ι := κ) Sufficient.contains)).onWires
    (.inr : κ ↪ ι ⊕ κ)
  refine (((hadamard.conjTranspose.mul h).mul hadamard).hide.mono (by omega)).congr ?_
  obtain ⟨c, square, uniform⟩ : ∃ c : ℝ, (c : ℂ) * c = (2 ^ card κ)⁻¹ ∧ uniformKet (κ → Bool) = fun _ => (c : ℂ) := by
    refine ⟨_, ?_, rfl⟩
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have entry (z x : ι → Bool) (v : κ → Bool) :
      onWires .inr (hadamardTransform κ) (Sum.elim z v) (Sum.elim x fun _ => false) = if z = x then (c : ℂ) else 0 := by
    have := congrFun (onWires_inr_sideBySide (hadamardTransform κ) (ket x) zeros) (Sum.elim z v)
    rw [hadamardTransform_mulVec_zeros, uniform, zeros, sideBySide_ket, mulVec_ket] at this
    simpa [sideBySide, ket_apply] using this
  ext y x
  rw [of_apply, div_eq_mul_inv, ← square]
  simp only [corner_apply, Matrix.mul_apply, conjTranspose_apply, sum_sumElim, entry]
  simp [apply_ite (starRingEnd ℂ), ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Run a quantum algorithm `g` on `x`, copy its output, and run it backwards. The amplitude of the output `y` with clean
ancillas is the *probability* that `g x` is `y`. -/
theorem run {g : (ι → Bool) → Law (κ → Bool)} (h : HasQCircuit G .classical g s) :
    BlockEncoded G (of fun z' z : ι ⊕ κ → Bool =>
      if Sum.elim (z' ∘ .inl) (fun _ => false) = z then ((g (z' ∘ .inl)).mass (z' ∘ .inr) : ℂ) else 0)
      (2 * s + 4 * (card ι + card κ)) := by
  obtain ⟨⟨a, C, out⟩, σ, size : C.length + a ≤ s, rfl, prob⟩ := h
  have forward := (of_implementable (C.implementable (a := 0) C.depthAtMost_length)).onWires (.inl : _ ↪ _ ⊕ κ)
  have copy := of_implementable (implementable_xorOracle (G := G) (f := fun (z : ι ⊕ Fin a → Bool) k => z (out k))
    Sufficient.contains (IsProj.hasCirc (s := 0) (by fun_prop)))
  have amplitude (w : ι ⊕ Fin a → Bool) (y : κ → Bool) :
      ((onWires .inl C.op)ᴴ * (xorOracle fun z k => z (out k)) * onWires .inl C.op : Op ((ι ⊕ Fin a) ⊕ κ → Bool))
        (Sum.elim w y) (Sum.elim w fun _ => false) = outcomeProb (C.op *ᵥ ket w) fun z => z ∘ out = y := by
    have copies (M : Op ((ι ⊕ Fin a) ⊕ κ → Bool)) (row z) :
        (M * xorOracle fun (z : ι ⊕ Fin a → Bool) k => z (out k)) row (Sum.elim z fun _ => false) =
          M row (Sum.elim z (z ∘ out)) := by
      rw [xorOracle, mul_basisMap]
      exact congrArg (fun v => M row (Sum.elim z v)) (funext fun k => Bool.false_xor (z (out k)))
    rw [Matrix.mul_apply, sum_sumElim, outcomeProb_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∘ out = y <;> simp [onWires_inl_sumElim, copies, hz, Complex.conj_mul']
  let e : (ι ⊕ Fin a) ⊕ κ ≃ (ι ⊕ κ) ⊕ Fin a :=
    (Equiv.sumAssoc ..).trans ((Equiv.sumCongr (.refl ι) (Equiv.sumComm ..)).trans (Equiv.sumAssoc ..).symm)
  have regroup (x : ι → Bool) (y : κ → Bool) (b : Fin a → Bool) :
      Sum.elim (Sum.elim x y) b ∘ e = Sum.elim (Sum.elim x b) y := by ext ((_ | _) | _) <;> rfl
  have sameInput := (((forward.conjTranspose.mul copy).mul forward).onWires e.toEmbedding).hide.filter
    (f := fun z => Sum.elim (fun i => z (.inl i)) fun _ : κ => false) (IsProj.hasCirc (s := 0) (by fun_prop))
    (IsProj.id.hasCirc (s := 0))
  refine (sameInput.mono (by simp; omega)).congr (Matrix.ext fun z' z => ite_congr rfl (fun eq => ?_) fun _ => rfl)
  obtain ⟨x, y, rfl⟩ : ∃ x y, z' = Sum.elim x y := ⟨_, _, (Sum.elim_comp_inl_inr z').symm⟩
  obtain rfl : Sum.elim x (fun _ => false) = z := eq
  rw [corner_apply, onWires_equiv_apply, regroup, regroup, amplitude, Law.mass_def, prob, ← inputState_zeros]
  rfl

/-! ## Measuring -/

/-- Put an input on the qubits `w`, run the circuit and measure. Each outcome has at least the probability of its part with
clean ancillas. -/
theorem measure {X : Type} [Bits X] (h : BlockEncoded G A s) (w : Idx X ↪ ι) :
    ∃ g : X → Law (ι → Bool), HasQCirc G .classical g (s + (card ι - len X)) ∧
      ∀ x y, ‖A y (pad w (qubits x))‖ ^ 2 ≤ (g x).mass y := by
  let := Classical.decEq (Idx X)
  obtain ⟨κ, _, _, C, size, rfl⟩ := h
  obtain ⟨ρ, _, _, e, padded⟩ : ∃ (ρ : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (e : Idx X ⊕ ρ ≃ ι),
      ∀ x, pad w x ∘ e = Sum.elim x fun _ => false := by
    refine ⟨↥(Set.range w)ᶜ, .ofFinite _, inferInstance,
      ((Equiv.ofInjective w w.injective).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _), fun x => ?_⟩
    ext (j | i)
    exacts [pad_apply w x j, pad_of_notMem w x i.2]
  let start (x : Idx X → Bool) : ι ⊕ κ → Bool := Sum.elim (pad w x) fun _ => false
  have final (x) : IsState (C.op *ᵥ ket (start x)) :=
    (C.isUnitary_op Sufficient.invertible.unitary).isState_mulVec (isState_ket _)
  let outcome (x : Idx X → Bool) : Law (ι → Bool) := (final x).law.map (· ∘ .inl)
  have circuit : HasQCircuit G .classical outcome (s + (card ι - len X)) := by
    let all : Idx X ⊕ ρ ⊕ κ ≃ ι ⊕ κ := (Equiv.sumAssoc ..).symm.trans (e.sumCongr (.refl κ))
    have count : len X + card ρ = card ι := by rw [← Complexity.card_idx, ← Fintype.card_sum, Fintype.card_congr e]
    refine .of_circuit all C .inl Advice.permits_zeros (by simp; omega) (fun x => ket (start x)) (fun x z => ?_)
      fun x E => (Law.pr_map ..).trans (IsState.pr_law ..)
    have renamed : Sum.elim x (fun _ => false) = start x ∘ all := by
      ext (j | i | k)
      exacts [(congrFun (padded x) (.inl j)).symm, (congrFun (padded x) (.inr i)).symm, rfl]
    rw [inputState_zeros, renamed]
    exact ket_apply_congr (renameBits all).injective.eq_iff.symm
  refine ⟨fun x => outcome (qubits x), hasQCirc_iff.2 ⟨_, circuit.select (positions ι).toEmbedding, fun x => ?_⟩,
    fun x y => ?_⟩
  · exact Law.map_congr _ fun y => funext fun j => (Complexity.F2.toBool_ofBool (y j.1)).symm
  · rw [Law.mass_map, IsState.pr_law, mulVec_ket]
    exact (outcomeProb_single (fun z => C.op z _) (Sum.elim y fun _ => false)).ge.trans
      (outcomeProb_mono _ fun z hz => hz ▸ rfl)

end BlockEncoded
end NumberPartitioning
