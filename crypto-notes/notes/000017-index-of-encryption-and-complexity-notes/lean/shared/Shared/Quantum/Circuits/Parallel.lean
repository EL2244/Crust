import Shared.Quantum.Circuits.Implementable

/-! # Many circuits at the same time, and the Hadamard transform -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {G : Set QGate}

/-- `U a` on the block of qubits with the number `a`, for every `a`. -/
def blockwise (U : α → Op (ι → Bool)) : Op (α × ι → Bool) := of fun y x => tensorPi U (curry y) (curry x)

theorem blockwise_mul (U V : α → Op (ι → Bool)) : blockwise U * blockwise V = blockwise fun a => U a * V a := by
  ext y x
  refine Eq.trans ?_ (congrFun (congrFun (tensorPi_mul U V) (curry y)) (curry x))
  exact (Equiv.curry α ι Bool).sum_comp fun z => tensorPi U (curry y) z * tensorPi V z (curry x)

omit [DecidableEq α] [DecidableEq ι] in
theorem blockwise_one : blockwise (fun _ : α => (1 : Op (ι → Bool))) = 1 := by
  ext y x
  rw [blockwise, tensorPi_one]
  exact if_congr (Equiv.curry α ι Bool).injective.eq_iff rfl rfl

/-- It acts factor by factor on a product vector. -/
theorem blockwise_mulVec_prod (U : α → Op (ι → Bool)) (ψ : α → Ket (ι → Bool)) :
    (blockwise U *ᵥ fun x => ∏ a, ψ a (curry x a)) = fun y => ∏ a, (U a *ᵥ ψ a) (curry y a) := by
  ext y
  refine Eq.trans ?_ (congrFun (tensorPi_mulVec_prod U ψ) (curry y))
  exact (Equiv.curry α ι Bool).sum_comp fun z => tensorPi U (curry y) z * ∏ a, ψ a (z a)

omit [DecidableEq ι] in
theorem onWires_block (a : α) (V : Op (ι → Bool)) :
    onWires (Embedding.sectR a ι) V = blockwise fun b => if b = a then V else 1 := by
  ext y x
  rw [blockwise, of_apply, tensorPi_apply]
  by_cases h : ∀ p, p ∉ Set.range (Embedding.sectR a ι) → y p = x p
  · rw [onWires_of_agree _ V h, prod_eq_single a (fun b _ hb => ?_) (by simp), ite_eq_left rfl]
    · rfl
    · rw [ite_eq_right hb]
      exact ite_eq_left (funext fun i => h (b, i) fun ⟨_, e⟩ => hb (congrArg Prod.fst e).symm)
  · rw [onWires_of_not_agree _ V h]
    obtain ⟨⟨b, i⟩, hb, ne⟩ : ∃ p, p ∉ Set.range (Embedding.sectR a ι) ∧ y p ≠ x p := by
      simpa only [not_forall, exists_prop] using h
    refine (prod_eq_zero (mem_univ b) ?_).symm
    rw [ite_eq_right fun e : b = a => hb ⟨i, e ▸ rfl⟩]
    exact one_apply_ne fun e => ne (congrFun e i)

/-- Circuits on separate blocks add their gates and ancillas, but not their depths. -/
theorem implementable_blockwise {U : α → Op (ι → Bool)} {s k d : ℕ} (h : ∀ a, Implementable G (U a) s k d) :
    Implementable G (blockwise U) (Fintype.card α * s) (Fintype.card α * k) d := by
  suffices all : ∀ T : Finset α, ∃ C : QCircuit G ((α × ι) ⊕ (α × Fin k)), C.length ≤ T.card * s ∧ C.DepthAtMost d ∧
      Implements C.op (blockwise fun a => if a ∈ T then U a else 1) ∧
      ∀ g ∈ C, ∀ j, Sum.elim Prod.fst Prod.fst (g.wires j) ∈ T by
    obtain ⟨C, size, depth, hC, -⟩ := all univ
    exact .of_circuit C (by simpa using hC) size (by simp) depth
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨[], Nat.zero_le _, (QCircuit.depthAtMost_length []).mono d.zero_le,
      by simpa [blockwise_one] using implements_one, by simp⟩
  | insert a T ha ih =>
    obtain ⟨C, size, depth, hC, inside⟩ := ih
    obtain ⟨D, size', depth', hD⟩ := h a
    let w := (Embedding.sectR a ι).sumMap (Embedding.sectR a (Fin k))
    have block (j : ι ⊕ Fin k) : Sum.elim Prod.fst Prod.fst (w j) = a := by cases j <;> rfl
    refine ⟨C ++ D.relabel w, ?_, depth.append_of_disjoint (depth'.relabel w) ?_, ?_, ?_⟩
    · rw [List.length_append, QCircuit.length_relabel, card_insert_of_notMem ha, Nat.succ_mul]; omega
    · refine fun g hg => List.forall_mem_map.2 fun g' _ ⟨i, j, e⟩ => ha ?_
      rw [← block (g'.wires j), show w (g'.wires j) = g.wires i from e.symm]
      exact inside g hg i
    · have both := (hD.relabel (Embedding.sectR a ι) (Embedding.sectR a (Fin k))).mul hC
      have product : (fun b => (if b = a then U a else 1) * if b ∈ T then U b else 1) =
          fun b => if b ∈ insert a T then U b else 1 := funext fun b => by by_cases e : b = a <;> simp [e, ha]
      rw [onWires_block, blockwise_mul, product] at both
      rwa [QCircuit.op_append, QCircuit.op_relabel]
    · exact List.forall_mem_append.2 ⟨fun g hg j => mem_insert_of_mem (inside g hg j),
        List.forall_mem_map.2 fun g _ j => mem_insert.2 (Or.inl (block (g.wires j)))⟩

/-! ## One gate on every qubit -/

/-- The one-qubit operator `U i` on the qubit `i`, for every `i`. -/
def qubitwise (U : ι → Op (Fin 1 → Bool)) : Op (ι → Bool) := of fun y x => ∏ i, U i (fun _ => y i) fun _ => x i

omit [DecidableEq ι] in
theorem qubitwise_eq (U : ι → Op (Fin 1 → Bool)) :
    qubitwise U = onWires (Equiv.prodUnique ι (Fin 1)).toEmbedding (blockwise U) :=
  Matrix.ext fun y x => (onWires_equiv_apply (blockwise U) (Equiv.prodUnique ι (Fin 1)) y x).symm

theorem qubitwise_mul (U V : ι → Op (Fin 1 → Bool)) : qubitwise U * qubitwise V = qubitwise fun i => U i * V i := by
  simp only [qubitwise_eq, ← onWires_mul, blockwise_mul]

omit [DecidableEq ι] in
theorem qubitwise_one : qubitwise (fun _ : ι => 1) = 1 := by rw [qubitwise_eq, blockwise_one, onWires_one]

theorem onWires_wire₁ (i : ι) (V : Op (Fin 1 → Bool)) : onWires (wire₁ i) V = qubitwise fun j => if j = i then V else 1 := by
  rw [qubitwise_eq, ← onWires_block, onWires_onWires]; rfl

theorem implementable_qubitwise {U : ι → Op (Fin 1 → Bool)} (h : ∀ i, QGate.mk 1 (U i) ∈ G) :
    Implementable G (qubitwise U) (Fintype.card ι) 0 1 :=
  (((implementable_blockwise (k := 0) fun i => (Implementable.gate (h i) (Embedding.refl (Fin 1))).congr
    (onWires_refl (U i))).onWires (Equiv.prodUnique ι (Fin 1)).toEmbedding).congr
    (Matrix.ext fun y x => onWires_equiv_apply _ _ y x)).mono (Nat.mul_one _).le le_rfl le_rfl

/-- A Hadamard gate on every qubit. -/
def hadamardTransform (ι : Type) [Fintype ι] : Op (ι → Bool) := qubitwise fun _ => QGate.hadamard.matrix

theorem implementable_hadamardTransform (hG : toffoliHadamard ⊆ G) :
    Implementable G (hadamardTransform ι) (Fintype.card ι) 0 1 :=
  implementable_qubitwise fun _ => hG hadamard_mem_toffoliHadamard

theorem isUnitary_hadamardTransform : IsUnitary (hadamardTransform ι) :=
  (implementable_hadamardTransform fun _ => id).isUnitary invertibleGates_toffoliHadamard.unitary

omit [DecidableEq ι] in
theorem hadamardTransform_apply (y x : ι → Bool) :
    hadamardTransform ι y x = (((√(2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) * ∏ i, if y i && x i then -1 else 1 := by
  have root (n : ℕ) : √((2 : ℝ) ^ n) = √2 ^ n := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) n), pow_right_comm, Real.sq_sqrt zero_le_two]
  have entry (a b : Bool) :
      QGate.hadamard.matrix (fun _ => a) (fun _ => b) = (((√2)⁻¹ : ℝ) : ℂ) * if a && b then -1 else 1 := by
    cases a <;> cases b <;> rfl
  rw [hadamardTransform, qubitwise, of_apply, prod_congr rfl fun i _ => entry (y i) (x i), prod_mul_distrib]
  congr 1
  simp [root]

omit [DecidableEq ι] in
@[simp] theorem conjTranspose_hadamardTransform : (hadamardTransform ι)ᴴ = hadamardTransform ι :=
  Matrix.ext fun y x => (star_prod _ _).trans
    (prod_congr rfl fun i _ => congrFun (congrFun QGate.conjTranspose_hadamard fun _ => y i) fun _ => x i)

theorem hadamardTransform_mul_self : hadamardTransform ι * hadamardTransform ι = 1 := by
  simpa using (isUnitary_hadamardTransform (ι := ι)).conjTranspose_mul

theorem hadamardTransform_mulVec_zeros : hadamardTransform ι *ᵥ zeros = uniformKet (ι → Bool) := by
  ext y; simp [zeros, hadamardTransform_apply, uniformKet]

end Shared.Quantum
