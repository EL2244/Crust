import QuantumIdealCipher.TestCircuits.Placement

/-! # The operator of a placed circuit

It is the operator of the circuit, tensored with the identity. The Hadamard gates that a uniformity step applies to the
other words cancel. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {C W R O C' W' : Type} [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O] [Fintype C'] [DecidableEq C'] [Fintype W'] [DecidableEq W']
  {n : ℕ} (p : Placement C W R O C' W') (cond : R → Bool)

namespace Placement

/-- `U` on the selected registers and `U'` on the others. -/
def op (U : Op (C × (W → Word n))) (U' : Op (R × (O → Word n))) : Op (C' × (W' → Word n)) :=
  (U ⊗ₖ U').submatrix p.join.symm p.join.symm

theorem op_join (U : Op (C × (W → Word n))) (U' : Op (R × (O → Word n))) (s t) :
    p.op U U' (p.join s) (p.join t) = U s.1 t.1 * U' s.2 t.2 := by
  simp only [op, submatrix_apply, Equiv.symm_apply_apply]
  rfl

theorem op_mul (U V : Op (C × (W → Word n))) (U' V' : Op (R × (O → Word n))) :
    p.op U U' * p.op V V' = p.op (U * V) (U' * V') := by
  rw [op, op, submatrix_mul_equiv, ← mul_kronecker_mul, op]

theorem op_mulVec (U : Op (C × (W → Word n))) (E : R × (O → Word n) → Prop) [DecidablePred E]
    (ψ : Ket (C' × (W' → Word n))) (s r) :
    (p.op U (proj E) *ᵥ ψ) (p.join (s, r)) = if E r then (U *ᵥ fun t => ψ (p.join (t, r))) s else 0 := by
  rw [mulVec, dotProduct, ← p.join.sum_comp, Fintype.sum_prod_type]
  by_cases h : E r <;> simp [op_join, proj, diagonal_apply, h, mulVec, dotProduct]

/-- The change of basis acts on the two parts separately. -/
theorem basis (kind : TestKind) :
    (1 : Op C') ⊗ₖ (kind.basis n : Op (W' → Word n)) =
      p.op ((1 : Op C) ⊗ₖ kind.basis n) ((1 : Op R) ⊗ₖ kind.basis n) := by
  cases kind
  · simp only [TestKind.basis, one_kronecker_one, op, submatrix_one_equiv]
  ext s t
  obtain ⟨s, rfl⟩ := p.join.surjective s
  obtain ⟨t, rfl⟩ := p.join.surjective t
  have words : fourier n (p.join s).2 (p.join t).2 = fourier n s.1.2 t.1.2 * fourier n s.2.2 t.2.2 := by
    rw [fourier_eq, tensorPi_apply, ← p.word.prod_comp, Fintype.prod_sum_type]
    simp only [join_snd_word]
    rfl
  rw [op_join]
  simp only [TestKind.basis, kroneckerMap_apply, words, Matrix.one_apply, join_fst, p.control.injective.eq_iff,
    Prod.mk.injEq]
  by_cases h : s.1.1 = t.1.1 <;> by_cases h' : s.2.1 = t.2.1 <;> simp [h, h']

/-- `U` on the selected registers if the rest of the control register satisfies `cond`. -/
def opIf (U : Op (C × (W → Word n))) : Op (C' × (W' → Word n)) :=
  p.op U (proj fun r => cond r.1 = true) + p.op 1 (proj fun r => cond r.1 = false)

theorem opIf_mulVec (U : Op (C × (W → Word n))) (ψ : Ket (C' × (W' → Word n))) (s r) :
    (p.opIf cond U *ᵥ ψ) (p.join (s, r)) =
      if cond r.1 then (U *ᵥ fun t => ψ (p.join (t, r))) s else ψ (p.join (s, r)) := by
  rw [opIf, add_mulVec, Pi.add_apply, op_mulVec, op_mulVec]
  cases cond r.1 <;> simp

end Placement

theorem Step.op_placeIf (S : Step C W) : (S.placeIf p cond).op n = p.opIf cond (S.op n) := by
  have kind : (S.placeIf p cond).kind = S.kind := by cases S <;> rfl
  have middle : basisMap ((S.placeIf p cond).classical n) = p.opIf cond (basisMap (S.classical n)) := by
    ext s t
    obtain ⟨⟨s, r⟩, rfl⟩ := p.join.surjective s
    obtain ⟨⟨t, r'⟩, rfl⟩ := p.join.surjective t
    have run : (S.placeIf p cond).classical n (p.join (t, r')) =
        p.join (if cond r'.1 then S.classical n t else t, r') :=
      S.run_placeIf p cond t r' fun _ a => by simp [p.combine_form]
    simp only [basisMap_apply, run, p.join.injective.eq_iff, Placement.opIf, Matrix.add_apply, p.op_join, Prod.mk.injEq]
    by_cases hr : r = r'
    · cases h : cond r'.1 <;> simp [hr, proj, h, Matrix.one_apply]
    · simp [hr, proj]
  have others (b : Bool) : (1 : Op R) ⊗ₖ S.kind.basis n * proj (fun r : R × (O → Word n) => cond r.1 = b) *
      (1 : Op R) ⊗ₖ S.kind.basis n = proj fun r => cond r.1 = b := by
    have : proj (fun r : R × (O → Word n) => cond r.1 = b) = proj (fun r => cond r = b) ⊗ₖ 1 := by
      ext ⟨r, x⟩ ⟨r', x'⟩
      by_cases h : r = r' <;> by_cases h' : x = x' <;> simp [proj, h, h']
    simp only [this, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, TestKind.basis_mul_self]
  rw [op_eq, kind, middle, p.basis, op_eq]
  simp only [Placement.opIf, Matrix.mul_add, Matrix.add_mul, p.op_mul, others]
  simp only [Matrix.mul_one, ← mul_kronecker_mul, TestKind.basis_mul_self, one_kronecker_one]

namespace TestCircuit
variable (T : TestCircuit C W)

theorem op_placeIf_mulVec (ψ : Ket (C' × (W' → Word n))) (s r) :
    ((T.placeIf p cond).op n *ᵥ ψ) (p.join (s, r)) =
      if cond r.1 then (T.op n *ᵥ fun t => ψ (p.join (t, r))) s else ψ (p.join (s, r)) := by
  induction T generalizing ψ s with
  | nil => simp [placeIf]
  | cons S T ih =>
    simp only [placeIf_cons, op_cons, ← mulVec_mulVec, ih, Step.op_placeIf, p.opIf_mulVec]
    split_ifs <;> rfl

theorem op_place_mulVec (ψ : Ket (C' × (W' → Word n))) (s r) :
    ((T.place p).op n *ᵥ ψ) (p.join (s, r)) = (T.op n *ᵥ fun t => ψ (p.join (t, r))) s :=
  T.op_placeIf_mulVec p _ ψ s r

theorem op_place : (T.place p).op n = p.op (T.op n) 1 := by
  refine ext_ket fun i => funext fun s => ?_
  obtain ⟨⟨s, r⟩, rfl⟩ := p.join.surjective s
  have all : (1 : Op (R × (O → Word n))) = proj fun _ => True := by simp [proj]
  rw [op_place_mulVec, all, p.op_mulVec, ite_eq_left trivial]

end TestCircuit

end QuantumIdealCipher
