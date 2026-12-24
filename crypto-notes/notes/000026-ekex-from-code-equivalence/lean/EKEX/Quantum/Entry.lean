import EKEX.Quantum.Draws

/-! # A given circuit as a random function

The input is written on some of the qubits, the circuit is run, and some of the qubits are read. -/

noncomputable section
namespace EKEX
open Complexity Matrix Shared.Quantum
open scoped Kronecker
variable [Model] {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] {c g q : ℝ} {U : Oracle → Op (W → Bool)}

/-- The truth values of a string of bits. -/
def truths (r : Raw (I → Bool)) : I → Bool := fun i => F2.toBool (r ⟨i, ()⟩)

omit [Model] in
theorem truths_bits (x : I → Bool) : truths (bits x) = x := funext fun _ => F2.toBool_ofBool _

/-- Writing the input takes gates only on the qubits that receive it. -/
theorem exists_load (input : I ↪ W) : ∃ L : Raw (I → Bool) → Op (W → Bool), Reads (44 * Fintype.card I) (fun _ => L) ∧
    ∀ r, L r *ᵥ ket (fun _ => false) = ket (Shared.Quantum.pad input (truths r)) := by
  let := Classical.decEq I
  let split : I ⊕ ↥(Set.range input)ᶜ ≃ W := (input.toEquivRange.sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)
  obtain ⟨e, wiring, he⟩ : ∃ e : (W → Bool) ≃ (I → Bool) × (↥(Set.range input)ᶜ → Bool),
      IsWiring e ∧ ∀ z, e z = (fun i => z (input i), fun w => z w.1) := ⟨_, (IsWiring.renumber split).trans .cut, fun _ => rfl⟩
  have read : HasCirc (truths (I := I)) 0 := IsProj.hasCirc (.pi fun i => (IsProj.apply _).toBool)
  refine ⟨_, (((reads_swap read fun _ => false).frame _).regroup wiring wiring).mono (by simp [len_fun, len_bool]), fun r => ?_⟩
  have padded : e (Shared.Quantum.pad input (truths r)) = (truths r, fun _ => false) :=
    (he _).trans (Prod.ext (funext fun _ => pad_apply ..) (funext fun w => pad_of_notMem _ _ w.2))
  ext z
  rw [mulVec_ket, ket_apply]
  simp only [← e.injective.eq_iff (a := z), padded, submatrix_apply, he fun _ => false]
  by_cases h : (e z).1 = truths r <;> simp [basisMap_apply, Matrix.one_apply, Prod.ext_iff, h]

theorem draws_output {R : Oracle → Raw (I → Bool) → Law (W → Bool)} (h : Gives g q R) (output : J → W) :
    Draws (fun H (x : I → Bool) => (R H (bits x)).map fun z j => z (output j)) (g + 2 ^ 11 * Fintype.card J) q := by
  let := Classical.decEq J
  refine (h.bind (.of_circuit (s := 0) (f := fun p j => p.2 (output j)) (IsProj.hasCirc (by fun_prop)))).draws.mono ?_
    (add_zero q).le
  simp only [len_fun, len_bool]
  push_cast; linarith [(Fintype.card J).cast_nonneg (α := ℝ)]

theorem draws_quantum (h : Runs c U) (input : I ↪ W) (output : J → W) {K : Oracle → (I → Bool) → Law (J → Bool)}
    (law : ∀ H x E, (K H x).pr E = outcomeProb (U H *ᵥ ket (Shared.Quantum.pad input x)) fun z => E (z ∘ output)) :
    Draws K (44 * Fintype.card I + c + 2 ^ 11 * Fintype.card J) (Fintype.card W) := by
  obtain ⟨L, hL, start⟩ := exists_load input
  obtain ⟨R, hR, same⟩ := Gives.of_unitary (hL.andThen h.reads) fun _ => false
  refine ((draws_output hR output).mono le_rfl (by simp [len_fun, len_bool])).congr fun H x => Law.ext_pr fun E => ?_
  rw [Law.pr_map, same, law, ← mulVec_mulVec, start, truths_bits]; rfl

theorem draws_classical (h : Runs c U) (input : I ↪ W) (output : J → W) {z : Oracle → (I → Bool) → W → Bool}
    (basis : ∀ H x, U H *ᵥ ket (Shared.Quantum.pad input x) = ket (z H x)) :
    Draws (fun H x => .pure (z H x ∘ output)) (44 * Fintype.card I + c + 2 ^ 11 * Fintype.card J) 0 := by
  obtain ⟨L, hL, start⟩ := exists_load input
  have blank : Blank fun _ : W => false := fun j => qubits_bool false j.2
  have hR := Gives.of_classical (f := fun H r => (z H (truths r), ()))
    ((((Runs.reads blank.creates).andThen (hL.andThen h.reads)).regroup IsWiring.withUnit.symm .refl).congr fun H r => by
      ext y w
      change ((U H * L r) *ᵥ ket fun _ => false) y.1 = _
      rw [← mulVec_mulVec, start, basis]
      simp [ket_apply, basisMap_apply, Prod.ext_iff])
  exact ((draws_output hR output).mono (by linarith) le_rfl).congr fun H x => by rw [truths_bits]; rfl

theorem draws_query : Draws (fun (H : Oracle) x => .pure (H x))
    (44 * Fintype.card Model.In + Model.queryCost + 2 ^ 11 * Fintype.card Model.Out) 0 :=
  draws_classical (z := fun H x => Sum.elim x (H x)) (Exactly.query (.refl _)).runs .inl .inr fun H x => by
    have answer (f : (Model.In → Bool) → Model.Out → Bool) :
        xorOracle f *ᵥ ket (Shared.Quantum.pad .inl x) = ket (Sum.elim x (f x)) := by
      rw [xorOracle, basisMap_mulVec_ket, Shared.Quantum.pad, overwrite_inl]; simp
    rw [onWires_refl]; exact answer H

end EKEX
