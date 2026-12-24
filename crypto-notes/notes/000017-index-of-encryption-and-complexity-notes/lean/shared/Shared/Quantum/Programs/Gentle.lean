import Shared.Quantum.Programs.Reuse
import Shared.Quantum.Programs.Each

/-! # Recording an answer, and erasing one

A program that answers almost certainly can be run, its answer used, and the program run backwards, with little harm to its input.
There are two uses: to write the answer down, and to erase a register that already holds it. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Assertion
open scoped Kronecker
variable [Model] {W β γ O T T' : Type} [Register W] [Register β] [Register γ] [Register O] [Register T] [Register T'] {c : ℝ}

/-- Runs `p` on the stored state and an input, applies `S` to another register according to the answer, and undoes `p`. -/
theorem Program.gently (p : Program (W × β) O) {S : O → Matrix T' T ℂ} (hS : Reads c fun _ => S) :
    ∃ (A : Type) (_ : Register A) (a₀ : A) (V : Oracle → Matrix (W × (β × A) × T') (W × β × T) ℂ)
      (E : Oracle → O → Ket β → Ket (β × A) → Op W), Runs (2 * p.cost + c) V ∧
      (∀ H t t' s s', pass (V H) (tensor t s) (tensor t' s') = ∑ o, braket s' (S o *ᵥ s) • E H o t t') ∧
      ∀ {H τ t o ε}, IsState τ → IsState t → p.Sends H ε (state τ ⊠ state t) (value o) →
        Steady (ε ^ 2) τ (E H o t (tensor t (ket a₀))) := by
  obtain ⟨A, _, a₀, M, zero, near⟩ := ((Program.keep (.second (α := Unit))).andThen p).measurement
  let N H o : Op (W × β × A) := (M.part H () o).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
  have runs := ((zero.append (W × β)).kronecker (runs_one (α := T))).andThen (M.use hS.snd).runs
  refine ⟨A, _, a₀, fun H => Matrix.of fun y x => ∑ o, N H o (y.1, y.2.1) (x.1, x.2.1, a₀) * S o y.2.2 x.2.2,
    fun H o t t' => pass (N H o) (tensor t (ket a₀)) t',
    ((runs.rewire (IsWiring.assoc.symm.trans (IsWiring.assoc.symm.prod .refl)) IsWiring.assoc.symm).mono
      (by simp [len_unit])).congr fun H => ?_, fun H t t' s s' => ?_, fun {H τ t o ε} hτ ht sends χ => ?_⟩
  · ext y x
    simp [N, mul_apply, Fintype.sum_prod_type (α₁ := (W × β) × A), Fintype.sum_prod_type (α₁ := W × β), append, one_apply, ket_apply,
      Matrix.sum_apply]
  · ext w w'
    have entry o : pass (N H o) (tensor t (ket a₀)) t' w w' = ∑ b', ∑ b, star (t' b') * N H o (w, b') (w', b, a₀) * t b :=
      Finset.sum_congr rfl fun _ _ => by simp [Fintype.sum_prod_type, ket_apply]
    have inner o : braket s' (S o *ᵥ s) = ∑ u', ∑ u, star (s' u') * (S o u' u * s u) := Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (braket _ _)]
    simp only [entry, inner, Finset.sum_mul_sum]
    rw [pass, of_apply, Fintype.sum_prod_type (α₂ := T')]
    simp only [Fintype.sum_prod_type (α₂ := T), of_apply, Finset.mul_sum, Finset.sum_mul, tensor_apply, star_mul]
    symm
    iterate 4 refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_)
    exact Finset.sum_congr rfl fun _ _ => by ring
  · -- The projector shortens `χ - τ`, and what it removes from `τ` is orthogonal to the result.
    have near := near (x := ()) (hτ.tensor ht) (by rw [state_tensor]; exact (Program.Sends.keep Split.takes_second).andThen sends)
    have P := M.isProjection H () o
    have rest := ht.tensor (isState_ket a₀)
    let lift (χ : Ket W) := tensor (tensor χ t) (ket a₀)
    calc normSq (pass (N H o) (tensor t (ket a₀)) (tensor t (ket a₀)) *ᵥ χ - τ)
      _ ≤ normSq (M.part H () o *ᵥ lift χ - lift τ) := by
        rw [← normSq_comp_equiv (_ - lift τ) (Equiv.prodAssoc _ _ _).symm, normSq_eq_sum_fst]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← norm₂_sq, ← one_mul ‖_‖₂, ← rest.norm₂_eq]
        refine pow_le_pow_left₀ (norm_nonneg _) (le_of_eq_of_le (congrArg _ ?_) (norm_braket_le _ _)) 2
        rw [Pi.sub_apply, pass_mulVec, ← mul_one (τ w), ← rest.braket_self, ← braket_smul_right, ← braket_sub_right]
        congr 1; ext b
        simp [N, lift, mulVec, dotProduct, Fintype.sum_prod_type, mul_assoc]
      _ = normSq (M.part H () o *ᵥ lift (χ - τ)) + normSq (lift τ - M.part H () o *ᵥ lift τ) := by
        rw [show M.part H () o *ᵥ lift χ - lift τ = M.part H () o *ᵥ lift (χ - τ) - (lift τ - M.part H () o *ᵥ lift τ) by
          simp only [lift, tensor_sub_left, mulVec_sub]; abel, normSq_sub, braket_mulVec_left, P.isHermitian.eq, mulVec_sub,
          mulVec_mulVec, P.mul_self]
        simp
      _ ≤ normSq (χ - τ) + ε ^ 2 := add_le_add
        ((norm₂_le_norm₂.1 (norm₂_projection_mulVec_le P _)).trans (by simp [lift, normSq_tensor, ht.normSq_eq])) (by simpa using near)

/-- **Many measurements of one state.** -/
theorem Program.scan (p : Program (W × β) O) (l : ℕ) :
    ∃ q : Program (W × (Fin l → β)) (Fin l → O), q.cost ≤ l * (2 * p.cost + 2 ^ 8 * len O) ∧
      ∀ H τ (t : Fin l → Ket β) (o : Fin l → O) (ε : Fin l → ℝ), IsState τ → (∀ i, IsState (t i)) →
        (∀ i, p.Sends H (ε i) (state τ ⊠ state (t i)) (value (o i))) →
          q.Sends H (2 * √(∑ i, ε i ^ 2)) (state τ ⊠ state (product t)) (value o) := by
  obtain ⟨A, _, a₀, V, E, runs, passes, steady⟩ := p.gently reads_copy
  obtain ⟨loop, cost, sends, -⟩ := runs.reuse l
  apply Program.exists_of
  · intro H τ t o ε hτ ht each
    have pad i : (Program.of (IsWiring.withUnit (α := β)).runs).Sends H 0 (state (t i)) (state (tensor (t i) (ket ()))) :=
      Program.sends_of_state _ (by rw [basisMap_equiv_mulVec]; ext; simp [ket_apply])
    have loop := sends H τ (fun i => tensor (t i) (ket ())) (fun i => tensor (tensor (t i) (ket a₀)) (ket (o i))) (ε · ^ 2) hτ
      (fun i => (ht i).tensor (isState_ket _)) (fun i => ((ht i).tensor (isState_ket _)).tensor (isState_ket _)) fun i => by
        rw [passes]
        simpa [basisMap_apply] using steady hτ (ht i) (each i)
    have read i : (Program.keep .second).Sends H 0 (state (tensor (tensor (t i) (ket a₀)) (ket (o i)))) (value (o i)) := by
      rw [state_tensor, state_ket]; exact .keep Split.takes_second
    rw [state_product, ← all_value]
    steps [Program.Sends.each pad, loop, Program.Sends.each read]
    simp
  · simpa using cost

/-- The uniform superposition of the states `φ h`. -/
def superposition {β : Type} (φ : O → Ket β) : Ket β := (((√(Fintype.card O))⁻¹ : ℝ) : ℂ) • ∑ h, φ h

omit [Model] in
theorem inv_sqrt_card_sq : star (((√(Fintype.card O))⁻¹ : ℝ) : ℂ) * (((√(Fintype.card O))⁻¹ : ℝ) : ℂ) = (Fintype.card O : ℂ)⁻¹ := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

omit [Model] in
theorem braket_superposition (φ ψ : O → Ket β) :
    braket (superposition φ) (superposition ψ) = (Fintype.card O : ℂ)⁻¹ * ∑ h, ∑ h', braket (φ h) (ψ h') := by
  rw [superposition, superposition, braket_smul_left, braket_smul_right, ← mul_assoc, inv_sqrt_card_sq, braket_sum_left]
  simp only [braket_sum_right]

omit [Model] in
theorem isState_superposition {φ : O → Ket β} (h : ∀ g g', braket (φ g) (φ g') = if g = g' then 1 else 0) : IsState (superposition φ) := by
  rw [IsState, normSq_eq_re, braket_superposition]
  simp [h]

/-- **Erasing what one can find.** If `p` finds `h` from the stored state and `t h`, then it removes `h` from a superposition of the
states `t h ⊗ |h⟩ ⊗ u h`. The states `u h` are orthogonal and are left alone, which keeps the errors for different `h` apart. -/
theorem Program.erase [Group O] (p : Program (W × β) O) (divide : Reads c fun _ (o : O) => basisMap (o⁻¹ * ·)) (l : ℕ) :
    ∃ q : Program (W × (Fin l → β × O × γ)) (W × (Fin l → β × γ)), q.cost ≤ l * (2 * p.cost + c) ∧
      ∀ H (t : O → Ket β) (u : O → Ket γ),
        (∀ τ ε, IsState τ → (∀ h, IsState (t h)) → (∀ h h', braket (u h) (u h') = if h = h' then 1 else 0) →
          (∀ h, p.Sends H ε (state τ ⊠ state (t h)) (value h)) →
          q.Sends H (2 * √l * ε) (state τ ⊠ all fun _ => state (superposition fun h => tensor (t h) (tensor (ket h) (u h))))
            (state τ ⊠ all fun _ => state (superposition fun h => tensor (t h) (u h)))) ∧
        ∀ E : γ → Prop, (∀ h y, ¬E y → u h y = 0) →
          q.Sends H 0 (anything ⊠ all fun _ => state (superposition fun h => tensor (t h) (tensor (ket h) (u h))))
            (anything ⊠ all fun _ => among fun y => E y.2) := by
  obtain ⟨A, _, a₀, V, E, runs, passes, steady⟩ := p.gently (divide.kronecker (runs_one (α := γ)).reads)
  obtain ⟨loop, cost, sends, stays⟩ := runs.reuse l
  let tidy : Program ((β × A) × O × γ) (β × γ) := 
    (Program.wire (β := (β × γ) × A × O) ((IsWiring.refl.prod .comm).trans .exchange)).andThen .fst
  apply Program.exists_of
  · refine fun H t u => ⟨fun τ ε hτ ht hu finds => ?_, fun F inside => ?_⟩
    · have loop := sends H τ (fun _ => superposition fun h => tensor (t h) (tensor (ket h) (u h)))
        (fun _ => superposition fun h => tensor (tensor (t h) (ket a₀)) (tensor (ket 1) (u h))) (fun _ => ε ^ 2) hτ
        (fun _ => isState_superposition fun h h' => by by_cases e : h = h' <;> simp [braket_tensor, hu, e, (ht h').braket_self])
        (fun _ => isState_superposition fun h h' => by by_cases e : h = h' <;> simp [braket_tensor, hu, e, (ht h').braket_self])
        fun _ => by
          simp only [superposition, pass_sum_smul, pass_sum_smul', ← Finset.smul_sum, smul_smul, passes, kronecker_mulVec_tensor,
            basisMap_mulVec_ket, one_mulVec, braket_tensor, hu, braket_ket_left, mul_comm _ (star _), inv_sqrt_card_sq]
          simpa [ket_apply, eq_inv_mul_iff_mul_eq] using Steady.mean fun h => steady hτ (ht h) (finds h)
      have tidies : tidy.Sends H (0 + 0) (state (superposition fun h => tensor (tensor (t h) (ket a₀)) (tensor (ket (1 : O)) (u h))))
          (state (superposition fun h => tensor (t h) (u h))) := by
        refine .andThen ?_ (Program.sends_fst _ (state (tensor (ket a₀) (ket 1))))
        rw [← state_tensor]
        refine Program.sends_of_state _ ?_
        rw [basisMap_equiv_mulVec]; ext y
        simp only [superposition, Function.comp, tensor_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => by
          change _ * (t h y.1.1 * ket a₀ y.2.1 * (ket 1 y.2.2 * u h y.1.2)) = _
          ring
      steps [loop, Program.Sends.each fun _ : Fin l => tidies.weaken (add_zero 0).le]
      simp [Real.sqrt_sq (finds 1).nonneg, mul_assoc]
    · have loop := stays H (superposition fun h => tensor (t h) (tensor (ket h) (u h))) (fun y => F y.2.2) fun ⟨b, o, y⟩ outside => by
        simp only [superposition, pass_sum_smul, ← tensor_ket b, ← tensor_ket o, passes, kronecker_mulVec_tensor, one_mulVec, braket_tensor,
          braket_ket_left, inside _ y outside, mul_zero, zero_smul, Finset.sum_const_zero, smul_zero]
      have tidies : tidy.Sends H (0 + 0) (among fun y => F y.2.2) (among fun y => F y.2) := by
        refine .andThen ?_ (Program.sends_fst _ (among fun _ => True))
        rw [among_and]
        exact Program.sends_among _ fun _ h => ⟨h, trivial⟩
      steps [loop, Program.Sends.each fun _ : Fin l => tidies.weaken (add_zero 0).le]
      simp
  · simpa [tidy] using cost

end Shared.Quantum
