import EkexMemory.Fingerprint.Copies

/-! # The swap test

Exchange a target with one of `w` references, or with itself, in superposition, and test whether the control is still uniform. Equal
states always pass. A target that is orthogonal to the references passes with probability `1 / (w + 1)`. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open scoped Kronecker
variable [Model] (β : Type) [Register β]

/-- The circuit of one test. What passes is the mean of the `w + 1` exchanged states. -/
theorem one_test (w : ℕ) : ∃ p : Program (Fin (w + 1) → β) Bool, p.cost ≤ (w + 1) * (len β + 69000000) ∧ ∀ H ψ,
    outcomeProb (p.op H *ᵥ ψ) (·.1 = true) = normSq (∑ j : Fin (w + 1), fun x => ψ (x ∘ Equiv.swap 0 j)) / (w + 1) ^ 2 := by
  obtain ⟨C, _, e, short, uniform, exchanges⟩ : ∃ (C : Type) (_ : Register C) (e : C ≃ Fin (w + 1)), len C = w + 1 ∧
      Creates (2 ^ 20 * (w + 1)) (uniformKet C) ∧
      Reads ((w + 1) * len β) fun _ (j : C) => basisMap fun x : Fin (w + 1) → β => x ∘ Equiv.swap 0 (e j) :=
    ⟨Hot (Fin (w + 1)), inferInstance, .refl _, len_hot.trans (Fintype.card_fin _), (creates_uniform (ι := Fin (w + 1))).mono (by simp),
      Reads.mono (reads_exchange (α := β) (0 : Fin (w + 1))) (by simp)⟩
  have size : Fintype.card C = w + 1 := (Fintype.card_congr e).trans (Fintype.card_fin _)
  obtain ⟨V, runs, result⟩ : ∃ V : Matrix ((Bool × C) × (Fin (w + 1) → β)) (Fin (w + 1) → β) ℂ, (Runs ((w + 1) * (len β + 69000000)) fun _ => V) ∧
      ∀ ψ c x, (V *ᵥ ψ) ((true, c), x) = uniformKet C c * ((Fintype.card C : ℂ)⁻¹ * ∑ j : Fin (w + 1), ψ (x ∘ Equiv.swap 0 j)) := by
    refine ⟨_, ((((uniform.append (Fin (w + 1) → β)).andThen IsWiring.comm.runs).andThen exchanges).andThen (uniform.test.kronecker runs_one)).mono
      (by rw [short]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) w]), fun ψ c x => ?_⟩
    have exchange (j : Fin (w + 1)) (χ : Ket (Fin (w + 1) → β)) : basisMap (fun x : Fin (w + 1) → β => x ∘ Equiv.swap 0 j) *ᵥ χ =
        fun x => χ (x ∘ Equiv.swap 0 j) := basisMap_equiv_mulVec ((Equiv.swap 0 j).arrowCongr (.refl β)) χ
    simp only [← mulVec_mulVec, append_mulVec, basisMap_equiv_mulVec, kronecker_one_mulVec, controlled_mulVec, exchange]
    change (ketbra _ _ *ᵥ _) c = _
    rw [ketbra_mulVec, ← inv_sqrt_card_sq, ← e.sum_comp]
    simp only [braket_def, uniformKet, tensor_apply, Function.comp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp; ring
  refine ⟨.withOutput runs _ IsWiring.assoc.symm, le_rfl, fun H ψ => ?_⟩
  rw [outcomeProb_eq_sum_fst, Fintype.sum_bool]
  simp only [outcomeProb_true, Bool.false_eq_true, outcomeProb_false, add_zero]
  trans normSq (tensor (uniformKet C) ((Fintype.card C : ℂ)⁻¹ • ∑ j : Fin (w + 1), fun x => ψ (x ∘ Equiv.swap 0 j)))
  · exact congrArg normSq (funext fun (y : C × (Fin (w + 1) → β)) => (result ψ y.1 y.2).trans (by
      rw [tensor_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]))
  · rw [normSq_tensor, isState_uniformKet.normSq_eq, normSq_smul, norm_inv, Complex.norm_natCast, size]
    push_cast; field_simp

/-- The gates and the error of `s` tests with `w` references each. -/
def testCost (s w : ℕ) (length : ℝ) : ℝ := s * (w + 1) * (length + 70000000)
@[inherit_doc testCost] def testError (s w : ℕ) : ℝ := (√(w + 1))⁻¹ ^ s

theorem swap_test {s : ℕ} (pos : 0 < s) (w : ℕ) : ∃ p : Program ((Fin s → β) × (Fin (s * w) → β)) Bool,
    p.cost ≤ testCost s w (len β) ∧ ∀ H, (∀ φ, p.Sends H 0 (copies s (state φ) ⊠ copies (s * w) (state φ)) (value true)) ∧
      ∀ P Q : Assertion β, P.op * Q.op = 0 → p.Sends H (testError s w) (copies s P ⊠ copies (s * w) Q) (value false) := by
  obtain ⟨test, cost, passes⟩ := one_test β w
  have join H (P Q : Assertion β) : (Program.wire (IsWiring.uncons (n := w)).symm).Sends H 0 (P ⊠ copies w Q)
      (all fun i => if i = 0 then P else Q) := Program.sends_wire _ fun _ _ => (Fin.prod_univ_succ _).trans (by simp [Fin.succ_ne_zero]; rfl)
  have every : Computes (2 ^ 10 * s) fun y : Fin s → Bool => decide (y = fun _ => true) :=
    ⟨_, HasCirc.of_bits fun _ => (hasCirc_eq_const fun _ => true).congr fun v => by simp [bit_bool], by
      have : (1 : ℝ) ≤ s := by exact_mod_cast pos
      simp only [len_fun, len_bool, Fintype.card_fin]; push_cast; linarith⟩
  have count : (0 : ℝ) < w + 1 := by positivity
  apply Program.exists_of
  · refine fun H => ⟨fun φ => ?_, fun P Q orthogonal => ?_⟩
    · have accepts : test.Sends H 0 (all fun i => if i = 0 then state φ else state φ) (value true) := by
        simp only [ite_self, ← state_product]
        refine .of_state le_rfl (le_of_eq ?_)
        have total := outcomeProb_add_not (test.op H *ᵥ product fun _ => φ) (·.1 = true)
        have same (j : Fin (w + 1)) : (fun x : Fin (w + 1) → β => product (fun _ => φ) (x ∘ Equiv.swap 0 j)) = product fun _ => φ :=
          funext fun x => Equiv.prod_comp (Equiv.swap 0 j) fun i => φ (x i)
        simp only [passes, same, (test.runs.isIsometry H).normSq_mulVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at total
        rw [← Nat.cast_smul_eq_nsmul ℂ, normSq_smul, Complex.norm_natCast, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at total
        rw [zero_mul, norm₂_eq_sqrt, value, not_among, Program.normSq_part_among, ← Real.sqrt_zero]
        exact congrArg _ (by linarith)
      have decides : ((Program.of every.runs).andThen (.keep .second)).Sends H (0 + 0) (copies s (value true)) (value true) := by
        simpa only [copies, all_value, decide_true] using (every.sends (H := H) fun _ => true).andThen (.keep Split.takes_second)
      steps [sends_group s w (state φ), sends_zip s (state φ) (copies w (state φ)), Program.Sends.each fun _ : Fin s => join H (state φ) (state φ),
        Program.Sends.each fun _ : Fin s => accepts, decides]
      simp
    · have rejects : test.Sends H (√(w + 1))⁻¹ (all fun i => if i = 0 then P else Q) (among (¬· = true)) := by
        refine .of_norm_le (by positivity) fun ψ hψ => ?_
        -- After the exchange with `j`, only register `j` satisfies `P`. So the exchanged states are orthogonal.
        have placed (j : Fin (w + 1)) : (all fun i => if i = j then P else Q).Holds fun x => ψ (x ∘ Equiv.swap 0 j) := funext fun x =>
          (Fintype.sum_equiv ((Equiv.swap 0 j).arrowCongr (.refl β)) _ _ fun y => congrArg (· * ψ (y ∘ Equiv.swap 0 j))
            (Fintype.prod_equiv (Equiv.swap 0 j) _ _ fun i => by simp [Equiv.swap_apply_eq_iff])).trans (congrFun hψ (x ∘ Equiv.swap 0 j))
        have long (j : Fin (w + 1)) : normSq (fun x => ψ (x ∘ Equiv.swap 0 j)) = normSq ψ := normSq_comp_equiv ψ ((Equiv.swap 0 j).arrowCongr (.refl β))
        rw [← Real.sqrt_inv]
        refine norm₂_le_sqrt_mul (le_of_eq ?_)
        simp only [not_among, Program.normSq_part_among, not_not, passes]
        rw [normSq_sum_of_orthogonal _ _ fun i _ j _ ne => by
          rw [← placed i, ← placed j, braket_mulVec_left, (Assertion.isProjection _).isHermitian.eq, mulVec_mulVec,
            show (all fun l => if l = i then P else Q).op * (all fun l => if l = j then P else Q).op = 0 from (tensorPi_mul _ _).trans
              (Matrix.ext fun x y => Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ne, orthogonal]))]
          simp]
        simp only [long, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
        field_simp
      have decides : ((Program.of every.runs).andThen (.keep .second)).Sends H (0 + 0) (among fun y : Fin s → Bool => ∃ i, ¬y i = true)
          (value false) := by
        refine .andThen ?_ (.keep (Split.takes_second (P := among fun _ => True)))
        rw [value, among_and]
        exact Program.sends_among _ fun y ⟨i, hi⟩ => ⟨trivial, decide_eq_false fun e => hi (congrFun e i)⟩
      steps [sends_group s w Q, sends_zip s P (copies w Q), Program.Sends.each fun _ : Fin s => join H P Q, Program.Sends.some fun _ : Fin s => rejects, decides]
      simp [testError]
  · have one : (s : ℝ) ≤ s * (w + 1) := le_mul_of_one_le_right (Nat.cast_nonneg s) (by simp)
    count_gates
    simp only [Program.cost_each, Program.cost_wire, Fintype.card_fin, testCost]
    linarith [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α := ℝ) s), Nat.cast_nonneg (α := ℝ) s]

end EkexMemory
