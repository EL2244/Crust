import Shared.Quantum.Programs.Reversible

/-! # Signs and reflections -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity

/-- The Hadamard gate. -/
def hadamardOp : Op Bool := of fun y x => (((√2)⁻¹ : ℝ) : ℂ) * if y && x then -1 else 1

theorem inv_sqrt_two_mul_self : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; simp

variable [Model] {α : Type} [Register α] {c : ℝ} {s : ℕ}

theorem runs_oneQubit {M : Op (Fin 1 → Bool)} (h : ⟨1, M⟩ ∈ Model.gates) :
    Runs 1 fun _ => (of fun y x => M (fun _ => y) fun _ => x : Op Bool) :=
  have wiring : IsWiring (⟨fun b _ => b, fun x => x 0, fun _ => rfl, fun x => funext fun i => by fin_cases i; rfl⟩ :
      Bool ≃ (Fin 1 → Bool)) :=
    ⟨⟨fun _ => ⟨0, ()⟩, fun _ => (), fun _ => rfl, fun ⟨i, _⟩ => by fin_cases i; rfl⟩, fun _ _ => rfl⟩
  ((Exactly.gate h (.refl _)).congr fun _ => onWires_refl M).runs.rewire wiring wiring

theorem runs_hadamard : Runs 1 fun _ => hadamardOp :=
  (runs_oneQubit Model.hadamard).congr fun _ => Matrix.ext fun y x => by cases y <;> cases x <;> rfl

/-- Computes a truth value, applies diag(1, i) to it `k` times, and uncomputes it. -/
theorem runs_quarterTurns {f : α → Bool} (hf : HasCirc f s) (k : ℕ) :
    Runs (2 * s + 2 + k) fun _ => diagonal fun a => if f a then Complex.I ^ k else 1 := by
  obtain ⟨μ, y, i, ⟨ι, _, _, U, u, v, hU, eq⟩, hy⟩ := Recodes.test hf
  have turns : Exactly k fun _ => diagonal fun z : ι → Bool => if z (v i) then Complex.I ^ k else 1 := by
    have : oneQubit 1 0 0 Complex.I = diagonal fun x => if x 0 then Complex.I else 1 := Matrix.ext fun y x => by
      cases hy : y 0 <;> cases hx : x 0 <;> simp [oneQubit, diagonal_apply, funext_iff, Fin.forall_fin_one, hx, hy]
    induction k with
    | zero => simpa using Exactly.one
    | succ k ih =>
      refine ((ih.andThen (.gate Model.phase ⟨fun _ : Fin 1 => v i, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩)).mono
        (by simp)).congr fun _ => ?_
      simp only [this, onWires_diagonal, diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun z => ?_)
      change (if z (v i) then Complex.I else 1) * _ = _
      cases z (v i) <;> simp [pow_succ']
  refine (((hU.andThen turns).andThen hU.inverse).realizes_of_eq
    (fun _ => isUnitary_diagonal fun a => by split_ifs <;> simp) u u fun H => ext_ket fun a => ?_).runs.mono (by linarith)
  have diag {τ : Type} [Fintype τ] [DecidableEq τ] (d : τ → ℂ) (t : τ) : diagonal d *ᵥ ket t = d t • ket t :=
    funext fun x => by by_cases h : x = t <;> simp [ket_apply, h]
  simp only [← mulVec_mulVec, place, basisMap_mulVec_ket, eq, diag, mulVec_smul, pad_apply, hy]
  rw [← eq, mulVec_mulVec, IsIsometry.conjTranspose_mul (hU.isUnitary H), one_mulVec]

theorem runs_sign {f : α → Bool} (hf : HasCirc f s) : Runs (2 * s + 4) fun _ => diagonal fun a => if f a then -1 else 1 :=
  ((runs_quarterTurns hf 2).mono (by push_cast; linarith)).congr (by simp)

theorem reads_sign : Reads 4 fun _ (b : Bool) => (if b then -1 else 1 : Op Unit) :=
  ((runs_sign (s := 0) (f := fun p : Bool × Unit => p.1) (IsProj.hasCirc (by fun_prop))).mono (by simp)).congr fun _ => by
    ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp [controlled_apply]

/-- A controlled test for a given value, at one gate for each qubit each way. -/
theorem reads_zeroSign (a : α) :
    Reads (2 * len α + 2 ^ 6) fun _ (b : Bool) => (if b then 1 - (2 : ℂ) • proj (· = a) else 1 : Op α) := by
  have eq : HasCirc (fun p : Bool × α => decide (p.2 = a)) (len α) :=
    hasCirc_decide.2 ((hasCirc_eq_const a).comp_proj (f := Prod.snd) (by fun_prop))
  have fst : HasCirc (fun p : Bool × α => p.1) 0 := IsProj.hasCirc (by fun_prop)
  refine ((runs_sign (fst.boolOp (· && ·) eq)).mono (by push_cast; linarith)).congr fun _ => ?_
  ext ⟨b, y⟩ ⟨b', x⟩
  rcases eq_or_ne y x with rfl | h
  · by_cases h : y = a <;> cases b <;> cases b' <;> norm_num [controlled_apply, proj, h]
  · cases b <;> simp [controlled_apply, proj, h]

theorem runs_zeroSign (a : α) : Runs (2 * len α + 4) fun _ => 1 - (2 : ℂ) • ketbra (ket a) (ket a) :=
  (runs_sign (hasCirc_decide.2 (hasCirc_eq_const a))).congr fun _ => Matrix.ext fun y x => by
    rcases eq_or_ne y x with rfl | h
    · by_cases h : y = a <;> norm_num [ketbra_apply, ket_apply, h]
    · by_cases hx : x = a <;> simp_all [ketbra_apply, ket_apply]

/-- To reflect about a prepared state, undo the preparation, test all its qubits for zero, and prepare again. -/
theorem Creates.reflects {u : Ket α} (h : Creates c u) : Runs (14 * c + 2 * len α + 4) fun _ => 1 - (2 : ℂ) • ketbra u u := by
  obtain ⟨ι, _, _, U, v₀, v, card, hU, close⟩ := (Runs.realizes h).few_qubits
  have unit := Runs.isIsometry h (Classical.arbitrary _)
  have outer : ketbra u u = (of fun a _ => u a : Matrix α Unit ℂ) * (of fun a _ => u a : Matrix α Unit ℂ)ᴴ := by
    ext; simp [mul_apply, ketbra_apply]
  generalize (of fun a _ => u a : Matrix α Unit ℂ) = V at close unit outer
  have zero : ketbra (ket (pad v₀ (qubits ()))) (ket (pad v₀ (qubits ()))) = place v₀ * (place v₀)ᴴ := by
    ext; rw [mul_apply, Fintype.sum_unique, ket_def]; rfl
  have small {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq μ] {A : Matrix κ μ ℂ} (h : IsIsometry A) : A.opNorm ≤ 1 :=
    opNorm_le_one_iff.2 fun ψ => (h.norm₂_mulVec ψ).le
  refine (((hU.inverse.realizes.andThen (runs_zeroSign (pad v₀ (qubits ()))).realizes).andThen hU.realizes).restrict
    (c' := 4 * c) (isPadding_pad v) (isPadding_pad v) (fun _ => ?_) (by linarith [hU.nonneg]) fun H => ?_).runs.mono ?_
  · have : ketbra u u * ketbra u u = ketbra u u := by rw [mul_ketbra, ketbra_mulVec, h.isState.braket_self, one_smul]
    simp only [IsIsometry, two_smul, conjTranspose_sub, conjTranspose_add, conjTranspose_one, conjTranspose_ketbra, mul_sub,
      sub_mul, mul_add, add_mul, this, one_mul, mul_one]
    abel
  · calc _ = ((2 : ℂ) • ((place v * V * (place v * V)ᴴ - U H * place v₀ * (U H * place v₀)ᴴ) * place v)).opNorm := by
          change (_ * place v - place v * _).opNorm = _
          simp only [zero, outer, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            IsIsometry.mul_conjTranspose (hU.isUnitary H)]
          simp only [conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_sub,
            (isIsometry_place v).conjTranspose_mul, Matrix.mul_one, sub_sub_sub_cancel_left]
      _ ≤ 2 * (c * precision + c * precision) := by
          rw [opNorm_smul, show ‖(2 : ℂ)‖ = 2 by simp]
          refine mul_le_mul_of_nonneg_left ((opNorm_mul_le_left _ (small (isIsometry_place v))).trans ?_) zero_le_two
          refine (opNorm_mul_sub_mul_le (small (IsIsometry.mul (hU.isUnitary H) (isIsometry_place v₀)))
            ((opNorm_conjTranspose _).trans_le (small ((isIsometry_place v).mul unit)))).trans ?_
          rw [← conjTranspose_sub, opNorm_conjTranspose, opNorm_sub_comm]
          exact add_le_add (close H) (close H)
      _ = _ := by ring
  · rw [len_unit] at card
    rw [len_fun, len_bool]
    push_cast at card ⊢; linarith

theorem Creates.reflection {u : Ket α} (h : Creates c u) :
    Runs (2 ^ 6 * (c + len α + 1)) fun _ => 1 - (2 : ℂ) • ketbra u u :=
  h.reflects.mono (by linarith [Runs.nonneg h, (len α).cast_nonneg (α := ℝ)])

/-- A test for the state `u` is the reflection about |−⟩ ⊗ `u`. -/
theorem Creates.test {u : Ket α} (h : Creates c u) : Runs (2 ^ 6 * (c + len α + 1)) fun _ =>
    (of fun y a => (if y.1 then ketbra u u else 1 - ketbra u u : Op α) y.2 a : Matrix (Bool × α) α ℂ) := by
  refine (((((creates_ket true).andThen runs_hadamard).tensor h).reflects.rewire IsWiring.withUnit.symm .comm).hide
    (qubits_bool false) .unit ?_).mono ?_
  · rintro H ⟨b, y⟩ - a
    have half := inv_sqrt_two_mul_self
    have real : (starRingEnd ℂ) (((√2)⁻¹ : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hadamardOp]
    generalize (((√2)⁻¹ : ℝ) : ℂ) = r at half real
    cases b <;> simp [ketbra_apply, one_apply, real] <;> linear_combination 2 * u y * (starRingEnd ℂ) (u a) * half
  · rw [len_prod, len_bool]
    push_cast; linarith [Runs.nonneg h, (len α).cast_nonneg (α := ℝ)]

end Shared.Quantum
