import Shared.Quantum.Programs.Reflection

/-! # Arbitrary phases from a finite set of gates

To multiply by a number `z` of modulus one, put ancillas in uniform superposition and multiply by ±1 or ±i, depending on their
value, so that the mean factor is very nearly `-z/2`. The ancillas then return to zero with that amplitude. One round of
amplitude amplification turns an amplitude of modulus ½ into one of modulus 1. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity

namespace Phase

theorem sum_cons {M : Type} [AddCommMonoid M] {n : ℕ} (f : Bool → (Fin n → Bool) → M) :
    ∑ t : Fin (n + 1) → Bool, f (t 0) (Fin.tail t) = ∑ t, f true t + ∑ t, f false t :=
  ((Fin.consEquiv fun _ => Bool).symm.sum_comp fun p => f p.1 p.2).trans (by simp [Fintype.sum_prod_type])

/-- A sign with a given mean, from `n` fair bits. Each bit either settles the sign or passes to the next binary digit. -/
theorem exists_sign {Q : Type} [Bits Q] (cheap : ∀ g : Q → Bool, HasCirc g 5) (n : ℕ) (r : Q → ℝ) (hr : ∀ q, |r q| ≤ 1) :
    ∃ f : Q × (Fin n → Bool) → Bool, HasCirc f (8 * n) ∧ ∀ q, |∑ t, (if f (q, t) then -1 else 1) - 2 ^ n * r q| ≤ 2 := by
  induction n generalizing r with
  | zero =>
    refine ⟨fun _ => false, IsProj.hasCirc (by fun_prop), fun q => ?_⟩
    have := abs_le.1 (hr q)
    simpa using abs_le.2 (⟨by linarith, by linarith⟩ : -2 ≤ 1 - r q ∧ 1 - r q ≤ 2)
  | succ n ih =>
    obtain ⟨f, hf, mean⟩ := ih (fun q => 2 * r q - if r q < 0 then -1 else 1) fun q => by
      have := abs_le.1 (hr q)
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨fun p => if p.2 0 then decide (r p.1 < 0) else f (p.1, Fin.tail p.2), ?_, fun q => ?_⟩
    · exact (HasCirc.ifThenElse (u := 0) (IsProj.hasCirc (by simp only [Bool.decide_eq_true]; fun_prop))
        ((cheap fun q => decide (r q < 0)).comp_proj (by fun_prop)) (hf.comp_proj (by fun_prop))).mono
        (by rw [len_bool]; omega)
    · refine le_trans (le_of_eq (congrArg _ ?_)) (mean q)
      rw [sum_cons fun b t => if (if b then decide (r q < 0) else f (q, t)) then (-1 : ℝ) else 1]
      by_cases h : r q < 0 <;> simp [h] <;> ring

/-- One round of amplitude amplification, from an amplitude near `-z/2`. -/
theorem amplify {T : Type} [Fintype T] [DecidableEq T] {B : Op T} (hB : IsUnitary B) {s : Ket T} (hs : IsState s) {z : ℂ}
    (hz : ‖z‖ = 1) : ‖(B * ((1 - (2 : ℂ) • ketbra s s) * (Bᴴ * ((1 - (2 : ℂ) • ketbra s s) * B)))) *ᵥ s - z • s‖₂ ≤
      4 * ‖2 * braket s (B *ᵥ s) + z‖ := by
  have bound := norm_braket_le s (B *ᵥ s)
  have back : braket s (Bᴴ *ᵥ s) = star (braket s (B *ᵥ s)) := by rw [star_braket, braket_mulVec_left]
  have undo : Bᴴ *ᵥ B *ᵥ s = s := by rw [mulVec_mulVec, IsIsometry.conjTranspose_mul hB, one_mulVec]
  have redo : B *ᵥ Bᴴ *ᵥ s = s := by rw [mulVec_mulVec, IsIsometry.mul_conjTranspose hB, one_mulVec]
  rw [IsIsometry.norm₂_mulVec hB, hs.norm₂_eq] at bound
  generalize hm : braket s (B *ᵥ s) = m at bound back
  have near : |2 * ‖m‖ - 1| ≤ ‖2 * m + z‖ := by simpa [hz] using abs_norm_sub_norm_le (2 * m) (-z)
  have sq : (((2 * ‖m‖ + 1) * (2 * ‖m‖ - 1) : ℝ) : ℂ) = 4 * (m * star m) - 1 := by
    rw [show m * star m = (‖m‖ : ℂ) ^ 2 from Complex.mul_conj' m]; push_cast; ring
  calc _ = ‖(((2 * ‖m‖ + 1) * (2 * ‖m‖ - 1) : ℝ) : ℂ) • B *ᵥ s - (2 * m + z) • s‖₂ := by
        simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, ketbra_mulVec, mulVec_sub, mulVec_smul, undo, redo,
          hm, back, hs.braket_self, sq]
        exact congrArg _ (funext fun t => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    _ ≤ (2 * ‖m‖ + 1) * |2 * ‖m‖ - 1| + ‖2 * m + z‖ := by
        refine (norm₂_sub_le _ _).trans ?_
        rw [norm₂_smul, norm₂_smul, IsIsometry.norm₂_mulVec hB, hs.norm₂_eq, mul_one, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ _ := by nlinarith [abs_nonneg (2 * ‖m‖ - 1)]

variable [Model] {X : Type} [Register X]

/-- A circuit that returns its `n + 1` ancillas to zero with an amplitude near `-z/2`. -/
theorem exists_half (cheap : ∀ g : X × Bool → Bool, HasCirc g 5) (n : ℕ) {z : X → ℂ} (hz : ∀ x, ‖z x‖ = 1) :
    ∃ B : X → Op (Fin (n + 1) → Bool), Reads (18 * n + 9) (fun _ => B) ∧
      ∀ x, ‖2 * B x (fun _ => false) (fun _ => false) + z x‖ ≤ 4 * (1 / 2) ^ n := by
  obtain ⟨f, hf, mean⟩ := exists_sign cheap n (fun q => if q.2 then -(z q.1).im else -(z q.1).re) fun q => by
    split_ifs <;> rw [abs_neg, ← hz q.1]
    exacts [Complex.abs_im_le_norm _, Complex.abs_re_le_norm _]
  let d (x : X) (b : Bool) (t : Fin n → Bool) : ℂ := (if b then Complex.I else 1) * ((if f ((x, b), t) then -1 else 1 : ℝ) : ℂ)
  have D : Reads (16 * n + 7) fun _ x => diagonal fun t : Fin (n + 1) → Bool => d x (t 0) (Fin.tail t) := by
    refine (((runs_sign (hf.comp_proj (f := fun p : X × (Fin (n + 1) → Bool) => ((p.1, p.2 0), Fin.tail p.2))
      (by fun_prop))).andThen (runs_quarterTurns (s := 0) (f := fun p => p.2 0) (IsProj.hasCirc (by fun_prop)) 1)).mono
      (by push_cast; linarith)).congr fun _ => ?_
    ext ⟨x, t⟩ ⟨x', t'⟩
    by_cases h : x = x' <;> by_cases ht : t = t' <;> simp [controlled_apply, d, h, ht, apply_ite Complex.ofReal]
  have hadamards := (Runs.pi fun _ : Fin (n + 1) => runs_hadamard).reads (X := X)
  refine ⟨_, ((hadamards.andThen D).andThen hadamards).mono (by simp; linarith), fun x => ?_⟩
  calc _ = ‖(((1 / 2) ^ n : ℝ) : ℂ) * (((∑ t, (if f ((x, false), t) then -1 else 1) - 2 ^ n * -(z x).re : ℝ) : ℂ) +
        ((∑ t, (if f ((x, true), t) then -1 else 1) - 2 ^ n * -(z x).im : ℝ) : ℂ) * Complex.I)‖ := by
        have entry (w : ℂ) : (((√2)⁻¹ : ℝ) : ℂ) ^ (n + 1) * (w * (((√2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) = 2⁻¹ ^ (n + 1) * w := by
          rw [← inv_sqrt_two_mul_self, mul_pow]; ring
        have one : (1 / 2 : ℂ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [mul_apply]
        simp only [diagonal_mul, tensorPi_apply, hadamardOp, of_apply, Bool.false_and, Bool.and_false, Bool.false_eq_true,
          ite_false, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, entry]
        rw [← Finset.mul_sum, sum_cons (d x)]
        simp only [d, ← Finset.mul_sum, ← Complex.ofReal_sum, ite_true, Bool.false_eq_true, ite_false]
        generalize ∑ t, (if f ((x, true), t) then (-1 : ℝ) else 1) = a
        generalize ∑ t, (if f ((x, false), t) then (-1 : ℝ) else 1) = b
        congr 1; push_cast
        linear_combination -((z x).re + (z x).im * Complex.I) * one - Complex.re_add_im (z x)
    _ ≤ (1 / 2) ^ n * (2 + 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        exact add_le_add (mean (x, false)) (mean (x, true))
    _ = _ := by ring

theorem runs_diagonal (cheap : ∀ g : X × Bool → Bool, HasCirc g 5) {n : ℕ} (hn : precision = (1 / 2) ^ n) {z : X → ℂ}
    (hz : ∀ x, ‖z x‖ = 1) : Runs (58 * n + 55) fun _ => diagonal z := by
  obtain ⟨B, hB, half⟩ := exists_half cheap n hz
  let t₀ : Fin (n + 1) → Bool := fun _ => false
  have blank : Blank t₀ := fun j => qubits_bool false j.2
  obtain ⟨W, hW, close⟩ : ∃ W : X → Op (Fin (n + 1) → Bool), Reads (58 * n + 39) (fun _ => W) ∧
      ∀ x, ‖W x *ᵥ ket t₀ - z x • ket t₀‖₂ ≤ 16 * precision := by
    have R := (runs_zeroSign t₀).reads (X := X)
    refine ⟨_, ((((hB.andThen R).andThen hB.conjTranspose).andThen R).andThen hB).mono ?_, fun x =>
      (amplify (hB.isIsometry (Classical.arbitrary _) x) (isState_ket t₀) (hz x)).trans ?_⟩
    · rw [len_fun, len_bool, Fintype.card_fin]; push_cast; linarith
    · rw [braket_ket_left, mulVec_ket, hn]; linarith [half x]
  have pos : 0 ≤ 16 * precision := by linarith [precision_pos]
  refine ((Runs.realizes hW).restrict (c' := 16) blank.isPadding blank.isPadding (fun _ => isUnitary_diagonal hz)
    (by norm_num) fun _ => (opNorm_le_iff_sq pos).2 fun v => ?_).runs.mono (by linarith)
  rw [norm₂_sq, norm₂_sq, normSq_eq_sum_fst, normSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc _ = normSq (v x • (W x *ᵥ ket t₀ - z x • ket t₀)) := congrArg _ <| funext fun t => by
        rw [mul_basisMap, mulVec_ket, mulVec, dotProduct, Fintype.sum_eq_single x]
        · simp [controlled_apply, basisMap_apply, ket_apply, mul_comm]
        · exact fun y hy => by simp [controlled_apply, basisMap_apply, hy.symm]
    _ ≤ _ := by
        rw [normSq_smul, mul_comm, ← norm₂_sq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm₂_nonneg _) (close x) 2) (sq_nonneg _)

end Phase

/-- **Any phases on two qubits,** at fewer than 2¹⁷ gates. -/
theorem reads_phases [Model] {z : Bool → Bool → ℂ} (hz : ∀ b x, ‖z b x‖ = 1) : Reads 125000 fun _ b => diagonal (z b) := by
  refine ((Phase.runs_diagonal (X := Bool × Bool) (n := 2100) (fun g => ?_) (by rw [precision]) fun p => hz p.1 p.2).mono
    (by norm_num)).congr fun _ => ?_
  · have given (b : Bool) : HasCirc (fun p : (Bool × Bool) × Bool => g ((p.1.1, p.1.2), b)) (0 + 0 + 1) :=
      HasCirc.boolOp (s := 0) (t := 0) (f := fun p : (Bool × Bool) × Bool => p.1.1) (g := fun p => p.1.2) (fun x y => g ((x, y), b))
        (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
    exact ((HasCirc.ifThenElse (u := 0) (p := fun p : (Bool × Bool) × Bool => p.2 = true)
      (IsProj.hasCirc (by simp only [Bool.decide_eq_true]; fun_prop)) (given true) (given false)).mono
      (by rw [len_bool])).congr (by rintro ⟨p, _ | _⟩ <;> rfl)
  · ext ⟨b, y⟩ ⟨b', x⟩
    by_cases h : b = b' <;> simp [controlled_apply, diagonal_apply, h]

end Shared.Quantum
