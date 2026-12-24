import NumberPartitioning.Background.Quantum.BlockEncodings

/-!
# Amplitude amplification, and matrices given by their entries

If the entries of an isometry `V` on `n` qubits can be had as amplitudes, then guessing the output and forgetting the input
gives a block encoding of `V / 2 ^ n`. A round of amplitude amplification turns `sin θ • V` into `sin 3θ • V`, so `n + 1`
rounds remove the small factor.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Function Shared.Quantum Real
open Complexity (HasCirc IsProj)
open Fintype (card)

/-! ## One round -/

section
variable {α β : Type} [Fintype α] [Fintype β] {A B V : Matrix α β ℂ}

/-- `V` preserves lengths on the complement of its kernel. -/
def IsPartialIsometry (V : Matrix α β ℂ) : Prop := V * Vᴴ * V = V

theorem IsPartialIsometry.of_isometry [DecidableEq β] (h : IsIsometry V) : IsPartialIsometry V := by
  rw [IsPartialIsometry, Matrix.mul_assoc, h.conjTranspose_mul, Matrix.mul_one]

theorem IsPartialIsometry.opNorm_le_one (h : IsPartialIsometry V) : V.opNorm ≤ 1 := by
  have idempotent : (Vᴴ * V)ᴴ * (Vᴴ * V) = Vᴴ * V := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc V, h]
  have square := congrArg opNorm idempotent
  rw [opNorm_conjTranspose_mul_self, opNorm_conjTranspose_mul_self] at square
  by_contra large
  exact (lt_self_pow₀ (one_lt_pow₀ (not_le.1 large) two_ne_zero) one_lt_two).ne' square

/-- The effect of one round of amplitude amplification. -/
def tripled (A : Matrix α β ℂ) : Matrix α β ℂ := (3 : ℂ) • A - (4 : ℂ) • (A * Aᴴ * A)

theorem IsPartialIsometry.tripled_smul (h : IsPartialIsometry V) (c : ℝ) :
    tripled ((c : ℂ) • V) = ((3 * c - 4 * c ^ 3 : ℝ) : ℂ) • V := by
  simp only [tripled, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h, ← sub_smul]
  congr 1
  simp
  ring

theorem opNorm_tripled_sub_le (hA : A.opNorm ≤ 1) (hB : B.opNorm ≤ 1) :
    (tripled A - tripled B).opNorm ≤ 15 * (A - B).opNorm := by
  have hA' : Aᴴ.opNorm ≤ 1 := by rwa [opNorm_conjTranspose]
  have hB' : Bᴴ.opNorm ≤ 1 := by rwa [opNorm_conjTranspose]
  have two := opNorm_mul_sub_mul_le (A := A) (B' := Bᴴ) hB hA'
  have three := opNorm_mul_sub_mul_le (A := A * Aᴴ) (B' := B) (opNorm_mul_le_one hB hB') hA
  rw [← conjTranspose_sub, opNorm_conjTranspose] at two
  have split := opNorm_sub_le ((3 : ℂ) • (A - B)) ((4 : ℂ) • (A * Aᴴ * A - B * Bᴴ * B))
  rw [opNorm_smul, opNorm_smul, smul_sub, smul_sub, sub_sub_sub_comm, Complex.norm_ofNat, Complex.norm_ofNat] at split
  exact split.trans (by linarith)

end

/-- The amplitude that `n + 1` rounds raise to exactly 1. -/
def faint (n : ℕ) : ℝ := sin (π / 2 / 3 ^ (n + 1))

theorem abs_faint_le (n : ℕ) : |2 ^ n * faint n| ≤ 1 := by
  have angle : |faint n| ≤ π / 2 / 3 ^ (n + 1) := abs_sin_le_abs.trans (abs_of_pos (by positivity)).le
  rw [abs_mul, abs_of_pos (by positivity)]
  calc 2 ^ n * |faint n| ≤ 3 ^ n * (π / 2 / 3 ^ (n + 1)) := by gcongr; norm_num
    _ = π / 6 := by rw [pow_succ]; field_simp; norm_num
    _ ≤ 1 := by linarith [pi_le_four]

namespace BlockEncoded
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {G : Set QGate} [Sufficient G]
  {A V : Op (ι → Bool)} {s : ℕ} {ε : ℝ}

/-- Run the circuit forwards, backwards and forwards again, with reflections about the clean ancillas in between. -/
protected theorem tripled (h : BlockEncoded G A s) : BlockEncoded G (tripled A) (69 * s + 29) := by
  obtain ⟨κ, _, _, C, size, rfl⟩ := h
  have run : BlockEncoded G C.op _ := of_implementable (C.implementable (a := 0) C.depthAtMost_length)
  have test : HasCirc (fun z : ι ⊕ κ → Bool => decide ((fun k => z (.inr k)) = fun _ => false)) (2 * card κ) :=
    (HasCirc.decideEq (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop)) (IsProj.const _).hasCirc).mono (by simp)
  have flipClean := of_implementable (implementable_signOracle (G := G) Sufficient.contains test)
  have flipOthers := of_implementable (implementable_signOracle (G := G) Sufficient.contains test.not)
  refine (((((run.mul flipClean).mul run.conjTranspose).mul flipOthers).mul run).hide.mono (by omega)).congr ?_
  have unitary := C.isUnitary_op (Sufficient.invertible (G := G)).unitary
  rw [corner, corner, submatrix_eq_mul, submatrix_eq_mul]
  generalize hE : basisMap (fun x : ι → Bool => Sum.elim x fun _ : κ => false) = E
  have clean : E * Eᴴ = diagonal fun z : ι ⊕ κ → Bool => if (fun k => z (.inr k)) = fun _ => false then 1 else 0 := by
    ext z' z
    rw [← hE, ← Sum.elim_comp_inl_inr z', ← Sum.elim_comp_inl_inr z]
    generalize z' ∘ Sum.inl = x', z' ∘ Sum.inr = v', z ∘ Sum.inl = x, z ∘ Sum.inr = v
    by_cases h' : v' = fun _ => false <;> by_cases h : v = fun _ => false <;>
      simp [Matrix.mul_apply, basisMap_apply, diagonal_apply, Sum.elim_eq_iff, h, h', Ne.symm]
  have first : (diagonal fun z : ι ⊕ κ → Bool => if decide ((fun k => z (.inr k)) = fun _ => false) then (-1 : ℂ) else 1) =
      1 - (2 : ℂ) • (E * Eᴴ) := by
    rw [clean, ← diagonal_smul, ← diagonal_one, diagonal_sub]
    exact congrArg diagonal (funext fun z => by by_cases h : (fun k => z (.inr k)) = fun _ => false <;> norm_num [h])
  have second : (diagonal fun z : ι ⊕ κ → Bool => if !decide ((fun k => z (.inr k)) = fun _ => false) then (-1 : ℂ) else 1) =
      (2 : ℂ) • (E * Eᴴ) - 1 := by
    rw [clean, ← diagonal_smul, ← diagonal_one, diagonal_sub]
    exact congrArg diagonal (funext fun z => by by_cases h : (fun k => z (.inr k)) = fun _ => false <;> norm_num [h])
  have undo (M : Matrix (ι ⊕ κ → Bool) (ι → Bool) ℂ) : C.opᴴ * (C.op * M) = M ∧ C.op * (C.opᴴ * M) = M := by
    simp only [← Matrix.mul_assoc, unitary.conjTranspose_mul, unitary.mul_conjTranspose, Matrix.one_mul, and_self]
  have isometry : Eᴴ * E = 1 := hE ▸ isIsometry_basisMap fun _ _ eq => (Sum.elim_eq_iff.1 eq).1
  have cancel (M : Op (ι → Bool)) : Eᴴ * (E * M) = M := by rw [← Matrix.mul_assoc, isometry, Matrix.one_mul]
  rw [first, second]
  simp only [tripled, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, undo, isometry, cancel]
  module

/-! ## Many rounds -/

/-- Each round triples the angle, and multiplies the size and the error by a constant. -/
theorem rounds {θ : ℝ} (h : BlockEncoded G A s) (pos : 1 ≤ s) (hV : IsPartialIsometry V)
    (close : (A - (sin θ : ℂ) • V).opNorm ≤ ε) :
    ∀ r : ℕ, ∃ B, BlockEncoded G B (128 ^ r * s) ∧ (B - (sin (3 ^ r * θ) : ℂ) • V).opNorm ≤ 15 ^ r * ε
  | 0 => ⟨A, by simpa using h, by simpa only [pow_zero, one_mul] using close⟩
  | r + 1 => by
    obtain ⟨B, hB, near⟩ := h.rounds pos hV close r
    have nonzero : 1 ≤ 128 ^ r * s := Nat.mul_pos (by positivity) pos
    refine ⟨tripled B, hB.tripled.mono (by rw [pow_succ', mul_assoc]; omega), ?_⟩
    have small : ((sin (3 ^ r * θ) : ℂ) • V).opNorm ≤ 1 := by
      rw [opNorm_smul, Complex.norm_real]
      exact mul_le_one₀ (abs_sin_le_one _) (opNorm_nonneg _) hV.opNorm_le_one
    rw [pow_succ', mul_assoc, sin_three_mul, ← hV.tripled_smul, pow_succ' (15 : ℝ), mul_assoc]
    exact (opNorm_tripled_sub_le hB.opNorm_le_one small).trans (by linarith)

/-- Guess the output, multiply by the entry of the matrix, and forget the input. -/
theorem guess {M : Op (ι → Bool)} (h : BlockEncoded G (diagonal fun z : ι ⊕ ι → Bool => M (z ∘ .inr) (z ∘ .inl)) s) :
    BlockEncoded G ((2 ^ card ι : ℂ)⁻¹ • M) (s + 13 * card ι) := by
  have wiring : HasCirc (fun z : ι ⊕ ι → Bool => Sum.elim (fun i => z (.inr i)) fun i => z (.inl i)) 0 :=
    IsProj.hasCirc (by fun_prop)
  have swap := of_implementable (implementable_inPlace (G := G) Sufficient.contains wiring wiring Sum.elim_comp_inl_inr)
  refine ((swap.mul h).average.mono (by simp; omega)).congr ?_
  ext y x
  simp [mul_diagonal, basisMap_apply, Sum.elim_eq_iff, ite_and, div_eq_inv_mul]

/-- **A matrix from its entries.** If the entries of `V`, scaled down a little, can be had as amplitudes to within `ε`, then
`V` has a block encoding whose size and error are larger by a factor that depends only on the number of qubits. -/
theorem of_entries {M : Op (ι → Bool)} (h : BlockEncoded G (diagonal fun z : ι ⊕ ι → Bool => M (z ∘ .inr) (z ∘ .inl)) s)
    (pos : 1 ≤ s) (hV : IsPartialIsometry V) (close : (M - ((2 ^ card ι * faint (card ι) : ℝ) : ℂ) • V).opNorm ≤ ε) :
    ∃ B, BlockEncoded G B (128 ^ (card ι + 1) * (s + 13 * card ι)) ∧ (B - V).opNorm ≤ 15 ^ (card ι + 1) * ε := by
  have scaled : ((2 ^ card ι : ℂ)⁻¹ • M - (faint (card ι) : ℂ) • V).opNorm ≤ ε := by
    have factor : (faint (card ι) : ℂ) = (2 ^ card ι : ℂ)⁻¹ * ((2 ^ card ι * faint (card ι) : ℝ) : ℂ) := by simp
    rw [factor, mul_smul, ← smul_sub, opNorm_smul, norm_inv, norm_pow, Complex.norm_ofNat]
    exact (mul_le_of_le_one_left (opNorm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))).trans close
  obtain ⟨B, hB, near⟩ := h.guess.rounds (by omega) hV scaled (card ι + 1)
  rw [mul_div_cancel₀ _ (by positivity), sin_pi_div_two, Complex.ofReal_one, one_smul] at near
  exact ⟨B, hB, near⟩

/-- The mean of an amplitude over some of the qubits. -/
theorem average_diagonal {φ : (ι ⊕ κ → Bool) → ℂ} (h : BlockEncoded G (diagonal φ) s) :
    BlockEncoded G (diagonal fun x => (∑ v, φ (Sum.elim x v)) / 2 ^ card κ) (s + 3 * card κ) :=
  h.average.congr (Matrix.ext fun y x => by by_cases eq : y = x <;> simp [diagonal_apply, Sum.elim_eq_iff, eq])

end BlockEncoded
end NumberPartitioning
