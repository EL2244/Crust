import QuantumOracleQueries.Background.AlgebraicGates.Blocks
import QuantumOracleQueries.Background.Compiling

/-!
# Two circuits with a known block

The first has any matrix as its block, provided that each entry is an average of phases, scaled down by the dimension. It guesses
a row of the matrix and a term of the average in superposition, applies the phase of that term, and exchanges the row with the
column. The second is the round of amplification.
-/

noncomputable section
namespace QuantumOracleQueries.BlockEncoding
open Matrix Function Complexity Shared.Quantum

section Operators
variable {ι ρ : Type}

/-- Exchanges the first two of three registers. -/
def exchange (z : ι ⊕ ι ⊕ ρ → Bool) : ι ⊕ ι ⊕ ρ → Bool :=
  Sum.elim (fun i => z (.inr (.inl i))) (Sum.elim (fun i => z (.inl i)) fun j => z (.inr (.inr j)))

theorem involutive_exchange : Involutive (exchange (ι := ι) (ρ := ρ)) := fun z => by ext (_ | _ | _) <;> rfl

variable [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- The circuit for the matrix whose entry in row `y` and column `x` is made of the phases `phase y x r`. -/
def encoder (phase : (ι → Bool) → (ι → Bool) → (ρ → Bool) → ℂ) : Op (ι ⊕ ι ⊕ ρ → Bool) :=
  onWires Embedding.inr (hadamardTransform (ι ⊕ ρ)) * basisMap exchange *
    diagonal (fun z => phase (fun i => z (.inr (.inl i))) (fun i => z (.inl i)) fun j => z (.inr (.inr j))) *
    onWires Embedding.inr (hadamardTransform (ι ⊕ ρ))

/-- **Each entry of its block is the average of the phases, divided by the dimension.** -/
theorem block_encoder (phase : (ι → Bool) → (ι → Bool) → (ρ → Bool) → ℂ) (y x : ι → Bool) :
    block (encoder phase) y x = (2 ^ Fintype.card ι)⁻¹ * ((∑ r, phase y x r) / 2 ^ Fintype.card ρ) := by
  -- All amplitudes of the uniform superposition are one number `c`.
  obtain ⟨c, uniform, square⟩ : ∃ c : ℂ, uniformKet (ι ⊕ ρ → Bool) = (fun _ => c) ∧
      star c * c = (2 ^ Fintype.card ι)⁻¹ * (2 ^ Fintype.card ρ)⁻¹ := by
    refine ⟨((√(Fintype.card (ι ⊕ ρ → Bool)))⁻¹ : ℝ), rfl, ?_⟩
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp [pow_add, mul_comm]
  calc block (encoder phase) y x = braket (ket y) (block (encoder phase) *ᵥ ket x) := by rw [braket_ket_left, mulVec_ket]
    _ = ∑ y', ∑ x', ∑ r, star (ket y y' * c) * (phase y' x' r * (ket x x' * c)) := by
      simp only [braket_block, encoder, ← mulVec_mulVec]
      rw [braket_mulVec_right, conjTranspose_onWires, conjTranspose_hadamardTransform, onWires_inr_sideBySide,
        onWires_inr_sideBySide, hadamardTransform_mulVec_zeros, uniform, basisMap_mulVec_of_involutive involutive_exchange]
      simp only [braket_def, sum_sumElim, Function.comp_apply, mulVec_diagonal]
      rfl
    _ = ∑ r, star c * c * phase y x r := by
      rw [Finset.sum_eq_single y (fun _ _ h => by simp [ket_of_ne h]) (by simp),
        Finset.sum_eq_single x (fun _ _ h => by simp [ket_of_ne h]) (by simp)]
      exact Finset.sum_congr rfl fun r _ => by simp only [ket_self, one_mul]; ring
    _ = _ := by rw [← Finset.mul_sum, square]; ring

end Operators

/-! ## Both circuits can be written in polynomial time -/

variable {α : Type} {e : α → Tree} {ι ρ : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  [∀ a, Fintype (ρ a)] [∀ a, DecidableEq (ρ a)] [∀ a, Coded (ρ a)]

/-- The encoder, if its phases are powers of `i` whose exponents are computed in polynomial time. -/
theorem compiles_encoder {φ : ∀ a, (ι a → Bool) → (ι a → Bool) → (ρ a → Bool) → ℕ} (hι : Listed e ι) (hρ : Listed e ρ)
    (hφ : PTime (ext e fun a => ((ι a → Bool) × (ι a → Bool)) × (ρ a → Bool)) fun p => φ p.1 p.2.1.1 p.2.1.2 p.2.2) :
    Compiles e (fun a => encoder fun y x r => Complex.I ^ φ a y x r) Empty.elim := by
  have qubits := hι.sum (hι.sum hρ)
  have guess : Compiles e (fun a => onWires (Embedding.inr : _ ↪ ι a ⊕ _) (hadamardTransform (ι a ⊕ ρ a))) Empty.elim :=
    (Compiles.hadamardTransform (hι.sum hρ)).onWires qubits (.lam (hι.sum hρ) PTime.var.inr)
  have swap : Compiles e (fun a => basisMap (exchange (ι := ι a) (ρ := ρ a))) Empty.elim :=
    .basisMap qubits (by unfold exchange; ptime) fun _ => involutive_exchange
  exact ((guess.mul swap).mul (.phase qubits (by ptime))).mul guess

/-- A round of amplification. -/
theorem compiles_amplified {V : ∀ a, Op (ι a ⊕ ρ a → Bool)} (hV : Compiles e V Empty.elim) :
    Compiles e (fun a => amplified (V a)) Empty.elim := by
  have hρ := hV.listed.of_sum_right
  have mark : Compiles e (fun a => markClean (ι a) (ρ a)) Empty.elim :=
    (Compiles.phase (f := fun _ z => if ∀ k, z (.inr k) = false then 2 else 0) hV.listed (by ptime)).congr fun a => by
      simp only [markClean, pow_ite, Complex.I_sq, pow_zero]
  have minus : Compiles e (fun a => (-1 : Op (ι a ⊕ ρ a → Bool))) Empty.elim :=
    (Compiles.phase (f := fun _ _ => 2) hV.listed (.const 2)).congr fun a => by
      rw [Complex.I_sq, ← diagonal_one, diagonal_neg]
  exact (minus.mul ((((hV.mul mark).mul hV.conjTranspose).mul mark).mul hV)).congr fun a => by
    rw [amplified, Matrix.neg_mul, Matrix.one_mul]

end QuantumOracleQueries.BlockEncoding
