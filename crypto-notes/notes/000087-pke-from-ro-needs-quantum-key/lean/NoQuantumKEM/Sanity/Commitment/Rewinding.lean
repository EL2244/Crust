import NoQuantumKEM.Sanity.Commitment
import NoQuantumKEM.Sanity.GoldreichLevin

/-!
# The commitment has a reduction that rewinds

It asks about a superposition of all `r`, turns the answer into a sign, and runs the adversary backwards, as in
`GoldreichLevin`. Here the adversary is arbitrary, and can err.
-/

noncomputable section
namespace NoQuantumKEM.Sanity
open Filter Matrix Finset Shared Shared.Quantum
open scoped Kronecker

section
variable {κ : ℕ} {T Aux : Type} [Fintype T] [DecidableEq T] [Fintype Aux] [DecidableEq Aux]

/-- Turn the basis state `clean` into `asked`. -/
def load (clean asked : T) : Op T := basisMap (Equiv.swap clean asked)

/-- The sign of the answer, or of its opposite. -/
def phase (b : Bool) : Op (Bool × T) := diagonal fun z => (bitSign (xor b z.1) : ℂ)

/-- Load a question, run `U`, apply the sign, and undo the rest. -/
def kickback (U : Op (Bool × T)) (clean asked : Bool × T) (b : Bool) : Op (Bool × T) :=
  load clean asked * (Uᴴ * (phase b * U) * load clean asked)

theorem isUnitary_load (clean asked : T) : IsUnitary (load clean asked) := isIsometry_basisMap (Equiv.injective _)

theorem isUnitary_phase (b : Bool) : IsUnitary (phase (T := T) b) := isUnitary_diagonal fun z => by simp

/-- The amplitude that returns to `clean` is the bias of the answer. -/
theorem kickback_clean {U : Op (Bool × T)} (unitary : IsUnitary U) (clean asked : Bool × T) (b : Bool) (s : ZMod 2) :
    bitSign s * kickback U clean asked b clean clean =
      (2 * outcomeProb (U *ᵥ ket asked) (·.1 = xor b (s = 1)) - 1 : ℝ) := by
  have entry : kickback U clean asked b clean clean = braket (U *ᵥ ket asked) (phase b *ᵥ U *ᵥ ket asked) := by
    rw [← braket_ket_left clean (kickback U clean asked b · clean), ← mulVec_ket]
    simp only [kickback, load, ← mulVec_mulVec, braket_mulVec_right (basisMap _), braket_mulVec_right Uᴴ,
      conjTranspose_basisMap, Equiv.symm_swap, basisMap_mulVec_ket, Equiv.swap_apply_left, conjTranspose_conjTranspose]
  have state := unitary.isState_mulVec (isState_ket asked)
  generalize U *ᵥ ket asked = ψ at entry state ⊢
  rw [entry, ← state.normSq_eq, outcomeProb_eq, normSq, braket_def, mul_sum, mul_sum, ← sum_sub_distrib,
    Complex.ofReal_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [phase, mulVec_diagonal, mul_left_comm (star _), Complex.star_def, Complex.conj_mul', bitSign_zmod]
  by_cases s = 1 <;> cases b <;> cases z.1 <;> simp [*] <;> ring

/-- Apply `V r a` in superposition over all `r`, and then the Hadamard transform. -/
theorem hadamard_amplitude (V : BitString κ → Aux → Op T) (φ : Ket Aux) (clean : T) (x : BitString κ) (a : Aux) :
    ((hadamard κ)ᴴ ⊗ₖ (1 : Op (Aux × T)) *ᵥ (controlled fun r => controlled (V r)) *ᵥ
        tensor (uniformKet (BitString κ)) (tensor φ (ket clean))) (x, a, clean) =
      φ a * ((∑ r, bitSign (r ⬝ᵥ x) * V r a clean clean) / Fintype.card (BitString κ)) := by
  have spread (r) : ((controlled fun r => controlled (V r)) *ᵥ
      tensor (uniformKet (BitString κ)) (tensor φ (ket clean))) (r, a, clean) =
        uniformKet (BitString κ) r * φ a * V r a clean clean := by
    simp only [controlled_mulVec, tensor_apply]
    simp [mulVec, dotProduct, ket_apply, mul_comm, mul_left_comm]
  have weight (r) : star (uniformKet (BitString κ) r) * uniformKet (BitString κ) r =
      (Fintype.card (BitString κ) : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_uniformKet_sq r, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  simp only [kronecker_one_mulVec, spread]
  rw [mulVec, dotProduct, sum_div, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [conjTranspose_apply, hadamard, of_apply, star_mul', Complex.star_def, Complex.conj_ofReal, div_eq_mul_inv,
    ← weight r, Complex.star_def]
  ring

end

/-- Twice the advantage of `U` in predicting `⟨r, x⟩ + b` from the question `asked r`, for a uniform `r`. -/
def edge {κ : ℕ} {T : Type} [Fintype T] [DecidableEq T] (U : Op (Bool × T)) (asked : BitString κ → Bool × T)
    (x : BitString κ) (b : Bool) : ℝ :=
  (unif (BitString κ)).ex fun r => 2 * outcomeProb (U *ᵥ ket (asked r)) (·.1 = xor b (innerBit r x)) - 1

/-- The reduction of Adcock and Cleve finds `x` with the square of that number as its probability. -/
theorem exists_rewinding_inverter (T : ℕ → Register) (κ : ℕ) (asked : BitString κ → Bool → BitString κ → Bool × T κ) :
    ∃ R : RewindingReduction (fun κ => ⟨Bool × T κ⟩) κ, R.cost ≤ 2 + κ ∧
      ∀ F (U : ∀ κ, Op (Bool × T κ)), (∀ κ, IsUnitary (U κ)) →
        ((unif (BitString κ)).ex fun x => (unif Bool).ex fun b => edge (U κ) (asked (F κ x) b) x b ^ 2) ≤
          R.inversionProb F U := by
  obtain ⟨forwards, backwards⟩ := implements_adversary (fun κ => ⟨Bool × T κ⟩) 0 κ.lt_succ_self
  obtain ⟨clean⟩ : Nonempty (Bool × T κ) := inferInstance
  let before (y : BitString κ) :=
    tensor (uniformKet (BitString κ)) (tensor (tensor (uniformKet Bool) (ket y)) (ket clean))
  have start : IsIsometry (of fun p y => before y p) := by
    ext y y'
    refine (show braket (before y) (before y') = _ from ?_)
    simp [before, braket_tensor, isState_uniformKet.braket_self, ket_apply, one_apply, eq_comm]
  have middle (r) (a : Bool × BitString κ) :
      QueryImplements (rewindingOracle (Space := fun κ => ⟨Bool × T κ⟩) 0 (κ + 1))
        (fun k => kickback (k.2 κ) clean (asked a.2 a.1 r) a.1) 2 :=
    ((backwards.mul (forwards.const_mul (isUnitary_phase a.1))).mul_const (isUnitary_load _ _)).const_mul
      (isUnitary_load _ _)
  obtain ⟨A, queries, run⟩ := (QueryImplements.controlled fun r => QueryImplements.controlled (middle r))
    |>.mul_const start
    |>.const_mul ((isUnitary_hadamard κ).conjTranspose.kronecker isUnitary_one)
    |>.hasQueryChannel_traceRight
  refine ⟨⟨0, κ, A⟩, Nat.add_le_add_right queries κ, fun F U unitary => Law.ex_mono _ fun x => ?_⟩
  let after := (hadamard κ)ᴴ ⊗ₖ (1 : Op ((Bool × BitString κ) × Bool × T κ)) *ᵥ
    (controlled fun r => controlled fun a : Bool × BitString κ => kickback (U κ) clean (asked a.2 a.1 r) a.1) *ᵥ
      before (F κ x)
  have ends := run (F, U) (ketbra (ket (F κ x)) (ket (F κ x)))
  simp only [conj_ketbra, ← mulVec_mulVec, mulVec_ket, of_apply] at ends
  have amplitude (b) : after (x, (b, F κ x), clean) = uniformKet Bool b * edge (U κ) (asked (F κ x) b) x b := by
    simp only [after, before]
    rw [hadamard_amplitude]
    simp only [kickback_clean (unitary κ), tensor_apply, ket_self, mul_one, edge, ex_unif, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_natCast, innerBit]
  calc _ = ∑ b, ‖after (x, (b, F κ x), clean)‖ ^ 2 := by
        simp only [amplitude, norm_mul, mul_pow, norm_uniformKet_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          ex_unif Bool, ← mul_sum, div_eq_inv_mul]
    _ ≤ outcomeProb after (F κ ·.1 = F κ x) := by
        rw [outcomeProb_eq, ← sum_filter, ← sum_image (g := fun b => (x, (b, F κ x), clean))
          (f := fun z => ‖after z‖ ^ 2) fun _ _ _ _ => by simp]
        exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun _ _ => by simp) fun _ _ _ => sq_nonneg _
    _ = expectation (proj (F κ · = F κ x)) (traceRight (ketbra after after)) := by
        rw [expectation_proj_traceRight, expectation_proj_ketbra]
    _ = _ := congrArg _ ends.symm

/-- **The commitment has a rewinding reduction**, for all functions and all unitary adversaries. -/
theorem commitment_hasRewindingReduction (allowed : LengthPreserving → Prop) :
    HasRewindingReduction allowed commitment := fun c width => by
  let blank (κ : ℕ) : Qubits (width κ) := fun _ => false
  choose R cost inverts using fun κ => exists_rewinding_inverter
    (fun κ => ⟨(commitment κ).Challenge × Qubits (width κ)⟩) κ fun y b r => (false, ((), r, y, b), blank κ)
  refine ⟨R, .mono (by fun_prop) cost, fun F U _ unitary breaks => not_negligible_of_frequently (c := 2 * c)
    ((breaks.and_eventually (eventually_gt_atTop 0)).mono fun κ ⟨wins, pos⟩ =>
      lt_of_lt_of_le ?_ (inverts κ F U unitary))⟩
  have mean : 2 * (commitment κ).guessProb (oracleOf F) (channelOf (U κ) (blank κ)) - 1 = (unif (BitString κ)).ex
      fun x => (unif Bool).ex fun b => edge (U κ) (fun r => (false, ((), r, F κ x, b), blank κ)) x b := by
    rw [commitment_guessProb F (isChannel_channelOf (unitary κ) (blank κ))]
    simp only [edge, Law.ex_sub, Law.ex_const_mul, Law.ex_const, channelOf, basisState, conj_ketbra,
      expectation_proj_traceRight, expectation_proj_ketbra, ← mulVec_mulVec, basisMap_mulVec_ket]
  refine lt_of_lt_of_le ?_ ((Law.ex_sq_le _ _).trans (Law.ex_mono _ fun x => Law.ex_sq_le _ _))
  have small : (0 : ℝ) < 1 / κ ^ c := by positivity
  rw [← mean, pow_mul', ← one_pow 2, ← div_pow]
  exact pow_lt_pow_left₀ (by linarith) small.le two_ne_zero

end NoQuantumKEM.Sanity
