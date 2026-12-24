import NoQuantumKEM.Definitions.BlackBox
import NoQuantumKEM.Sanity.Circuits
import Shared.Probability.Fourier.Binary
import NoQuantumKEM.BlackBox.Reductions

/-!
# A reduction can use its adversary

A slip that crippled the reductions would make Corollary 11.2(b) easier, and the kernel would not notice. So we run two
well-known reductions in the model. The adversary is given `r` and `y`, and answers with the inner product of `r` and a
preimage of `y`. This is the case without errors of the Goldreich–Levin theorem.
-/

noncomputable section
namespace NoQuantumKEM.Sanity
open Matrix Finset Shared.Quantum
open Function (invFun)
open scoped Kronecker

variable {κ : ℕ}

/-! ## The adversary -/

/-- The pairs `(r, y)`. -/
abbrev Question (κ : ℕ) : Register := ⟨BitString κ × BitString κ⟩

/-- An answer bit, a question and a workspace. -/
abbrev PredictorSpace (κ : ℕ) : Register := ⟨Bool × Question κ × BitString κ⟩

/-- The inner product of `r` and a preimage of `y`. -/
def hardBit (F : LengthPreserving) (r y : BitString κ) : Bool := r ⬝ᵥ invFun (F κ) y = 1

/-- The adversary adds this bit to its answer. It also leaves a copy of `r` in its workspace. -/
def predictor (F : LengthPreserving) (κ : ℕ) : Op (PredictorSpace κ) :=
  basisMap fun (answer, (r, y), work) => (xor answer (hardBit F r y), (r, y), work + r)

/-- The same adversary as a channel. -/
def predict (F : LengthPreserving) (κ : ℕ) : Op (Question κ) → Op Bool :=
  channelOf (Work := ⟨BitString κ⟩) (predictor F κ) 0

theorem isUnitary_predictor (F : LengthPreserving) (κ : ℕ) : IsUnitary (predictor F κ) :=
  isIsometry_basisMap fun (_, (_, _), _) (_, (_, _), _) same => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg (·.2.1) same)
    simpa using same

theorem isChannel_predict (F : LengthPreserving) (κ : ℕ) : IsChannel (predict F κ) :=
  ((isUnitary_predictor F κ).mul (isIsometry_basisMap fun _ _ => by simp)).isChannel_traceRight

theorem predict_basisState (F : LengthPreserving) (r y : BitString κ) :
    predict F κ (basisState (r, y)) = basisState (hardBit F r y) := by
  refine (congrArg traceRight (conj_basisState ?_)).trans (traceRight_basisState _ ((r, y), r))
  simp only [predictor, ← mulVec_mulVec, basisMap_mulVec_ket, Bool.false_xor, zero_add]

/-! ## Asking for one bit after another -/

/-- A call with a classical parameter and challenge reaches the adversary for that parameter. -/
theorem callAdversary_basisState {Challenge : ℕ → Register} {A : ∀ κ, Op (Challenge κ) → Op Bool}
    (channel : ∀ κ, IsChannel (A κ)) {N : ℕ} (κ : Fin N) (c : Challenge κ) :
    callAdversary A (basisState ⟨κ, c⟩) = A κ (basisState c) := by
  refine (Fintype.sum_eq_single κ fun κ' other => ?_).trans (congrArg (A κ) ?_)
  · refine (congrArg (A κ') ?_).trans (channel κ').hasKraus.map_zero
    ext
    simp [blockDiag'_apply, basisState, ketbra_apply, ket_apply, other]
  · ext
    simp [blockDiag'_apply, basisState, ketbra_apply, ket_apply]

/-- The reduction remembers `y`, the bits of the preimage that it has found, and the `r` of its last question. -/
abbrev Notes (κ : ℕ) : Register := ⟨BitString κ × BitString κ × BitString κ⟩

/-- The bits that it has found, with the last answer included. -/
def found : Bool × Notes κ → BitString κ := fun (answer, _, bits, r) => bits + if answer then r else 0

/-- With `κ` calls to the adversary, and no query to `F`, a reduction inverts every `F` with certainty. -/
theorem reduction_uses_adversary (κ : ℕ) : ∃ R : Reduction Question κ,
    R.longestQuery = 0 ∧ R.cost = 2 * κ ∧ ∀ F, R.inversionProb F (predict F) = 1 := by
  have : Nonempty (QueryUpTo 0) := ⟨⟨0, 0, 0⟩⟩
  let askFor (i : Fin κ) : QueryChannel (QueryUpTo 0) (Bool × Notes κ) ((Σ κ' : Fin (κ + 1), Question κ') × Notes κ) :=
    compute fun s => (⟨Fin.last κ, Pi.single i 1, s.2.1⟩, s.2.1, found s, Pi.single i 1)
  refine ⟨⟨0, κ, Notes κ, fun y => (y, 0, 0), (List.finRange κ).map askFor, compute found⟩, rfl,
    by simp [Reduction.cost, askFor, Function.comp_def, two_mul], fun F => ?_⟩
  have round (i s) : onLeft (callAdversary (predict F)) ((askFor i).run (oracleOf F) (basisState s)) =
      basisState (hardBit F (Pi.single i 1) s.2.1, s.2.1, found s, Pi.single i 1) := by
    rw [run_compute, ← basisState_kronecker,
      (isChannel_callAdversary (isChannel_predict F ·)).hasKraus.onLeft_kronecker,
      callAdversary_basisState (isChannel_predict F)]
    exact (congrArg (· ⊗ₖ _) (predict_basisState F _ _)).trans (basisState_kronecker _ _)
  have bit (i : Fin κ) (y) :
      (if hardBit F (Pi.single i 1) y then Pi.single i 1 else 0 : BitString κ) = Pi.single i (invFun (F κ) y i) := by
    obtain h | h := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (invFun (F κ) y i) <;> simp [hardBit, h]
  have rounds (l : List (Fin κ)) (s) : ∃ last,
      (l.map askFor).foldl (fun ρ R => onLeft (callAdversary (predict F)) (R.run (oracleOf F) ρ)) (basisState s) =
        basisState last ∧ found last = found s + (l.map fun i => Pi.single i (invFun (F κ) s.2.1 i)).sum := by
    induction l generalizing s with
    | nil => exact ⟨s, rfl, (add_zero _).symm⟩
    | cons i l ih =>
      simp only [List.map_cons, List.foldl_cons, List.sum_cons, round, ← add_assoc, ← bit i]
      exact ih _
  refine (Law.ex_congr _ fun x => ?_).trans (Law.ex_const _ 1)
  obtain ⟨last, ends, bits⟩ := rounds (List.finRange κ) (false, F κ x, 0, 0)
  have preimage : found last = invFun (F κ) (F κ x) := by
    rw [bits, ← Fin.sum_univ_def, univ_sum_single]
    simp [found]
  simp only [← basisState.eq_1, ends, prob_compute, preimage, Function.invFun_eq ⟨x, rfl⟩, ite_true]

/-! ## Asking for all bits at once

This is the reduction of Adcock and Cleve. It asks about a superposition of all `r`, turns the answer into a sign, and
runs the adversary backwards to erase the copy of `r`. A Hadamard transform then gives the preimage. -/

/-- The Hadamard transform. -/
def hadamard (κ : ℕ) : Op (BitString κ) := of fun r x => bitSign (r ⬝ᵥ x) * uniformKet (BitString κ) r

theorem isUnitary_hadamard (κ : ℕ) : IsUnitary (hadamard κ) := by
  ext x x'
  have term (r) : star (hadamard κ r x) * hadamard κ r x' = (bitSign ((x + x') ⬝ᵥ r) * (2 ^ κ)⁻¹ : ℝ) := by
    have : (2 ^ κ : ℝ)⁻¹ = (√(2 ^ κ))⁻¹ * (√(2 ^ κ))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [this, dotProduct_comm, dotProduct_add, bitSign_add]
    simp [hadamard, uniformKet, mul_mul_mul_comm]
  have zero : x + x' = 0 ↔ x = x' := by rw [← ZModModule.sub_eq_add, sub_eq_zero]
  simp only [Matrix.mul_apply, conjTranspose_apply, term, ← Complex.ofReal_sum, ← sum_mul,
    Cube.sum_bitSign_dotProduct, zero]
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- Running the adversary forwards and backwards puts its answer in the sign. -/
theorem implements_signs (κ : ℕ) : QueryImplements (fun F => rewindingOracle 0 (κ + 1) (F, predictor F))
    (fun F => diagonal fun c : Question κ => (bitSign (c.1 ⬝ᵥ invFun (F κ) c.2) : ℂ)) 2 := by
  obtain ⟨forwards, backwards⟩ := implements_adversary PredictorSpace 0 κ.lt_succ_self
  have phase : IsUnitary (diagonal fun z : PredictorSpace κ => (bitSign z.1 : ℂ)) :=
    isUnitary_diagonal fun z => by simp
  have blank : IsIsometry (basisMap fun c : Question κ => (false, c, (0 : BitString κ))) :=
    isIsometry_basisMap fun _ _ => by simp
  have eigen {R : Type} [Fintype R] [DecidableEq R] (d : R → ℂ) (z) : diagonal d *ᵥ ket z = d z • ket z :=
    funext fun z' => by by_cases same : z' = z <;> simp [ket_apply, same]
  refine ((backwards.mul (forwards.const_mul phase)).comp fun F => (F, predictor F)).of_ancillas blank blank
    fun F => ext_ket fun (r, y) => ?_
  have answers : predictor F κ *ᵥ ket (false, (r, y), 0) = ket (hardBit F r y, (r, y), r) := by
    simp only [predictor, basisMap_mulVec_ket, Bool.false_xor, zero_add]
  simp only [← mulVec_mulVec, basisMap_mulVec_ket, answers, eigen, mulVec_smul]
  rw [← answers, mulVec_mulVec, isUnitary_predictor F κ, one_mulVec]
  rfl

/-- With one call to the adversary and one to its inverse, and no query to `F`, a reduction inverts every `F` with
certainty. -/
theorem reduction_rewinds_adversary (κ : ℕ) : ∃ R : RewindingReduction PredictorSpace κ,
    R.longestQuery = 0 ∧ R.cost ≤ 2 + κ ∧ ∀ F, R.inversionProb F (predictor F) = 1 := by
  have : Nonempty (QueryUpTo 0) := ⟨⟨0, 0, 0⟩⟩
  have start : IsIsometry (basisMap fun y : BitString κ => ((0 : BitString κ), y)) :=
    isIsometry_basisMap fun _ _ => congrArg Prod.snd
  obtain ⟨A, queries, run⟩ := implements_signs κ
    |>.mul_const (((isUnitary_hadamard κ).kronecker isUnitary_one).mul start)
    |>.const_mul ((isUnitary_hadamard κ).conjTranspose.kronecker isUnitary_one)
    |>.hasQueryChannel_traceRight
  have inverts (F y) : A.run (rewindingOracle 0 (κ + 1) (F, predictor F)) (basisState y) =
      basisState (invFun (F κ) y) := by
    refine (run F _).trans ((congrArg traceRight (conj_basisState ?_)).trans (traceRight_basisState _ y))
    have signs : (diagonal fun c : Question κ => (bitSign (c.1 ⬝ᵥ invFun (F κ) c.2) : ℂ)) *ᵥ
        tensor (hadamard κ *ᵥ ket 0) (ket y) = tensor (hadamard κ *ᵥ ket (invFun (F κ) y)) (ket y) :=
      funext fun (r, y') => by by_cases same : y' = y <;> simp [mulVec_diagonal, hadamard, ket_apply, same]
    simp only [← mulVec_mulVec, basisMap_mulVec_ket, ← tensor_ket, kronecker_mulVec_tensor, one_mulVec, signs]
    rw [mulVec_mulVec, isUnitary_hadamard κ, one_mulVec]
  refine ⟨⟨0, κ, A⟩, rfl, Nat.add_le_add_right queries κ, fun F => ?_⟩
  refine (Law.ex_congr _ fun x => ?_).trans (Law.ex_const _ 1)
  exact (congrArg _ (inverts F _)).trans ((expectation_basisState _ _).trans (ite_eq_left (Function.invFun_eq ⟨x, rfl⟩)))

end NoQuantumKEM.Sanity
