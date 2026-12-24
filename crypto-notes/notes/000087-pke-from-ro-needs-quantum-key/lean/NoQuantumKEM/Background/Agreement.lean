import NoQuantumKEM.Background.Algorithms

/-!
# The probability of finding the encapsulated key

Here `bob` is the joint state of the key and the ciphertext, and a decoder is a channel from ciphertexts to keys. The
two may come from runs with different oracles.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder

variable {Key Ciphertext : Register} {α : Type} {bob bob' : Op (Key × Ciphertext)} {decoder : Op Ciphertext → Op Key}

/-- The probability that the decoder outputs Bob's key. -/
def agreement (bob : Op (Key × Ciphertext)) (decoder : Op Ciphertext → Op Key) : ℝ :=
  ∑ K, expectation (proj (· = K)) (decoder (branch bob K))

theorem recovery_eq {Q : Type} [Fintype Q] [DecidableEq Q] (A : QueryChannel Q Unit (Key × Ciphertext))
    (B : QueryChannel Q Ciphertext Key) (O : Op Q) : recovery A B O = agreement (A.run O 1) (B.run O) := rfl

/-- It is the probability that two registers hold the same value. -/
theorem agreement_eq (bob : Op (Key × Ciphertext)) (decoder : Op Ciphertext → Op Key) :
    agreement bob decoder = expectation (proj fun K : Key × Key => K.2 = K.1) (onRight decoder bob) := by
  simp only [agreement, expectation_proj, Fintype.sum_prod_type, ← branch_onRight, branch_apply]

theorem agreement_mem_Icc (hbob : IsDensity bob) (h : IsChannel decoder) : agreement bob decoder ∈ Set.Icc 0 1 := by
  have density := h.onRight.isDensity hbob
  rw [agreement_eq]
  exact ⟨expectation_nonneg (isEffect_proj _).posSemidef density.posSemidef,
    (isEffect_proj _).expectation_le_one density⟩

theorem abs_agreement_sub_le (hbob : IsDensity bob) (hbob' : IsDensity bob') (h : IsChannel decoder) :
    |agreement bob decoder - agreement bob' decoder| ≤ traceDist bob bob' := by
  rw [agreement_eq, agreement_eq]
  exact ((isEffect_proj _).abs_expectation_sub_le (h.onRight.isDensity hbob) (h.onRight.isDensity hbob')).trans
    (h.onRight.traceDist_le _ _)

theorem agreement_sum (bob : Op (Key × Ciphertext)) (s : Finset α) (decoder : α → Op Ciphertext → Op Key) :
    agreement bob (fun c => ∑ a ∈ s, decoder a c) = ∑ a ∈ s, agreement bob (decoder a) := by
  simp only [agreement, expectation_sum_right]
  exact sum_comm

theorem agreement_smul (bob : Op (Key × Ciphertext)) (p : ℝ) (decoder : Op Ciphertext → Op Key) :
    agreement bob (fun c => p • decoder c) = p * agreement bob decoder := by
  simp only [agreement, expectation_smul_right, mul_sum]

theorem agreement_averageState (bob : Op (Key × Ciphertext)) (μ : Law α) (decoder : α → Op Ciphertext → Op Key) :
    agreement bob (fun c => averageState μ (decoder · c)) = μ.ex fun a => agreement bob (decoder a) := by
  simp only [agreement, expectation_averageState, Law.ex_sum]

/-- One algorithm can play Bob, run the decoder, and accept if they agree. -/
theorem isAcceptance_agreement {X Y : Register} [AddCommGroup Y] {bob : (X → Y) → Op (Key × Ciphertext)}
    {decoder : (X → Y) → Op Ciphertext → Op Key} {q r : ℕ} (hbob : StateCosts bob q) (h : Costs decoder r) :
    IsAcceptance (fun H => agreement (bob H) (decoder H)) (q + r) :=
  ((hbob.andThen (h.onRight Key)).isAcceptance _).congr fun _ => (agreement_eq _ _).symm

end NoQuantumKEM
