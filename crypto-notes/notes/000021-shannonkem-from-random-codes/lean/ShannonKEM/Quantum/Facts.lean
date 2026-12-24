import ShannonKEM.Bridge.Sampler
import ShannonKEM.Bridge.Security
import ShannonKEM.Correctness.Interpolation
import ShannonKEM.Correctness.Levels
import ShannonKEM.Quantum.Facts.WorstMessage
/-!
# What the quantum proof takes from the classical part

The bias of the sampler, the rejection rate of the overlap test, the failure bound, and circuits for
an encryption and its pre-key.
-/
noncomputable section
namespace ShannonKEM.KEM
open Sum Params Correctness

namespace Bridge
variable {P : Params} {Y : ParameterSet} {gates queries : ℕ}

theorem encrypt_circuit (theorems : (withParams Y P).Theorems) (room : 8 ≤ P.t ∧ P.ℓA ≤ 128)
    (X : P.Implementation) (fits : Y.encryptionGates + 2 ^ 20 < gates ∧ Y.encryptionQueries ≤
    queries) : P.HasHashCircuit gates queries encrypt := by
  intro h
  let _ : Transform.KeyLength := ⟨0⟩
  obtain ⟨C, admissible, same⟩ := exists_coding theorems room X
  obtain ⟨M, circuit, cost, run⟩ : (general P).EncryptionCost h
      (Y.encryptionGates + 2 ^ 20 + Y.encryptionQueries * h + 1) :=
    (theorems.encryption_circuit admissible).1 0 h
  obtain ⟨N, circuit', cost', run'⟩ := rewire (κ := P.KeyPosition ⊕ Fin 256 ⊕ Fin P.m) layout
    circuit ((fun i => inl (inl i)) ⧺ (fun i => inl (inr i)) ⧺ inr)
  refine ⟨N, circuit', (cost' h).trans_le (cost.trans ?_), fun H pk x m => (run' H _ m).trans ?_⟩
  · have := Nat.mul_le_mul_right h fits.2
    omega
  · refine (congrArg (· ∘ layout) ?_).trans (comp_position_layout _)
    refine (congrArg (M.run H · m) ?_).trans
      ((run H _ _ x m).trans (encrypt_eq H same.toSameCode pk x))
    funext i
    rcases i with i | i | i <;> rfl

/-- The chain, and one more query. -/
theorem preKey_circuit (fits : 256 * P.κ + 2 ≤ gates ∧ P.κ < queries) :
    P.HasHashCircuit gates queries preKey := by
  intro h
  let input (a : P.Hash × P.PublicKey × P.Point) := a.2.1 ⧺ a.2.2
  have seed : HasV (vec input) fun a => a.2.1 ∘ inl := fun i => .inl ⟨inl (inl i), rfl⟩
  have point : HasV (vec input) fun a => a.2.2 := fun i => .inl ⟨inr i, rfl⟩
  have computes : Gates.Comp (fun a => a.1) h (0 + h + P.κ * (256 + h)) (vec input)
      fun a => preKey a.1 a.2.1 a.2.2 := by
    refine Gates.Comp.chain seed point _ _ fun V up _ total =>
      .call (Gates.has_inp 5 0 (fun i => up (seed i)) total fun i => up (point i)) fun V' _ block =>
      .out fun i => ?_
    have inside : 0 + i.1 < 1088 := by omega
    simpa only [preKey, slice, coins, stream, chainSum_eq, Nat.div_eq_of_lt inside] using!
      Gates.has_bit block ((0 + i) % 1088)
  obtain ⟨M, circuit, cost, run⟩ := computes.top (inl (inl 0))
  refine ⟨M, circuit, cost.trans ?_, fun H pk x => run (H, pk, x)⟩
  have := Nat.mul_le_mul_right h fits.2
  rw [Nat.succ_mul] at this
  rw [Nat.mul_add]
  omega

/-- The numbers that go into the facts. -/
abbrev FactsFit (P : Params) (Y : ParameterSet) (s : ℚ) (d : ℕ) : Prop :=
  RejectionFits P s ∧ BiasFits P P.slots (2 ^ 340) ∧
    (CodeFits P ∧ 512 ≤ P.digestGates ∧ P.ℓA ≤ 128) ∧
  (Y.encryptionGates + 2 ^ 20 < 8 * d ∧ Y.encryptionQueries ≤ d / 980) ∧ P.κ ≤ 2 ^ 13

theorem facts {L : QuantumLevel} {s : ℚ} (theorems : (withParams Y L.params).Theorems)
    (fields : L.params.code.Fit) (rejection : Slots.RejectionBound (L.params.k + L.params.k)
    L.params.ℓA L.params.t L.params.overlap s) (failures : L.params.WorstMessageRarelyFails
    (2 ^ 9 / 2 ^ L.lam)) (numbers : FactsFit L.params Y s L.d) : L.Facts := by
  obtain ⟨rejected, bias, ⟨code, digest, vectors⟩, encryption, chain⟩ := numbers
  obtain ⟨X, -⟩ := hasImplementation (decoderIsAdmissible fields code) digest
  have close := sampler_close bias
  rw [Nat.cast_pow, Nat.cast_ofNat] at close
  exact {
    key_density := key_density rejection rejected
    rejection := (KeyRates.of_bounds (P := L.params) theorems.messages_are_decodable).rejection
    slot_vectors := close
    failures
    encrypt_circuit := encrypt_circuit theorems ⟨bias.1, vectors⟩ X encryption
    preKey_circuit := preKey_circuit (by omega) }

end Bridge

set_option exponentiation.threshold 1000 in
set_option synthInstance.maxSize 2000 in
theorem QuantumLevel.IsSpecified.facts {L : QuantumLevel} (h : L.IsSpecified) : L.Facts := by
  rcases h with rfl | rfl | rfl
  · exact Bridge.facts (Y := level1) (L := quantumLevel1) MainTheorems.level1_theorems
      Slots.Level1.code_fits Slots.Level1.rejection (worstMessageRarelyFails (ε := 1 / 2 ^ 300)
      fits1 rates1 (by positivity) (by norm_num [quantumLevel1, shannonKEM1])) (by decide +kernel)
  · exact Bridge.facts (Y := level3) (L := quantumLevel3) MainTheorems.level3_theorems
      Slots.Level3.code_fits Slots.Level3.rejection (worstMessageRarelyFails (ε := 1 / 2 ^ 300)
      fits3 rates3 (by positivity) (by norm_num [quantumLevel3, shannonKEM3])) (by decide +kernel)
  · exact Bridge.facts (Y := level5) (L := quantumLevel5) MainTheorems.level5_theorems
      Slots.Level5.code_fits Slots.Level5.rejection (worstMessageRarelyFails (ε := 1 / 2 ^ 300)
      fits5 rates5 (by positivity) (by norm_num [quantumLevel5, shannonKEM5])) (by decide +kernel)

end ShannonKEM.KEM
