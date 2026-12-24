import NoQuantumKEM.Background.Algorithms
import NoQuantumKEM.BlackBox.Degree
import NoQuantumKEM.Sanity.InTheClear
import Shared.Cryptography.Levels

/-!
# A scheme with a proof of security

Corollary 11.2(b) would be empty if no reduction of the model could invert every function with the help of every
adversary. So we take the scheme that hides a bit `m` as `(r, F x, m + ⟨r, x⟩)`. It is efficient, and with a permutation
its ciphertext determines the bit. By the Goldreich–Levin theorem it has a reduction of each kind, for all functions and
all adversaries. It lacks only a way to decrypt.
-/

noncomputable section
namespace NoQuantumKEM.Sanity
open Filter Matrix Finset Shared Shared.Quantum
open Cryptography (Negligible)
open Function (invFun)
open scoped Kronecker

variable {κ : ℕ}

/-- The triples `(r, y, b)`. -/
abbrev Sealed (κ : ℕ) : Register := ⟨BitString κ × BitString κ × Bool⟩

instance : DecidableEq (BitString κ) := inferInstance

instance {L : ℕ} : DecidableEq (QueryUpTo L) := inferInstance

/-- The inner product of two strings, as a bit. -/
def innerBit (r x : BitString κ) : Bool := r ⬝ᵥ x = 1

/-- Given `(x, r)`, output `(r, F x, m + ⟨r, x⟩)`. -/
@[reducible] def commitWith (m : Bool) : QueryChannel (QueryUpTo κ) (BitString κ × BitString κ) (Sealed κ) where
  Work := BitString κ × BitString κ
  Discarded := QueryUpTo κ × BitString κ × BitString κ
  queries := 1
  prepare := basisMap fun a => (⟨Fin.last κ, a.1, 0⟩, a)
  prepare_isIsometry := isIsometry_basisMap fun _ _ => congrArg Prod.snd
  step _ := 1
  step_isUnitary _ := isUnitary_one
  finish := basisMap fun z =>
    ((z.2.2, fun i => if h : i < (z.1.1 : ℕ) then z.1.2.2 ⟨i, h⟩ else 0, xor m (innerBit z.2.2 z.2.1)), z)
  finish_isIsometry := isIsometry_basisMap fun _ _ => congrArg Prod.snd

theorem run_commitWith (m : Bool) (F : LengthPreserving) (x r : BitString κ) :
    (commitWith m).run (oracleOf F) (basisState (x, r)) = basisState (r, F κ x, xor m (innerBit r x)) := by
  refine (congrArg traceRight (conj_basisState ?_)).trans
    (traceRight_basisState _ ((⟨Fin.last κ, x, (0 + F κ x : BitString κ)⟩ : QueryUpTo κ), x, r))
  simp only [QueryChannel.isometry, evolve, ← mulVec_mulVec, basisMap_mulVec_ket, one_mulVec]
  rw [← tensor_ket, kronecker_mulVec_tensor, oracleOf, basisMap_mulVec_ket, one_mulVec, tensor_ket, basisMap_mulVec_ket]
  simp

theorem exists_commit (κ : ℕ) (m : Bool) : ∃ enc : QueryChannel (QueryUpTo κ) Unit (Sealed κ), enc.queries ≤ 1 ∧
    ∀ F, enc.run (oracleOf F) 1 = averageState (unif (BitString κ × BitString κ)) fun a =>
      basisState (a.2, F κ a.1, xor m (innerBit a.2 a.1)) := by
  have coins := isDensity_averageState (unif (BitString κ × BitString κ)) fun a => (isState_ket a).isDensity
  obtain ⟨enc, queries, run⟩ := (HasQueryChannel.const (isChannel_traceLeft.comp
    (coins.isChannel_kronecker (ι := Unit)))).trans ((commitWith m).hasQueryChannel (oracleOf · (L := κ)))
  refine ⟨enc, queries, fun F => ?_⟩
  simp only [run, isDensity_unit.traceLeft_kronecker,
    ((commitWith m).isChannel_run (isUnitary_oracleOf F)).hasKraus.map_averageState]
  exact congrArg _ (funext fun a => run_commitWith m F a.1 a.2)

/-- The keys are empty, and decryption always answers 0. -/
abbrev commitment (κ : ℕ) : Encryption (QueryUpTo κ) where
  PublicKey := ⟨Unit⟩
  SecretKey := ⟨Unit⟩
  Ciphertext := Sealed κ
  gen := compute fun _ => ((), ())
  enc _ m := (exists_commit κ m).choose
  dec _ := compute fun _ => false

theorem commitment_efficient : Efficient commitment :=
  ⟨_, .const 1, fun κ => ⟨Nat.zero_le 1, fun _ m => (exists_commit κ m).choose_spec.1, fun _ => Nat.zero_le 1,
    .inl ⟨Nat.one_le_two_pow, Nat.one_le_two_pow⟩⟩⟩

/-- To guess the plaintext is to guess `⟨r, x⟩`. -/
theorem commitment_guessProb (F : LengthPreserving) {A : Op (commitment κ).Challenge → Op Bool}
    (channel : IsChannel A) :
    (commitment κ).guessProb (oracleOf F) A =
      (unif (BitString κ)).ex fun x => (unif Bool).ex fun b => (unif (BitString κ)).ex fun r =>
        expectation (proj (· = xor b (innerBit r x))) (A (basisState ((), r, F κ x, b))) := by
  have challenge (m) : (commitment κ).challenge (oracleOf F) m = averageState (unif (BitString κ × BitString κ))
      fun a => basisState ((), a.2, F κ a.1, xor m (innerBit a.2 a.1)) := by
    have certain : probOf (commitment κ).gen (oracleOf F) () = 1 := by simp [probOf, one_eq_basisState, prob_compute]
    ext ⟨⟨⟩, c⟩ ⟨⟨⟩, c'⟩
    rw [Encryption.challenge, controlled_apply, ite_eq_left rfl, certain, one_smul, (exists_commit κ m).choose_spec.2]
    simp [averageState_eq_sum, Matrix.sum_apply, ← basisState_kronecker (), ← one_eq_basisState]
  simp only [Encryption.guessProb, challenge, channel.hasKraus.map_averageState, expectation_averageState, ex_unif_pair]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun x => ?_
  rw [Law.ex_comm, Law.ex_comm (unif Bool)]
  refine Law.ex_congr _ fun r => ?_
  cases innerBit r x <;> simp [ex_unif_bool, add_comm]

theorem isChannel_channelOf {Challenge Work : Register} {U : Op (Bool × Challenge × Work)} (unitary : IsUnitary U)
    (blank : Work) : IsChannel (channelOf U blank) :=
  (unitary.mul (isIsometry_basisMap fun _ _ => by simp)).isChannel_traceRight

/-- With a permutation, an adversary that knows the inverse always wins. -/
theorem commitment_is_broken {F : LengthPreserving} (permutation : IsPermutation F) (κ w : ℕ) :
    ∃ U : Op (Bool × (commitment κ).Challenge × Qubits w), IsUnitary U ∧
      (commitment κ).guessProb (oracleOf F) (channelOf U fun _ => false) = 1 := by
  let opened (c : (commitment κ).Challenge) := xor c.2.2.2 (innerBit c.2.1 (invFun (F κ) c.2.2.1))
  have unitary : IsUnitary
      (basisMap fun z : Bool × (commitment κ).Challenge × Qubits w => (xor z.1 (opened z.2.1), z.2)) :=
    isIsometry_basisMap fun (_, _) (_, _) same => by
      obtain rfl := congrArg Prod.snd same
      simpa using same
  refine ⟨_, unitary, ?_⟩
  have answers (c) : channelOf (Work := Qubits w) (basisMap fun z => (xor z.1 (opened z.2.1), z.2)) (fun _ => false)
      (basisState c) = basisState (opened c) := by
    refine (congrArg traceRight (conj_basisState ?_)).trans (traceRight_basisState _ (c, fun _ => false))
    simp only [← mulVec_mulVec, basisMap_mulVec_ket, Bool.false_xor]
  rw [commitment_guessProb F (isChannel_channelOf unitary _)]
  simp [answers, opened, expectation_basisState, Function.leftInverse_invFun (permutation κ).1 _, Law.ex_const]

/-- An inverse polynomial that is reached infinitely often is not negligible. -/
theorem not_negligible_of_frequently {ε : ℕ → ℝ} {c : ℕ} (often : ∃ᶠ κ : ℕ in atTop, 1 / (κ : ℝ) ^ c < ε κ) :
    ¬Negligible ε := fun h =>
  let ⟨_, large, small⟩ := (often.and_eventually (h.abs_le_inv_pow c)).exists
  (large.trans_le (le_abs_self _)).not_ge small

end NoQuantumKEM.Sanity
