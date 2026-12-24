import AdviceCollisions.Statements
import Shared.Quantum.Algorithms.Classical
import Shared.Quantum.Algorithms.QueryChannels
import Shared.Cryptography.Ideal.Simulation

/-!
# Adversaries with classical advice

An attack is described by its advice, which lies in any set of at most `2 ^ S` elements, and by an algorithm for each advice and
each salt. This file turns such a description into an adversary in the sense of `Definitions.lean`.
-/

noncomputable section
namespace AdviceCollisions.Attacks
open Matrix Finset Shared.Quantum Cryptography
variable {V Block Advice : Type} [Fintype V] [Fintype Block] [Fintype Advice] [Nonempty Advice] {S T B : ℕ} {p p' : ℝ}

theorem exists_encoding (fits : Fintype.card Advice ≤ 2 ^ S) :
    ∃ (encode : Advice → Fin S → Bool) (decode : (Fin S → Bool) → Advice), ∀ a, decode (encode a) = a := by
  obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le (α := Advice) (β := Fin S → Bool) (by simpa using fits)
  exact ⟨encode, encode.injective.hasLeftInverse⟩

theorem no_advice_fits : Fintype.card Unit ≤ 2 ^ S := Nat.one_le_two_pow

/-! ## Classical queries -/

section
variable [Nonempty V]

variable (V Block) in
/-- Some adversary with `S` bits of advice and `T` classical queries finds a `B`-block collision with probability at least `p`. -/
def ClassicalSucceeds (S T B : ℕ) (p : ℝ) : Prop := ∃ A : ClassicalAdversary V Block S T, p ≤ A.success B

theorem ClassicalSucceeds.mono (h : ClassicalSucceeds V Block S T B p) (le : p' ≤ p) : ClassicalSucceeds V Block S T B p' :=
  h.imp fun _ => le.trans

theorem ClassicalSucceeds.of_algorithm (fits : Fintype.card Advice ≤ 2 ^ S) (advice : (V × Block → V) → Advice)
    {output : Advice → V → (V × Block → V) → List Block × List Block} (algorithm : ∀ a salt, HasQueries (output a salt) T)
    (succeeds : p ≤ (unif (V × Block → V)).ex fun H => (unif V).pr fun salt => IsCollision B H salt (output (advice H) salt H)) :
    ClassicalSucceeds V Block S T B p := by
  obtain ⟨encode, decode, inverse⟩ := exists_encoding fits
  choose program queries runs using algorithm
  refine ⟨⟨fun H => encode (advice H), fun bits => program (decode bits), fun bits => queries (decode bits)⟩, ?_⟩
  simpa only [ClassicalAdversary.success, inverse, runs] using succeeds

end

/-! ## Quantum queries -/

/-- A register may say which of several algorithms to run. -/
theorem exists_controlled {K Q I α : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Nonempty I] {O : K → Op Q}
    {output : I → K → Law α} (unitary : ∀ k, IsUnitary (O k)) (algorithm : ∀ i, HasQueryAlgorithm O (output i) T) :
    ∃ (Output : Type) (_ : Fintype Output) (_ : Nonempty Output) (U : K → Matrix Output I ℂ) (read : Output → α),
      QueryImplements O U T ∧ ∀ i k E, (outcomeProb (U k *ᵥ ket i) fun z => E (read z)) = (output i k).pr E := by
  classical
  choose Register _ nonempty ψ read prepares measured using fun i => (algorithm i).prepares unitary
  obtain ⟨U, acts⟩ : ∃ U : K → Matrix (Σ i, Register i) I ℂ, ∀ k φ z, (U k *ᵥ φ) z = φ z.1 * ψ z.1 k z.2 :=
    ⟨fun k => of fun z i => if z.1 = i then ψ z.1 k z.2 else 0, fun k φ z => by simp [mulVec, dotProduct, mul_comm]⟩
  refine ⟨Σ i, Register i, inferInstance, ⟨⟨Classical.arbitrary I, (nonempty _).some⟩⟩, U, fun z => read z.1 z.2,
    fun J f φ => ?_, fun i k E => ?_⟩
  · refine .of_parts (fun i => ((prepares i).comp f).smul fun j => φ j i) (fun j l => sum_congr rfl fun i _ => ?_) fun j l => ?_
    · rw [braket_smul_left, braket_smul_right, (isState_ket ()).braket_self, mul_one, Pi.star_apply]
    · simp only [braket_def, acts, Fintype.sum_sigma, Pi.smul_apply, smul_eq_mul]
  · rw [outcomeProb, Fintype.sum_sigma, Fintype.sum_eq_single i fun j ne => by simp only [acts]; simp [ket_def, ne], Law.pr_eq,
      measured]
    simp only [acts]
    simp [ket_def]

variable [DecidableEq V] [AddCommGroup V] [DecidableEq Block]

/-- An adversary may read its advice as a string of bits, and then run any algorithm. -/
theorem exists_adversary [Nonempty Block] (fits : Fintype.card Advice ≤ 2 ^ S) (advice : (V × Block → V) → Advice)
    {output : Advice → V → (V × Block → V) → Law (List Block × List Block)}
    (algorithm : ∀ a salt, HasQueryAlgorithm standardOracle (output a salt) T) :
    ∃ A : Adversary V Block S T, A.HasClassicalAdvice ∧ ∀ B, A.success B =
      (unif (V × Block → V)).ex fun H => (unif V).ex fun salt => (output (advice H) salt H).pr (IsCollision B H salt) := by
  obtain ⟨encode, decode, inverse⟩ := exists_encoding fits
  obtain ⟨Output, _, _, U, read, implements, measured⟩ :=
    exists_controlled isUnitary_standardOracle fun i : (Fin S → Bool) × V => algorithm (decode i.1) i.2
  have := Classical.decEq Output
  choose channel queries runs using fun salt : V =>
    (implements.mul_const (isIsometry_basisMap (Prod.mk_left_injective (α := Fin S → Bool) salt))).hasQueryChannel
  refine ⟨⟨fun H => ketbra (ket (encode (advice H))) (ket (encode (advice H))), fun _ => (isState_ket _).isDensity, Output,
    channel, queries, read⟩, fun H => ⟨_, rfl⟩, fun B => Law.ex_congr _ fun H => Law.ex_congr _ fun salt => ?_⟩
  simp only [QueryChannel.prob, runs, conj_ketbra, expectation_proj_ketbra, ← mulVec_mulVec, basisMap_mulVec_ket]
  rw [measured _ H (IsCollision B H salt), inverse]

variable (V Block) in
/-- Some adversary with `S` bits of advice and `T` quantum queries finds a two-block collision with probability at least `p`. -/
def QuantumSucceeds (S T : ℕ) (p : ℝ) : Prop := ∃ A : Adversary V Block S T, A.HasClassicalAdvice ∧ p ≤ A.success 2

theorem QuantumSucceeds.mono (h : QuantumSucceeds V Block S T p) (le : p' ≤ p) : QuantumSucceeds V Block S T p' :=
  h.imp fun _ => And.imp_right le.trans

theorem QuantumSucceeds.of_algorithm [Nonempty Block] (fits : Fintype.card Advice ≤ 2 ^ S) (advice : (V × Block → V) → Advice)
    {output : Advice → V → (V × Block → V) → Law (List Block × List Block)}
    (algorithm : ∀ a salt, HasQueryAlgorithm standardOracle (output a salt) T)
    (succeeds : ∀ salt, p ≤ (unif (V × Block → V)).ex fun H => (output (advice H) salt H).pr (IsCollision 2 H salt)) :
    QuantumSucceeds V Block S T p := by
  obtain ⟨A, bits, success⟩ := exists_adversary fits advice algorithm
  refine ⟨A, bits, ?_⟩
  rw [success, Law.ex_comm]
  exact Law.const_le_ex _ succeeds

end AdviceCollisions.Attacks
