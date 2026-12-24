import UnconditionalEncryption.Security.Strategy
import Shared.Quantum.Circuits.Measuring
import Superlinear.Quantum.Registers
import Superlinear.Quantum.Closure

/-!
# The two phases of a quantum adversary are one circuit

Between its two phases a quantum adversary measures the messages, and the ciphertext depends on the outcome. One circuit has
the same effect if it computes the ciphertext from the unmeasured messages, and copies them to qubits that it never touches again.

`Prepares k ψ s`, from the companion note 000139, says that `s` gates on `k` qubits prepare `ψ x` from the input `x` and some advice.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Function Matrix Shared.Quantum Superlinear.Quantum
open Superlinear (HasQuantumCirc bitsOf)

theorem eq_toBool_iff : ∀ {a : Bool} {b : F2}, a = F2.toBool b ↔ F2.ofBool a = b := by decide

/-! ## Three ways to prepare a state -/

section Preparing
variable {X ι κ : Type} [Bits X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k s t : ℕ} {ψ : X → Ket (ι → Bool)}

theorem prepares_inputState {advice : Ket (κ → Bool)} (isState : IsState advice) :
    Prepares k (fun x : ι → F2 => inputState (F2.toBool ∘ x) advice) 0 := by
  let name : Idx (ι → F2) ≃ ι := ⟨Sigma.fst, fun i => ⟨i, ()⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨κ, inferInstance, inferInstance, name.sumCongr (.refl κ), advice, 1, isState, .one, fun x => ?_⟩
  rw [one_mulVec]
  refine funext fun z => congrArg (· * advice (z ∘ Sum.inr)) (ket_apply_congr ?_)
  exact ⟨fun h => funext fun i => congrFun h i.1, fun h => funext fun i => congrFun h ⟨i, ()⟩⟩

theorem prepares_mulVec (prepares : Prepares k ψ s) {U : Op (ι → Bool)} (gates : HasGates k U t) :
    Prepares k (fun x => U *ᵥ ψ x) (s + t) := by
  obtain ⟨ρ, _, _, name, advice, V, isState, earlier, eq⟩ := prepares
  refine ⟨ρ, inferInstance, inferInstance, name, advice, U * V, isState, gates.mul earlier, fun x => ?_⟩
  dsimp only
  rw [eq, mulVec_mulVec]

/-- The state `∑ ψ(z) |f z⟩ |z⟩`. -/
def withValue (f : (ι → Bool) → κ → Bool) (ψ : Ket (ι → Bool)) : Ket (κ ⊕ ι → Bool) :=
  fun z => ket (f (z ∘ Sum.inr)) (z ∘ Sum.inl) * ψ (z ∘ Sum.inr)

/-- A fresh qubit is set to a function of an old qubit with one gate. -/
theorem prepares_withValue (wide : 3 ≤ k) (prepares : Prepares k ψ s) (source : κ → ι) (op : κ → Bool → Bool) :
    Prepares k (fun x => withValue (fun z i => op i (z (source i))) (ψ x)) (s + Fintype.card κ) := by
  suffices ∀ T : Finset κ, Prepares k (fun x => withValue (fun z i => i ∈ T && op i (z (source i))) (ψ x)) (s + T.card) by
    simpa using this univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨ρ, _, _, name, advice, V, isState, gates, eq⟩ := prepares
    refine ⟨ρ ⊕ κ, inferInstance, inferInstance,
      (Equiv.sumAssoc _ _ _).symm.trans ((name.sumCongr (.refl κ)).trans (Equiv.sumComm _ _)), sideBySide advice zeros, _,
      isState.sideBySide (isState_ket _), gates.embed Embedding.inr, fun x => ?_⟩
    calc _ = sideBySide (zeros (ι := κ)) (ψ x) := by simp only [notMem_empty, decide_false, Bool.false_and]; rfl
      _ = _ := by
        rw [eq, ← onWires_inr_sideBySide]
        exact congrArg _ (funext fun z => (mul_comm _ _).trans (mul_assoc _ _ _))
  | insert i T new ih =>
    obtain ⟨W, gates, acts⟩ := exists_toggle (ι := κ ⊕ ι) wide (fun b _ => op i b)
      (i := .inr (source i)) (j := .inr (source i)) (target := .inl i) (by simp) (by simp)
    have step (x : X) : withValue (fun z j => j ∈ insert i T && op j (z (source j))) (ψ x) =
        W *ᵥ withValue (fun z j => j ∈ T && op j (z (source j))) (ψ x) := by
      refine funext fun z => Eq.trans ?_ (acts _ z).symm
      refine congrArg₂ (· * ·) (ket_apply_congr ?_) (congrArg (ψ x) (funext fun j => by simp [toggle, update_apply]))
      rw [funext_iff, funext_iff]
      exact forall_congr' fun j => by by_cases same : j = i <;> simp [toggle, update_apply, same, new]
    rw [funext step, card_insert_of_notMem new]
    exact prepares_mulVec ih gates

end Preparing

/-! ## The strategy of a quantum adversary -/

theorem normSq_op_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (C : QCircuit (gatesOn k) ι) (ψ : Ket (ι → Bool)) :
    normSq (C.op *ᵥ ψ) = normSq ψ :=
  IsIsometry.normSq_mulVec (QCircuit.isUnitary_op (G := gatesOn k) (fun _ gate => gate.2) C) ψ

theorem normSq_inputState {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (x : ι → Bool)
    (ψ : Ket (κ → Bool)) : normSq (inputState x ψ) = normSq ψ :=
  (normSq_sideBySide (ket x) ψ).trans (by rw [(isState_ket x).normSq_eq, one_mul])

namespace QuantumAdversary
variable {ℓ arity : ℕ} {S : Scheme ℓ} (A : QuantumAdversary S arity)

/-- The messages that a basis state holds. -/
def chosen (z : Fin S.pkLength ⊕ Fin A.ancillas → Bool) : F2 → Str ℓ := fun β i => F2.ofBool (z (A.messages β i))

/-- The state before the messages are measured. -/
def unmeasured (pk : Str S.pkLength) : Ket (Fin S.pkLength ⊕ Fin A.ancillas → Bool) :=
  A.choose.op *ᵥ inputState (F2.toBool ∘ pk) A.advice

theorem memory_apply (pk m z) : A.memory pk m z = if A.chosen z = m then A.unmeasured pk z else 0 := by
  rw [memory, proj_mulVec]
  exact if_congr (by simp only [eq_toBool_iff, funext_iff, chosen]) rfl rfl

/-- The probabilities of all messages and guesses add up to 1, however the ciphertext depends on the messages. -/
theorem sum_prob (pk : Str S.pkLength) (challenge : (F2 → Str ℓ) → Str S.ctLength) :
    ∑ m, ∑ b, A.prob pk m (challenge m) b = 1 :=
  calc ∑ m, ∑ b, A.prob pk m (challenge m) b = ∑ m, normSq (A.memory pk m) := sum_congr rfl fun m _ => by
        simp only [prob, eq_toBool_iff]
        rw [sum_outcomeProb, normSq_op_mulVec, normSq_inputState]
    _ = ∑ m, outcomeProb (A.unmeasured pk) fun z => A.chosen z = m := sum_congr rfl fun m _ => by
        rw [outcomeProb_eq]
        exact sum_congr rfl fun z _ => by rw [memory_apply]; split_ifs <;> simp
    _ = 1 := by
        rw [sum_outcomeProb, unmeasured, normSq_op_mulVec, normSq_inputState, A.advice_isState.normSq_eq]

def strategy : Strategy S where
  prob := A.prob
  nonneg _ _ _ _ := outcomeProb_nonneg _ _
  total pk challenge := sum_comm.trans (A.sum_prob pk challenge)

theorem advantage_strategy : A.strategy.advantage = A.advantage := rfl

/-! ## Deferring the measurement -/

variable (pk : Str S.pkLength) (challenge : (F2 → Str ℓ) → Str S.ctLength)

/-- The unmeasured state, together with a copy of the messages and the ciphertext that answers them. -/
def withChallenge : Ket (F2 × Fin ℓ ⊕ Fin S.ctLength ⊕ Fin S.pkLength ⊕ Fin A.ancillas → Bool) :=
  withValue (fun z i => z (.inr (A.messages i.1 i.2))) (withValue (fun z => F2.toBool ∘ challenge (A.chosen z)) (A.unmeasured pk))

/-- Where the copy holds `m`, the other qubits are as they would be after measuring `m`. -/
theorem withChallenge_apply (m : F2 → Str ℓ) (z) :
    A.withChallenge pk challenge (Sum.elim (fun i => F2.toBool (m i.1 i.2)) z) =
      inputState (F2.toBool ∘ challenge m) (A.memory pk m) z := by
  have copy : ((fun i : F2 × Fin ℓ => F2.toBool (m i.1 i.2)) = fun i => z (.inr (A.messages i.1 i.2))) ↔
      A.chosen (z ∘ Sum.inr) = m := by
    rw [eq_comm]
    simp only [funext_iff, eq_toBool_iff, chosen, Prod.forall, Function.comp_apply]
  rw [inputState, memory_apply, withChallenge, withValue, ket_apply]
  by_cases same : A.chosen (z ∘ Sum.inr) = m <;> simp [withValue, copy, same]

/-- So the second phase, run on this state, gives the guess with the right distribution. -/
theorem born_withChallenge (φ : F2 → ℝ) :
    born (onWires Embedding.inr A.guess.op *ᵥ A.withChallenge pk challenge) (fun z => φ (F2.ofBool (z (.inr A.output)))) =
      (A.strategy.answer pk challenge).ex φ := by
  let copy : (F2 → Str ℓ) ≃ (F2 × Fin ℓ → Bool) :=
    ⟨fun m i => F2.toBool (m i.1 i.2), fun c β i => F2.ofBool (c (β, i)), fun m => by simp, fun c => by simp⟩
  delta born
  rw [Strategy.ex_answer, Shared.Quantum.sum_sumElim, ← copy.sum_comp]
  refine sum_congr rfl fun m _ => ?_
  have second (z) : (onWires Embedding.inr A.guess.op *ᵥ A.withChallenge pk challenge) (Sum.elim (copy m) z) =
      (A.guess.op *ᵥ inputState (F2.toBool ∘ challenge m) (A.memory pk m)) z := by
    rw [onWires_mulVec]
    refine congrArg (fun ψ => (A.guess.op *ᵥ ψ) z) (funext fun z' => ?_)
    rw [overwrite_inr]
    exact A.withChallenge_apply pk challenge m z'
  simp only [second, strategy, prob, eq_toBool_iff, outcomeProb_eq, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by simp

/-- If each bit of the ciphertext is computed from one bit of the messages, then the guess is the output of one circuit. -/
theorem hasQuantumCirc_answer {challenge : (F2 → Str ℓ) → Str S.ctLength} (simple : ReadsOneBit challenge) :
    HasQuantumCirc (max arity 3) (fun pk => A.strategy.answer pk challenge) (A.size + S.ctLength + 2 * ℓ) := by
  choose β j op reads using simple
  have wide : 3 ≤ max arity 3 := le_max_right _ _
  have narrow : gatesOn arity ⊆ gatesOn (max arity 3) := fun g h => ⟨h.1.trans (le_max_left _ _), h.2⟩
  have first : Prepares (max arity 3) A.unmeasured _ :=
    prepares_mulVec (prepares_inputState A.advice_isState) (hasGates_op narrow A.choose)
  have ciphertext := prepares_withValue wide first (fun i => A.messages (β i) (j i)) fun i b => F2.toBool (op i (F2.ofBool b))
  have computed : (fun z i => F2.toBool (op i (F2.ofBool (z (A.messages (β i) (j i)))))) =
      fun z => F2.toBool ∘ challenge (A.chosen z) :=
    funext fun z => funext fun i => congrArg F2.toBool (reads i (A.chosen z)).symm
  rw [computed] at ciphertext
  have copied : Prepares (max arity 3) (fun pk => A.withChallenge pk challenge) _ :=
    prepares_withValue wide ciphertext (fun i : F2 × Fin ℓ => .inr (A.messages i.1 i.2)) fun _ b => b
  have second := prepares_mulVec copied (hasGates_onWires_op narrow Embedding.inr A.guess)
  refine (hasQuantumCirc_iff.2 ⟨_, _, _, _, fun _ => .inr A.output, second, fun pk φ => ?_⟩).mono (by simp [size]; omega)
  refine (A.born_withChallenge pk challenge _).symm.trans (congrArg _ (funext fun z => ?_))
  exact congrArg φ (funext fun _ => F2.toBool_ofBool _)

end QuantumAdversary
end UnconditionalEncryption
