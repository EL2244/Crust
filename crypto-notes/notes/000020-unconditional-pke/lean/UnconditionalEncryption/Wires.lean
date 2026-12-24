import UnconditionalEncryption.Wires.Phase
import UnconditionalEncryption.Wires.Boolean
import UnconditionalEncryption.Channels
import UnconditionalEncryption.Main

/-!
# The paper's quantum adversaries are covered

Give each wire a qubit. A gate is then a channel on the two wires that it reads and the two that it writes, and so a unitary on
twelve qubits (`Channels`). The first phase does not need the qubits of the ciphertext. The messages are on classical wires, which
the second phase can only copy, so it makes no difference that they are measured before it and not after.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Function Shared.Quantum Superlinear.Wires
open Superlinear (QWire WiredCircuit)

variable {ℓ : ℕ} {S : Scheme ℓ}

namespace WiredAdversary
variable (A : WiredAdversary S)

/-- Number the wires. All but the inputs become ancillas, which start as `rest u` if the advice is `u`. -/
theorem exists_register : ∃ (a : ℕ) (wire : Fin S.ctLength ⊕ Fin S.pkLength ⊕ Fin a ≃ A.circuit.Wire) (rest : _ → Fin a → Bool),
    Injective rest ∧ (∀ i, wire (.inl i) = .input (.inr i)) ∧
    ∀ pk c u, Sum.elim pk (rest u) = A.circuit.initial (Sum.elim pk c) u ∘ wire ∘ .inr := by
  let number := Fintype.equivFin (Bool ⊕ Fin A.circuit.adviceQubits ⊕ Fin A.circuit.size × Fin 2)
  refine ⟨_, ((Equiv.sumAssoc ..).symm.trans ((Equiv.sumComm ..).sumCongr number.symm)).trans A.circuit.splitWires.symm,
    fun u => Sum.elim id (Sum.elim u fun _ => false) ∘ number.symm,
    fun u v same => funext fun j => by simpa using congrFun same (number (.inr (.inl j))), fun _ => rfl, fun pk c u => funext ?_⟩
  rintro (i | j)
  · rfl
  · change Sum.elim _ _ (number.symm j) = A.circuit.initial _ u (A.circuit.splitWires.symm (.inr (number.symm j)))
    rcases number.symm j with _ | _ | _ <;> rfl

/-- The wires `y` show the messages `m`. -/
def Shows (m : F2 → Str ℓ) (y : A.circuit.Wire → Bool) : Prop := ∀ β i, y (A.circuit.output (.inl (β, i))) = F2.toBool (m β i)

/-- The second phase does not write on the wires of the messages. -/
theorem shows_overwrite (m g p y) (late : A.firstPhase ≤ g.val) : A.Shows m (overwrite (A.circuit.writes g) p y) ↔ A.Shows m y := by
  refine forall₂_congr fun β i => ?_
  rw [overwrite_of_notMem _ _ _ fun ⟨j, same⟩ => late.not_gt (same ▸ A.messages_early β i : IsEarly _ (A.circuit.writes g j))]

/-- A wired adversary is matched by one made of as many channels on four qubits. -/
theorem exists_channels : ∃ B : ChannelAdversary S 4, B.size = A.size ∧ ∀ pk m c β, B.prob pk m c β = A.prob pk m c β := by
  obtain ⟨a, wire, rest, injective, ciphertext, starts⟩ := A.exists_register
  -- The first phase runs without the qubits of the ciphertext, and the second on all the qubits.
  let all := wire.toEmbedding
  let early := Embedding.inr.trans all
  have has {w} (isEarly : IsEarly A.firstPhase w) : w ∈ Set.range early := by
    obtain ⟨i | i, rfl⟩ := wire.surjective w
    exacts [False.elim (by rwa [ciphertext] at isEarly), ⟨i, rfl⟩]
  obtain ⟨first, length₁, runs₁⟩ := exists_phase early (Nat.zero_le _) A.firstPhase_le
    fun g i before => ⟨has (A.reads_early g i before), has before⟩
  obtain ⟨second, length₂, runs₂⟩ := exists_phase all A.firstPhase_le le_rfl fun _ _ _ => ⟨wire.surjective _, wire.surjective _⟩
  choose messages stands using fun β i => has (A.messages_early β i)
  let B : ChannelAdversary S 4 := ⟨a, relabel rest A.circuit.advice, isDensity_relabel injective A.circuit.isDensity,
    first, messages, second, wire.symm (A.circuit.output (.inr ()))⟩
  refine ⟨B, show first.length + second.length = A.circuit.size by omega, fun pk m c β => ?_⟩
  let x := Sum.elim (F2.toBool ∘ pk) (F2.toBool ∘ c)
  -- At each stage of the game, her register holds a view of the circuit's history.
  have start : Superlinear.inputDensity (F2.toBool ∘ pk) B.advice = relabel (view early 0) (A.circuit.history x 0) := by
    simp only [B, inputDensity_eq_relabel, WiredCircuit.history_zero, relabel_relabel]
    refine congrArg (relabel · _) (funext fun u => ?_)
    rw [comp_apply, comp_apply, view, WiredCircuit.remaining_zero]
    exact starts _ _ u
  have memory : B.memory pk m = relabel (view early A.firstPhase) (given (A.Shows m) (A.circuit.history x A.firstPhase)) := by
    have chosen := runs₁ x (fun _ => True) fun _ _ _ _ => .rfl
    rw [given_true, given_true, ← start] at chosen
    refine ((congrArg (given _) chosen).trans (given_relabel ..)).trans ?_
    refine congrArg (fun F => relabel _ (given F _)) (funext fun y => ?_)
    simp only [B, comp_apply, Shows, view_of_classical early (stands _ _) (A.circuit.output_classical _)]
  have challenged : Superlinear.inputDensity (F2.toBool ∘ c) (B.memory pk m) =
      relabel (view all A.firstPhase) (given (A.Shows m) (A.circuit.history x A.firstPhase)) := by
    have joins {y} (input : y ∘ .input = x) : Sum.elim (F2.toBool ∘ c) (view early A.firstPhase y) = view all A.firstPhase y := by
      funext i
      obtain i | i := i
      exacts [((view_of_classical all (ciphertext i) (A.circuit.input_classical _) _ y).trans (congrFun input (.inr i))).symm, rfl]
    rw [memory, inputDensity_eq_relabel, relabel_relabel]
    refine expand_congr fun y z occurs => ?_
    have occurs := ne_zero_of_given occurs
    exact congrArg₂ dyad (joins (inputs_eq occurs).1) (joins (inputs_eq occurs).2)
  -- At the end it holds the wires that are measured or discarded.
  have measured (y z) : view all A.circuit.size y = view all A.circuit.size z ↔ A.circuit.Agree y z :=
    wire.surjective.injective_comp_right.eq_iff.trans (A.circuit.remaining_eq_iff y z)
  rw [ChannelAdversary.prob, challenged, runs₂ x _ (A.shows_overwrite m), expectation_relabel, prob,
    WiredCircuit.prob_eq_sum_history]
  refine congrArg Complex.re (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_)
  classical
  rw [given_apply, ← ite_and]
  congr! 1
  rw [measured, view_of_classical all (wire.apply_symm_apply _) (A.circuit.output_classical _)]
  exact ⟨fun ⟨⟨guess, agree⟩, shows, _⟩ => ⟨⟨shows, guess⟩, agree⟩, fun ⟨⟨shows, guess⟩, agree⟩ =>
    ⟨⟨guess, agree⟩, shows, fun β i => (agree _ (.inl (A.circuit.output_classical _))).symm.trans (shows β i)⟩⟩

end WiredAdversary

theorem wires_add_no_power : WiresAddNoPower := by
  intro ℓ S T ε secure A small
  obtain ⟨B, size, same⟩ := A.exists_channels
  simpa only [ChannelAdversary.advantage, WiredAdversary.advantage, same] using
    channels_add_no_power ℓ 4 S T ε secure B (size ▸ small)

open Filter Real in
/-- **Theorem 1.1, for the quantum circuits of Definition 10.3.** -/
theorem main_theorem_for_wires : ∃ c > (0 : ℝ), ∃ S : ∀ n : ℕ, Scheme ⌈n / logb 2 n⌉₊, PolyTime S ∧ ∀ᶠ n : ℕ in atTop,
    (S n).size ≤ n ∧ (S n).PerfectlyCorrect ∧ (S n).WiredSecure (n * logb 2 n ^ c) (2 ^ (-(n / logb 2 n))) := by
  obtain ⟨c, pos, S, polyTime, holds⟩ := main_theorem
  exact ⟨c, pos, S, polyTime, (holds 12).mono fun _ ⟨small, correct, _, secure⟩ =>
    ⟨small, correct, wires_add_no_power _ _ _ _ secure⟩⟩

open Filter Real in
/-- **Theorem 10.4 as printed**, with one constant `c` for the range and for the gap, and with the quantum circuits of
Definition 10.3. -/
theorem tradeoff_for_wires : ∃ c > (0 : ℝ), ∃ S : ∀ _n ℓ : ℕ, Scheme ℓ, (PolyTime fun a : ℕ × ℕ => S a.1 a.2) ∧
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : ℕ, n / logb 2 n ≤ ℓ → ℓ ≤ c * n → (S n ℓ).size ≤ n ∧ (S n ℓ).PerfectlyCorrect ∧
      (S n ℓ).Secure ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ) ∧ (S n ℓ).WiredSecure ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ) := by
  obtain ⟨S, c, pos, gap⟩ := tradeoff
  obtain ⟨R₀, holds⟩ := gap.size_le.and (gap.correct.and (gap.secure.and (gap.quantumSecure 12)))
  have R_pos : 0 < max R₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨min c (max R₀ 1)⁻¹, by positivity, S, gap.polyTime, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n large ℓ long short
  have large : (2 : ℝ) ≤ n := by exact_mod_cast large
  have log_pos : 0 < logb 2 n := logb_pos one_lt_two (by linarith)
  have ℓ_pos : (0 : ℝ) < ℓ := lt_of_lt_of_le (by positivity) long
  have lower : max R₀ 1 ≤ n / ℓ := (le_div_iff₀ ℓ_pos).2 <|
    (le_inv_mul_iff₀ R_pos).1 (short.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) n.cast_nonneg))
  obtain ⟨small, correct, secure, quantum⟩ :=
    holds n ℓ ((le_max_left _ _).trans lower) ((div_le_iff₀ ℓ_pos).2 ((div_le_iff₀' log_pos).1 long))
  have fewer : (n / ℓ : ℝ) ^ min c (max R₀ 1)⁻¹ * n ≤ (n / ℓ) ^ c * n := mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le ((le_max_right _ _).trans lower) (min_le_left _ _)) n.cast_nonneg
  exact ⟨small, correct, fun A size => secure A (size.trans fewer),
    fun A size => wires_add_no_power _ _ _ _ quantum A (size.trans fewer)⟩

end UnconditionalEncryption
