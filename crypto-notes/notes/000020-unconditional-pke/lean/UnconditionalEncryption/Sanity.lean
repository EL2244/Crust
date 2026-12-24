import UnconditionalEncryption.Main
import UnconditionalEncryption.Unavoidable
import UnconditionalEncryption.Example
import UnconditionalEncryption.Attack.FromTables

/-!
# Tests of the definitions

Security against quantum adversaries would mean little if their probabilities did not add up, or if they could not compute.
Here we check that the probabilities add up to 1, and that a quantum adversary can do whatever a Boolean one does, with
as many gates. In particular she can run the attack of Proposition 15.1. The tests at the end concern the sign of the advantage,
the range of the ratio `n / ℓ`, the strength of the main theorem and the puzzle protocol.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Function Matrix Shared.Quantum Superlinear.Quantum

variable {ℓ : ℕ} {S : Scheme ℓ}

/-- A quantum adversary chooses some messages and makes some guess with probability 1, whatever ciphertexts she is given. -/
theorem quantum_probabilities_sum_to_one {arity : ℕ} (A : QuantumAdversary S arity) (pk : Str S.pkLength)
    (challenge : (F2 → Str ℓ) → Str S.ctLength) : ∑ m, ∑ β, A.prob pk m (challenge m) β = 1 :=
  A.sum_prob pk challenge

/-! ## A Boolean circuit on qubits -/

section Reversible
variable {ι κ R : Type} [Fintype R] [DecidableEq R] {s : ℕ}

/-- Qubits for the inputs, the two constants and the `s` gates of a Boolean circuit. Each gate has a qubit of its own. -/
structure Placement (ι : Type) (s : ℕ) (R : Type) : Type where
  input : ι → R
  const : F2 → R
  gate : Fin s → R
  gate_injective : Injective gate
  input_ne : ∀ i g, input i ≠ gate g
  const_ne : ∀ b g, const b ≠ gate g

namespace Placement
variable (P : Placement ι s R) (C : Gates ι κ s)

/-- The qubit of an output. -/
def output (k : κ) : R := (C.out k).elim P.input (Sum.elim P.const P.gate)

/-- The basis state `z` holds the input `x` and the constants, and the qubits of the gates are 0. -/
structure Holds (x : ι → F2) (z : R → Bool) : Prop where
  input : ∀ i, z (P.input i) = F2.toBool (x i)
  const : ∀ b, z (P.const b) = F2.toBool b
  gate : ∀ g, z (P.gate g) = false

/-- Each Boolean gate becomes one reversible gate on three qubits, which adds its value to its own qubit. -/
theorem exists_first_gates (n : ℕ) (le : n ≤ s) : ∃ U : Op (R → Bool), HasGates 3 U n ∧ ∀ x z, P.Holds x z →
    ∃ z', U *ᵥ ket z = ket z' ∧ (∀ r, (∀ g, r ≠ P.gate g) → z' r = z r) ∧
      ∀ g, z' (P.gate g) = if g.val < n then F2.toBool (C.value x g) else false := by
  induction n with
  | zero => exact ⟨1, .one, fun x z holds => ⟨z, one_mulVec _, fun _ _ => rfl, fun g => by simp [holds.gate]⟩⟩
  | succ n ih =>
    obtain ⟨U, gatesU, acts⟩ := ih (by omega)
    let g : Fin s := ⟨n, le⟩
    let qubit (v : ι ⊕ F2 ⊕ Fin s) : R := v.elim P.input (Sum.elim P.const fun g' => if g' < g then P.gate g' else P.const 0)
    have other : ∀ v, qubit v ≠ P.gate g := by
      rintro (i | b | g')
      · exact P.input_ne i g
      · exact P.const_ne b g
      · simp only [qubit, Sum.elim_inr]
        split_ifs with earlier
        exacts [P.gate_injective.ne earlier.ne, P.const_ne 0 g]
    let op (a b : Bool) : Bool := F2.toBool (C.op g (F2.ofBool a) (F2.ofBool b))
    obtain ⟨W, gatesW, toggles⟩ := exists_toggle le_rfl op (other (C.left g)) (other (C.right g))
    refine ⟨W * U, gatesW.mul gatesU, fun x z holds => ?_⟩
    obtain ⟨z', state, kept, values⟩ := acts x z holds
    have reads : ∀ v, z' (qubit v) = F2.toBool (Gates.read x (C.value x) g v) := by
      rintro (i | b | g')
      · exact (kept _ (P.input_ne i)).trans (holds.input i)
      · exact (kept _ (P.const_ne b)).trans (holds.const b)
      · simp only [qubit, Gates.read, Sum.elim_inr]
        split_ifs with earlier
        exacts [(values g').trans (ite_eq_left earlier), (kept _ (P.const_ne 0)).trans (holds.const 0)]
    refine ⟨toggle op (qubit (C.left g)) (qubit (C.right g)) (P.gate g) z', funext fun y => ?_,
      fun r ne => (update_of_ne (ne g) _ _).trans (kept r ne), fun g' => ?_⟩
    · rw [← mulVec_mulVec, state, toggles]
      exact ket_apply_congr (toggle_involutive op (other _) (other _)).eq_iff
    · by_cases same : g' = g
      · rw [same, toggle, update_self, values, reads, reads, ite_eq_right (lt_irrefl n), ite_eq_left n.lt_succ_self, C.value_eq x g]
        simp [op]
      · have ne : g'.val ≠ n := fun h => same (Fin.ext h)
        rw [toggle, update_of_ne (P.gate_injective.ne same), values]
        exact if_congr (by omega) rfl rfl

/-- A quantum circuit of `s` gates computes the outputs, and changes only the qubits of the gates. -/
theorem exists_circuit : ∃ U : QCircuit (gatesOn 3) R, U.length ≤ s ∧ ∀ x z, P.Holds x z →
    ∃ z', U.op *ᵥ ket z = ket z' ∧ (∀ r, (∀ g, r ≠ P.gate g) → z' r = z r) ∧ ∀ k, z' (P.output C k) = F2.toBool (C.run x k) := by
  obtain ⟨_, ⟨U, size, rfl⟩, acts⟩ := P.exists_first_gates C s le_rfl
  refine ⟨U, size, fun x z holds => ?_⟩
  obtain ⟨z', state, kept, values⟩ := acts x z holds
  refine ⟨z', state, kept, fun k => ?_⟩
  rw [output, C.run_apply]
  rcases C.out k with i | b | g
  · exact (kept _ (P.input_ne i)).trans (holds.input i)
  · exact (kept _ (P.const_ne b)).trans (holds.const b)
  · exact (values g).trans (ite_eq_left g.2)

end Placement
end Reversible

/-! ## Boolean adversaries are quantum adversaries -/

/-- Every Boolean adversary is matched by a quantum one with the same advantage and no more gates. -/
theorem quantum_simulates_boolean (A : BooleanAdversary S) :
    ∃ Q : QuantumAdversary S 3, Q.size ≤ A.size ∧ Q.advantage = A.advantage := by
  -- The ancillas hold the two constants and the gates of the two phases.
  obtain ⟨a, ⟨name⟩⟩ : ∃ a, Nonempty (F2 ⊕ Fin A.choose.1 ⊕ Fin A.guess.1 ≃ Fin a) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let start (i : Fin a) : Bool := (name.symm i).elim F2.toBool fun _ => false
  let P₁ : Placement (Fin S.pkLength) A.choose.1 (Fin S.pkLength ⊕ Fin a) :=
    ⟨.inl, fun b => .inr (name (.inl b)), fun g => .inr (name (.inr (.inl g))), fun _ _ => by simp, by simp, by simp⟩
  have unused (k g) : P₁.output A.choose.2 k ≠ .inr (name (.inr (.inr g))) := by
    rw [Placement.output]
    rcases A.choose.2.out k with _ | _ | _ <;> simp [P₁]
  let P₂ : Placement (Fin A.stateLength ⊕ Fin S.ctLength) A.guess.1 (Fin S.ctLength ⊕ Fin S.pkLength ⊕ Fin a) :=
    ⟨Sum.elim (fun i => .inr (P₁.output A.choose.2 (.inr i))) .inl, fun b => .inr (.inr (name (.inl b))),
      fun g => .inr (.inr (name (.inr (.inr g)))), fun _ _ => by simp, by rintro (_ | _) _ <;> simp [unused], by simp⟩
  obtain ⟨U₁, size₁, first⟩ := P₁.exists_circuit A.choose.2
  obtain ⟨U₂, size₂, second⟩ := P₂.exists_circuit A.guess.2
  let Q : QuantumAdversary S 3 :=
    ⟨a, ket start, isState_ket _, U₁, fun β i => P₁.output A.choose.2 (.inl (β, i)), U₂, P₂.output A.guess.2 ()⟩
  refine ⟨Q, Nat.add_le_add size₁ size₂, ?_⟩
  suffices same : ∀ pk m c β, Q.prob pk m c β = A.strategy.prob pk m c β by
    rw [← A.advantage_strategy]
    simp only [QuantumAdversary.advantage, Strategy.advantage, same]
  intro pk m c β
  -- Both phases take a basis state to a basis state.
  obtain ⟨z₁, state₁, kept, outputs⟩ :=
    first pk (Sum.elim (F2.toBool ∘ pk) start) ⟨fun _ => rfl, by simp [P₁, start], by simp [P₁, start]⟩
  obtain ⟨z₂, state₂, -, guess⟩ := second (Sum.elim (fun i => A.choose.run pk (.inr i)) c) (Sum.elim (F2.toBool ∘ c) z₁)
    ⟨fun | .inl i => outputs (.inr i) | .inr _ => rfl,
      fun b => (kept (.inr (name (.inl b))) (by simp [P₁])).trans (by simp [start]),
      fun g => (kept (.inr (name (.inr (.inr g)))) (by simp [P₁])).trans (by simp [start])⟩
  have unmeasured : Q.unmeasured pk = ket z₁ := (congrArg _ (sideBySide_ket _ _)).trans state₁
  have chosen : Q.chosen z₁ = A.message pk := funext fun β => funext fun i => eq_toBool_iff.1 (outputs (.inl (β, i)))
  have memory : Q.memory pk m = if m = A.message pk then ket z₁ else 0 := by
    funext z
    rw [Q.memory_apply, unmeasured, ← chosen, ite_apply]
    by_cases same : z = z₁
    · exact if_congr (same ▸ eq_comm) rfl rfl
    · simp [ket_of_ne same]
  rw [QuantumAdversary.prob, memory]
  simp only [BooleanAdversary.strategy]
  by_cases right : m = A.message pk
  · have final : Q.guess.op *ᵥ inputState (F2.toBool ∘ c) (ket z₁) = ket z₂ := (congrArg _ (sideBySide_ket _ _)).trans state₂
    rw [ite_eq_left right, ite_eq_left right, final, outcomeProb_ket]
    exact if_congr (eq_toBool_iff.trans (Eq.congr_left (eq_toBool_iff.1 (guess ())))) rfl rfl
  · have zero : inputState (F2.toBool ∘ c) (0 : Ket (Fin S.pkLength ⊕ Fin Q.ancillas → Bool)) = 0 := funext fun _ => mul_zero _
    rw [ite_eq_right right, ite_eq_right right, zero, mulVec_zero]
    simp [outcomeProb]

/-! ## The theorems have content -/

/-- The advantage needs no absolute value: swapping the two messages changes its sign, and costs nothing. -/
theorem BooleanAdversary.exists_swapped (A : BooleanAdversary S) :
    ∃ A' : BooleanAdversary S, A'.size = A.size ∧ A'.advantage = -A.advantage := by
  let A' : BooleanAdversary S := ⟨A.stateLength, ⟨_, A.choose.2.rename id (Sum.map (Prod.map (· + 1) id) id)⟩, A.guess⟩
  have message (pk β) : A'.message pk β = A.message pk (β + 1) := funext fun _ => congrFun (A.choose.2.run_rename ..) _
  have output (pk c) : A'.output pk c = A.output pk c :=
    congrArg (fun state => A.guess.run (Sum.elim state c) ()) (funext fun _ => congrFun (A.choose.2.run_rename ..) _)
  have opposite : ∀ a b : F2, a = b ↔ ¬a = b + 1 := by decide
  let wins : F2 × Str S.genCoins × Str S.encCoins → Prop := fun (β, x, y) =>
    A.output (S.publicKey x) (S.encrypt (S.publicKey x) (A.message (S.publicKey x) β) y) = β
  have swapped : A'.advantage = (1 - S.game.pr wins) - 1 / 2 := by
    rw [Scheme.game, ← pr_unif_equiv ((Equiv.addRight 1).prodCongr (.refl _)) wins, ← Law.pr_not]
    exact congrArg (· - 1 / 2) (Law.pr_congr _ fun ⟨β, x, y⟩ => by simp only [message, output]; exact opposite _ _)
  exact ⟨A', rfl, swapped.trans (by rw [show A.advantage = S.game.pr wins - 1 / 2 from rfl]; ring)⟩

/-- The same holds for a quantum adversary. -/
theorem QuantumAdversary.exists_swapped {arity : ℕ} (A : QuantumAdversary S arity) :
    ∃ A' : QuantumAdversary S arity, A'.size = A.size ∧ A'.advantage = -A.advantage := by
  let A' : QuantumAdversary S arity := { A with messages := fun β => A.messages (β + 1) }
  let swap : (F2 → Str ℓ) ≃ (F2 → Str ℓ) := (Equiv.addRight 1).arrowCongr (.refl _)
  have twice : ∀ b : F2, b + 1 + 1 = b := by decide
  have prob (pk m c β) : A'.prob pk (swap.symm m) c β = A.prob pk m c β := by
    have same : (fun z : _ → Bool => ∀ β i, z (A.messages (β + 1) i) = F2.toBool (m (β + 1) i)) =
        fun z => ∀ β i, z (A.messages β i) = F2.toBool (m β i) :=
      funext fun z => propext ⟨fun h β => twice β ▸ h (β + 1), fun h β => h (β + 1)⟩
    exact congrArg (fun E => outcomeProb (A.guess.op *ᵥ inputState (F2.toBool ∘ c) (proj E *ᵥ _)) _) same
  let wins : F2 × Str S.genCoins × Str S.encCoins → ℝ := fun (β, x, y) =>
    ∑ m, A.prob (S.publicKey x) m (S.encrypt (S.publicKey x) (m β) y) β
  have total : A'.advantage + 1 / 2 + S.game.ex wins = 1 := by
    rw [advantage, sub_add_cancel, Scheme.game, ← ex_unif_equiv ((Equiv.addRight 1).prodCongr (.refl _)) wins, ← Law.ex_add]
    refine (Law.ex_congr _ fun ⟨β, x, y⟩ => ?_).trans (Law.ex_const _ 1)
    have both (f : F2 → ℝ) : f β + f (β + 1) = ∑ b, f b := by
      rcases F2.eq_zero_or_one β with rfl | rfl
      · exact (Fin.sum_univ_two f).symm
      · exact (add_comm _ _).trans (Fin.sum_univ_two f).symm
    refine Eq.trans ?_ (A.sum_prob (S.publicKey x) fun m => S.encrypt (S.publicKey x) (m (β + 1)) y)
    simp only [← both, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ((swap.symm.sum_comp _).symm.trans (Finset.sum_congr rfl fun m _ => prob ..)) rfl
  exact ⟨A', rfl, by rw [show A.advantage = S.game.ex wins - 1 / 2 from rfl]; linarith⟩

section Content
open Filter Real

/-- The range of `ForLargeRatios` contains the message length of Theorem 1.1, at all large `n`. -/
theorem ForLargeRatios.eventually {P : ℕ → ℕ → Prop} (h : ForLargeRatios P) : ∀ᶠ n : ℕ in atTop, P n ⌈n / logb 2 n⌉₊ := by
  obtain ⟨R₀, holds⟩ := h
  have grows : Tendsto (fun n : ℕ => logb 2 n) atTop atTop := (tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop 4, ((tendsto_rpow_atTop one_half_pos).comp grows).eventually_ge_atTop R₀]
    with n large larger
  exact holds n _ (larger.trans (ratio_bounds large).1) (ratio_bounds large).2

/-- **The remark of Section 1, applied to Theorem 1.1.** Some language in NP needs more than `n (log n)ᶜ` gates. -/
theorem MainTheorem.superlinear (main : MainTheorem) :
    ∃ L ∈ NP, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, InSize .binary (atLength L n) s → n * logb 2 n ^ c < s := by
  obtain ⟨c, pos, S, polyTime, holds⟩ := main
  obtain ⟨L, mem, hard⟩ := lower_bound_is_unavoidable _ S polyTime
  refine ⟨L, mem, c, pos, ?_⟩
  filter_upwards [holds 0, eventually_ge_atTop 8] with n ⟨small, correct, secure, _⟩ large s circuit
  have large : (8 : ℝ) ≤ n := by exact_mod_cast large
  have log_pos : 0 < logb 2 n := logb_pos one_lt_two (by linarith)
  have log_le : logb 2 n ≤ n / 4 + 2 := by
    have four : logb 2 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow, logb_self_eq_one one_lt_two]; norm_num
    have quarter := logb_two_le_self (x := n / 4) (by positivity)
    rw [logb_div (by positivity) (by norm_num), four] at quarter
    linarith
  have long : 2 ≤ n / logb 2 n := (le_div_iff₀ log_pos).2 (by linarith)
  have rare : (2 : ℝ) ^ (-(n / logb 2 n)) ≤ 1 / 4 :=
    (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg long)).trans_eq (by rw [rpow_neg two_pos.le]; norm_num)
  refine not_le.1 fun fits => hard n s (Nat.ceil_pos.2 (by linarith)) small correct (fun A size => ?_) circuit
  exact (secure A (size.trans fits)).trans rare

end Content

namespace Protocol
variable (P : Protocol) {b b' : P.Table}

/-- Alice reads one cell in each block of each row. -/
theorem alice_reads {α : P.AliceCoins} (agree : ∀ u j, b (u, j, P.inner.pos (α u) j) = b' (u, j, P.inner.pos (α u) j)) :
    P.aliceMessage b α = P.aliceMessage b' α ∧ P.aliceSecret b α = P.aliceSecret b' α := by
  have solutions (u) : P.inner.solution (row b u) (α u) = P.inner.solution (row b' u) (α u) :=
    funext fun i => Finset.sum_congr rfl fun j _ => congrArg (· * _) (agree u j)
  have hidden : P.hiddenBits b α = P.hiddenBits b' α := funext fun u => congrArg hiddenBit (solutions u)
  have message : P.aliceMessage b α = P.aliceMessage b' α := by
    unfold aliceMessage
    rw [hidden, funext fun u => congrArg identifier (solutions u)]
  exact ⟨message, by rw [aliceSecret, aliceSecret, hidden, message]⟩

/-- Bob reads one row in each block of rows. -/
theorem bob_reads {γ : P.BobCoins} (agree : ∀ j, row b (j, P.outer.pos γ j) = row b' (j, P.outer.pos γ j)) (y : P.AliceMessage) :
    P.bobMessage b y γ = P.bobMessage b' y γ ∧ P.bobKey b y γ = P.bobKey b' y γ := by
  have solution : P.bobSolution b y γ = P.bobSolution b' y γ := by
    unfold bobSolution PuzzleSystem.solution
    simp only [agree]
  have message : P.bobMessage b y γ = P.bobMessage b' y γ :=
    Prod.ext (congrArg identifier solution) (if_congr (exists_congr fun j => by rw [agree]) rfl rfl)
  exact ⟨message, by rw [bobKey, bobKey, message, solution]⟩

/-- Without the bound on the degree, `KeyDefeatsLowDegree` would fail: the table and the messages determine the key. -/
theorem exists_predictor : ∃ A : P.Transcript → P.Table → ℝ, (∀ t b, |A t b| ≤ 1) ∧
    ((unif (P.Table × P.Coins)).ex fun (b, ω) => A (P.transcript b ω) b * bitSign (P.key b ω)) = 1 :=
  ⟨fun t b => bitSign (P.eveKey b t.1 t.2), fun _ _ => (abs_bitSign _).le,
    (Law.ex_congr _ fun ⟨b, α, γ⟩ => (congrArg (bitSign · * _) (P.eveKey_eq b α γ)).trans (bitSign_mul_self _)).trans
      (Law.ex_const _ 1)⟩

end Protocol

/-- The system of Example 11.3 is not good: the first bits of its four solutions add up to 0. -/
theorem Example.not_good : ¬Example.system.Good := fun good =>
  good.independence (fun _ => ![1, 0, 0]) (by decide +kernel) (by decide +kernel)

end UnconditionalEncryption
