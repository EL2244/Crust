import PermutablePRP.Background.Digits
import PermutablePRP.Quantum.Attackers
import PermutablePRP.Sanity.Classical
import Shared.Quantum.Interactive.Classical

/-!
# Quantum attackers include the classical ones

A quantum attacker can stay in a basis state and give each wire of a Boolean circuit a qubit of its own. So each notion of
security against quantum attackers implies the classical notion, and the quantum conclusions of the two theorems imply the
classical ones.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Matrix Shared.Quantum Shared.Quantum.Interactive

variable {gates : Set QGate} {advice : Advice} {Θ Q' R R' X : Type} [Bits Q'] [Bits R] [Bits R'] [Bits X] {q m n s S : ℕ}
  {ε : ℝ}

/-- The oracle `O θ` on strings is the oracle `O' θ`, with the bits of questions and answers in other places. -/
def Spells (O : Θ → Str q → R) (O' : Θ → Q' → R') : Prop :=
  ∃ ask : Fin q → Idx Q', ∀ j, ∃ i, ∀ θ y, bit j (O' θ y) = bit i (O θ fun k => bit (ask k) y)

/-- Steps that take one basis state to another, with one qubit for each wire of a circuit with an oracle. -/
private theorem exists_steps (universal : Universal gates) {O : Θ → Str q → R} {O' : Θ → Q' → R'} (spells : Spells O O')
    {x : Θ → X} {f : Θ → Fin n → Bool} {W : Set (Θ → F2)} (holds : Holds f m W) (input : ∀ j, (fun θ => bit j (x θ)) ∈ W)
    {U : Set ((Q' → R') → X → F2)} (wires : OracleWires s U) (room : m + 2 + (len R + 1) * s ≤ n) :
    ∃ (g : Θ → Fin n → Bool) (steps : List (OracleStep gates q R n)), steps.length ≤ 8 + 4 * s ∧
      (∀ θ rest, rest 0 = 0 → runSteps (O θ) steps (ket (f θ)) rest = rest (ket (g θ))) ∧
      Holds g (m + 2 + (len R + 1) * s) ((fun u θ => u (O' θ) (x θ)) '' U) := by
  have sub : reversibleGates ⊆ gates := reversibleGates_subset.trans universal.contains
  obtain ⟨ask, read⟩ := spells
  induction wires with
  | start =>
    obtain ⟨f₀, takes₀, holds₀⟩ := holds.gate (by omega) (fun _ _ => 0) (.inr rfl) (.inr rfl)
    obtain ⟨f₁, takes₁, holds₁⟩ := holds₀.gate (by omega) (fun _ _ => 1) (.inr rfl) (.inr rfl)
    obtain ⟨C, size, run⟩ := takes₀.trans takes₁
    refine ⟨f₁, (C.ofSubset sub).map .gate, by simpa using size, fun θ rest _ => ?_, holds₁.mono (by omega) ?_⟩
    · rw [runSteps_gates, QCircuit.op_ofSubset, run]
    rintro _ ⟨_, ⟨_, ⟨j, rfl⟩ | ⟨v, rfl⟩, rfl⟩, rfl⟩
    · exact .inr (.inr (input j))
    · rcases F2.eq_zero_or_one v with rfl | rfl
      exacts [.inr (.inl rfl), .inl rfl]
  | @gate s U a b op _ ha hb ih =>
    rw [Nat.mul_succ (len R + 1)] at room ⊢
    obtain ⟨g, steps, few, run, holds'⟩ := ih (by omega)
    obtain ⟨g', ⟨C, size, run'⟩, holds''⟩ := holds'.gate (by omega) op (.inl ⟨a, ha, rfl⟩) (.inl ⟨b, hb, rfl⟩)
    refine ⟨g', steps ++ (C.ofSubset sub).map .gate, by simp; omega, fun θ rest zero => ?_, holds''.mono (by omega) ?_⟩
    · rw [runSteps_append, run θ _ (runSteps_zero _ _ zero), runSteps_gates, QCircuit.op_ofSubset, run']
    rintro _ ⟨u, rfl | hu, rfl⟩
    exacts [.inl rfl, .inr ⟨u, hu, rfl⟩]
  | @query s U y j _ hy ih =>
    rw [Nat.mul_succ (len R + 1)] at room ⊢
    obtain ⟨g, steps, few, run, holds'⟩ := ih (by omega)
    choose question _ reads using fun k : Fin q => holds'.wire _ ⟨_, hy (ask k), rfl⟩
    let asked (θ : Θ) : Str q := fun k => bit (ask k) (y (O' θ) (x θ))
    obtain ⟨answer, -, holds''⟩ := holds'.write (by omega) fun θ => O θ (asked θ)
    refine ⟨_, steps ++ [.query question answer], by simp; omega, fun θ rest zero => ?_, holds''.mono (by omega) ?_⟩
    · rw [runSteps_append, run θ _ (runSteps_zero _ _ zero), runSteps,
        measureBits_of_certain (x := asked θ) (fun z hz => ?_) fun _ => by simpa [runSteps] using zero]
      · exact congrArg rest (writeBits_ket g answer (fun θ => O θ (asked θ)) θ)
      · obtain rfl : z = g θ := by_contra fun ne => hz (ket_of_ne ne)
        exact readBits_eq_iff.2 fun k => reads k θ
    obtain ⟨i, same⟩ := read j
    rintro _ ⟨u, rfl | hu, rfl⟩
    exacts [.inr ⟨i, funext fun θ => (same θ _).symm⟩, .inl ⟨u, hu, rfl⟩]

/-- Every Boolean circuit with oracle gates is an attacker. -/
theorem QuantumAttacker.exists_of_oracleCircuit (universal : Universal gates) {O : Θ → Str q → R} {O' : Θ → Q' → R'}
    (spells : Spells O O') {B : (Q' → R') → X → Str m} (circuit : HasOracleCirc B S) :
    ∃ A : QuantumAttacker gates advice q R X m, A.size ≤ len X + (len R + 5) * S + 10 ∧
      ∀ θ x y, A.prob (O θ) x y = if B (O' θ) x = y then 1 else 0 := by
  obtain ⟨s, small, U, wires, outputs⟩ := circuit
  have empty : Holds (fun (_ : Θ × X) (_ : Fin (len X + 2 + (len R + 1) * s)) => false) 0 ∅ :=
    ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  obtain ⟨input, -, written⟩ := empty.write (X := X) (by omega) Prod.snd
  have spells' : Spells (fun p : Θ × X => O p.1) fun p => O' p.1 :=
    spells.imp fun _ h j => (h j).imp fun _ h p => h p.1
  obtain ⟨g, steps, few, run, holds⟩ := exists_steps universal spells' (x := Prod.snd) written (fun j => .inr ⟨j, rfl⟩) wires
    (by omega)
  choose output _ reads using fun j : Fin m => holds.wire _ ⟨_, outputs ⟨j, ()⟩, rfl⟩
  refine ⟨⟨_, zeros, Advice.allows_iff.2 Advice.permits_zeros, input, steps, output⟩, ?_, fun θ x y => ?_⟩
  · have := Nat.mul_le_mul_left (len R + 5) small
    simp only [size]
    nlinarith
  refine (congrArg (runSteps _ steps · _) (writeBits_ket (fun _ _ => false) input Prod.snd (θ, x))).trans ?_
  refine (run (θ, x) _ (by simp [outcomeProb])).trans ?_
  rw [outcomeProb_ket]
  refine if_congr ((forall_congr' fun j => ?_).trans funext_iff.symm) rfl rfl
  rw [reads]
  exact (by decide : ∀ u v : F2, decide (u = 1) = decide (v = 1) ↔ u = v) _ _

/-- The oracle on strings is the oracle for `π` and its inverse. -/
theorem spells_cipherOracle (N : ℕ) : Spells (cipherOracle (N := N)) Cryptography.bothWays := by
  have digits (x : Fin N) : bin (Nat.clog 2 N) x = fun i => bit (α := Fin N) i x := funext fun i => binDigit_eq_cast x i
  refine ⟨Fin.cons (.inl ()) .inr, fun j => ⟨⟨j, ()⟩, fun π y => ?_⟩⟩
  have question : (fun k => bit ((Fin.cons (.inl ()) .inr : Fin (Nat.clog 2 N + 1) → Idx (Bool × Fin N)) k) y) =
      (Fin.cons (if y.1 then 1 else 0) (bin _ y.2) : Str (Nat.clog 2 N + 1)) :=
    funext fun k => Fin.cases rfl (fun i => (congrFun (digits y.2) i).symm) k
  have answer : cipherOracle π (Fin.cons (if y.1 then 1 else 0) (bin _ y.2)) = bin _ (Cryptography.bothWays π y).val := by
    rcases y with ⟨_ | _, x⟩ <;> simp [cipherOracle, num_bin (x.2.trans_le (Nat.le_pow_clog one_lt_two N))]
  rw [question, answer, digits]
  rfl

theorem PostQuantumStrongPRP.strongPRP (universal : Universal gates) {lam N : ℕ} {E : Str lam → Perm (Fin N)}
    (h : PostQuantumStrongPRP gates advice E ((Nat.clog 2 N + 5) * S + 10) ε) : StrongPRP E S ε := fun D circuit => by
  obtain ⟨A, small, same⟩ := QuantumAttacker.exists_of_oracleCircuit (advice := advice) universal (spells_cipherOracle N)
    (B := fun O (_ : Unit) (_ : Fin 1) => D O) (HasOracleCirc.of_readsOff circuit fun _ => ⟨_, bit_mem_inputs (α := F2) (), fun _ _ => rfl⟩)
  simpa [same, idealPermutation, Law.pr_eq, ex_law, funext_iff] using h A (by simpa using small)

theorem PostQuantumAdaptivelyOneWay.adaptivelyOneWay (universal : Universal gates) {PK SK : Type} [Bits PK]
    {T : TrapdoorPermutation n PK SK} (h : PostQuantumAdaptivelyOneWay gates advice T (len PK + n + (n + 6) * S + 10) ε) :
    T.AdaptivelyOneWay S ε := fun B circuit => by
  have spells : Spells (fun O : Str n → Option (Str n) => O) fun O => O := ⟨fun k => ⟨k, ()⟩, fun j => ⟨j, fun _ _ => rfl⟩⟩
  have width : len (Option (Str n)) = n + 1 := by simp [add_comm]
  obtain ⟨A, small, same⟩ := QuantumAttacker.exists_of_oracleCircuit (advice := advice) universal spells circuit
  simpa only [same, Law.pr_eq] using h A (by simpa [width] using small)

/-- The quantum conclusion of Theorem 1.1 includes the classical one. -/
theorem PostQuantumPermutablePRPExists.classical (universal : Universal gates)
    (h : PostQuantumPermutablePRPExists gates advice Polynomially) : PermutablePRPExists Polynomially := by
  obtain ⟨P, efficient, correct, secure⟩ := h
  refine ⟨P, efficient, correct, fun c => ?_⟩
  filter_upwards [secure (2 * c + 1), Filter.eventually_ge_atTop 16] with lam secure large N hN
  have pos : 0 < lam ^ c := Nat.pow_pos (by omega)
  have room : 16 * (lam ^ c * lam ^ c) ≤ lam ^ (2 * c + 1) := by
    rw [pow_succ', two_mul, pow_add]
    exact Nat.mul_le_mul_right _ large
  have square : lam ^ c ≤ lam ^ c * lam ^ c := Nat.le_mul_self _
  have loss : (1 / (lam ^ (2 * c + 1) : ℕ) : ℝ) ≤ 1 / (lam ^ c : ℕ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 (by omega))
  have digits := Nat.mul_le_mul_right (lam ^ c) (Nat.clog_le_of_le_pow hN)
  obtain ⟨strong, hides⟩ := secure N (hN.trans (Nat.pow_le_pow_right two_pos (by omega)))
  refine ⟨PostQuantumStrongPRP.strongPRP (advice := advice) universal fun A small => (strong A (small.trans ?_)).trans loss,
    fun side Γ few => ((hides side Γ (by omega)).indist universal.contains (by omega)).mono le_rfl loss⟩
  rw [add_mul]
  omega

/-- The quantum conclusion of Theorem 1.2 includes the classical one. -/
theorem PostQuantumTrapdoorPermutationExists.classical (universal : Universal gates)
    (h : PostQuantumTrapdoorPermutationExists gates advice Polynomially) : TrapdoorPermutationExists Polynomially := by
  obtain ⟨p, s, T, efficient, correct, secure⟩ := h
  have keys : Samplable fun n => (T n).gen.map Prod.fst := by efficient [efficient.gen.call]
  have length := keys.length
  exact ⟨p, s, T, efficient, correct, Polynomially.of_reduces secure (.of_polynomial_loss
    (fun n S => p n + n + (n + 6) * S + 10) (fun _ _ => 1)
    (.of_forall fun n S ε _ h => PostQuantumAdaptivelyOneWay.adaptivelyOneWay (advice := advice) universal (by simpa using h)) (by ptime)
    (fun _ _ _ _ _ h hS hε A size => (h A (size.trans hS)).trans hε)
    fun _ _ _ _ _ h hS hε A small => (h A (small.mono hS)).trans hε)⟩

end PermutablePRP
