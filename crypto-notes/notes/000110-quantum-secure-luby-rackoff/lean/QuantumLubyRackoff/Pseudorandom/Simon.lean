import QuantumLubyRackoff.Attacks
import QuantumLubyRackoff.Pseudorandom.Hybrids
import Shared.Quantum.Circuits.Parallel
import Shared.Quantum.Circuits.Reversible
import Shared.Quantum.Circuits.Measuring
import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces

/-! # Simon's test as a circuit of polynomial size

Each run is a call between two Hadamard transforms. Gaussian elimination then decides whether the outcomes are orthogonal to
some `s ≠ 0`. So the attackers of Corollary 13.1 break the networks with one round fewer. -/

noncomputable section
namespace QuantumLubyRackoff.Simon
open Matrix Finset Function Shared.Quantum Reduction
open Complexity (Idx Bits F2 HasCirc IsProj len kernelProjection)
open Cryptography (HasOracleCirc)
variable {gates : Set QGate} {d n m : ℕ}

/-- The qubits of one run. -/
abbrev Wires (d n : ℕ) : Type := Idx (Word d) ⊕ Idx (Word n)

/-- A word and the qubits that hold it. -/
def spell (d : ℕ) : Word d ≃ (Idx (Word d) → Bool) := .ofBijective toBools ⟨toBools_injective, toBools_surjective⟩

theorem hadamardTransform_spell (z x : Word d) :
    hadamardTransform _ (spell d z) (spell d x) = (((√(2 ^ d))⁻¹ : ℝ) : ℂ) * (bitSign (z ⬝ᵥ x) : ℝ) := by
  rw [hadamardTransform_apply, Complexity.card_idx, show len (Word d) = d by simp, dotProduct, bitSign_sum, Complex.ofReal_prod]
  refine congrArg _ (prod_equiv (Equiv.sigmaUnique (Fin d) fun _ => Unit) (by simp) fun i _ => ?_)
  show (if decide (z i.1 = 1) && decide (x i.1 = 1) then -1 else 1) = ((bitSign (z i.1 * x i.1) : ℝ) : ℂ)
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (z i.1) with h | h <;>
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x i.1) with h' | h' <;> simp [h, h', bitSign_zero, bitSign_one]

/-- The operator of one run. -/
def runOp (g : Word d → Word n) : Op (Wires d n → Bool) :=
  onWires Embedding.inl (hadamardTransform _) * (oracleGate g * onWires Embedding.inl (hadamardTransform _))

theorem runOp_mulVec_zeros (g : Word d → Word n) (z : Word d) (y : Word n) :
    (runOp g *ᵥ zeros) (Sum.elim (spell d z) (spell n y)) = run g (z, y) := by
  have called (x : Word d) : (oracleGate g *ᵥ sideBySide (uniformKet _) zeros) (Sum.elim (spell d x) (spell n y)) =
      (((√(2 ^ d))⁻¹ : ℝ) : ℂ) * if g x = y then 1 else 0 := by
    rw [oracleGate, xorOracle, basisMap_mulVec_of_involutive fun v => by ext (_ | _) <;> simp]
    have value : (fun k => xor (spell n y k) (toBools (g x) k)) = toBools (y + g x) := funext fun k => (toBools_add _ _ k).symm
    have zero : (fun _ => false) = toBools (0 : Word n) := funext fun k => by simp [toBools, Complexity.bit_zero]
    have asked : extend toBools (fun x => toBools (g x)) (fun _ _ => false) (spell d x) = toBools (g x) :=
      toBools_injective.extend_apply _ _ x
    simp only [Function.comp_apply, sideBySide, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, asked, value, zeros, ket_apply]
    rw [zero]
    simp [toBools_injective.eq_iff, uniformKet, Complexity.card_idx, ← ZModModule.sub_eq_add, sub_eq_zero, eq_comm]
  rw [runOp, ← mulVec_mulVec, ← mulVec_mulVec, ← sideBySide_zeros, onWires_inl_sideBySide, hadamardTransform_mulVec_zeros,
    onWires_mulVec, mulVec, dotProduct, ← (spell d).sum_comp]
  have root : (((√(2 ^ d))⁻¹ : ℝ) : ℂ) * (((√(2 ^ d))⁻¹ : ℝ) : ℂ) = (2 ^ d)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    simp
  simp only [overwrite_inl, Sum.elim_comp_inr, called, run, Cube.coeffAt, ex_unif, card_word]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [show Sum.elim (spell d z) (spell n y) ∘ Embedding.inl = spell d z from rfl, hadamardTransform_spell]
  split_ifs
  · push_cast at root ⊢
    linear_combination (bitSign (z ⬝ᵥ x) : ℝ) * root
  · simp

variable {X Y ι α : Type} [Bits X] [Bits Y] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- A circuit with the oracle `O` applies `U O`. It has at most `s` gates and `a` spare qubits. -/
abbrev Applies (gates : Set QGate) (U : (X → Y) → Op (ι → Bool)) (s a : ℕ) : Prop :=
  OracleImplementable gates (fun O (_ : Unit) => oracleGate O) U s s a

theorem Applies.blockwise {U : (X → Y) → Op (ι → Bool)} {s a : ℕ} (h : Applies gates U s a) :
    Applies gates (fun O => blockwise fun _ : α => U O) (Fintype.card α * s) a := by
  suffices ∀ T : Finset α, Applies gates (fun O => Shared.Quantum.blockwise fun b => if b ∈ T then U O else 1) (#T * s) a by
    simpa using this univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨[], Nat.zero_le _, Nat.zero_le _, fun _ => by simpa [blockwise_one, QOracleCircuit.op] using implements_one⟩
  | insert b T new ih =>
    rw [card_insert_of_notMem new, add_one_mul, add_comm]
    refine (((h.onWires (Embedding.sectR b ι)).mul ih).congr fun O => ?_).mono le_rfl le_rfl (max_self a).le
    rw [onWires_block, blockwise_mul]
    exact congrArg _ (funext fun c => by by_cases e : c = b <;> simp [e, new])

/-- Run the circuit, and accept if a Boolean circuit accepts the outcome. -/
theorem Applies.exists_attacker (hG : IsGateSet gates) {U : (X → Y) → Op (ι → Bool)} {s a t : ℕ} (h : Applies gates U s a)
    {test : (ι → Bool) → Bool} (small : HasCirc test t) : ∃ D : CircuitAttacker gates X Y,
      D.size ≤ s + a + 9 * t + Fintype.card ι + 2 ∧ ∀ O, acceptance D O = outcomeProb (U O *ᵥ zeros) (test · = true) := by
  have one : HasCirc (fun x (_ : Unit) => test x) t := let ⟨n, hn, S, hS, h⟩ := small; ⟨n, hn, S, hS, fun j => h j.2⟩
  obtain ⟨C, short, -, correct⟩ := (OracleImplementable.const (implementable_xorOracle hG.contains one)).mul (h.onWires .inl)
  obtain ⟨D, -, length, qubits, same⟩ := exists_numbered C (.inl (.inr ()))
  refine ⟨D, ?_, fun O => ?_⟩
  · simp only [OracleCircuitAlgorithm.size, length, qubits, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at short ⊢
    omega
  · rw [same, ← sideBySide_zeros, (correct O).mulVec_eq]
    refine (outcomeProb_sideBySide_left _ isState_zeros fun z : ι ⊕ Unit → Bool => z (.inr ()) = true).trans ?_
    rw [← mulVec_mulVec, ← sideBySide_zeros, onWires_inl_sideBySide, xorOracle,
      basisMap_mulVec_of_involutive fun v => by ext (_ | _) <;> simp]
    refine (outcomeProb_dependent (U O *ᵥ zeros) (fun y v => zeros fun k => xor (v k) (test y)) _).trans ?_
    rw [outcomeProb_eq]
    refine sum_congr rfl fun y _ => ?_
    have written : (fun v : Unit → Bool => zeros fun k => xor (v k) (test y)) = ket fun _ => test y := funext fun v => by
      simp only [zeros, ket_apply, funext_iff]
      exact if_congr (forall_congr' fun k => by cases v k <;> cases test y <;> simp) rfl rfl
    rw [written, outcomeProb_ket, mul_ite, mul_one, mul_zero]
    rfl

theorem kernelProjection_ne_zero {A : Matrix (Fin m) (Fin d) F2} : kernelProjection A ≠ 0 ↔ ∃ s ≠ 0, ∀ i, A i ⬝ᵥ s = 0 := by
  refine ⟨fun ne => ?_, fun ⟨s, ne, hs⟩ zero => ne ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, (kernelProjection A)ᵀ j ≠ 0 := Function.ne_iff.1 fun h => ne (transpose_eq_zero.1 h)
    exact ⟨_, hj, fun i => congrFun (congrFun (Complexity.mul_kernelProjection A) i) j⟩
  · rw [← Complexity.kernelProjection_mulVec A (funext hs), zero, zero_mulVec]

theorem elimination_small : Cryptography.PolySize fun n (A : Matrix (Fin (5 * n)) (Fin (n + 1)) F2) =>
    decide (kernelProjection A ≠ 0) :=
  Cryptography.Efficient.polySize (by efficient)

/-- **Simon's test** with `5 n` runs, as a circuit. -/
theorem exists_circuit (hG : IsGateSet gates) : ∃ S, Shared.PolyBounded S ∧
    ∀ n, ∃ D : CircuitAttacker gates (Word (n + 1)) (Word n), D.size ≤ S n ∧ ∀ g, acceptance D g = passes (5 * n) g := by
  obtain ⟨t, polynomial, small⟩ := elimination_small
  refine ⟨fun n => 5 * n * (2 * n + 3) + 9 * t n + 5 * n * (2 * n + 1) + 2, by fun_prop, fun n => ?_⟩
  have transform := OracleImplementable.const (O := fun (O : Word (n + 1) → Word n) (_ : Unit) => oracleGate O)
    ((implementable_hadamardTransform hG.contains).onWires (Embedding.inl : _ ↪ Wires (n + 1) n))
  have once : Applies gates (runOp (d := n + 1) (n := n)) (2 * n + 3) 0 :=
    ((transform.mul ((OracleImplementable.query (a := 0) () (.refl _)).mul transform)).congr fun _ => by
      rw [onWires_refl, runOp]).mono (by simp [Complexity.card_idx]; omega) (by omega) le_rfl
  let outcomes (z : Fin (5 * n) × Wires (n + 1) n → Bool) : Matrix (Fin (5 * n)) (Fin (n + 1)) F2 :=
    fun i j => Complexity.bit (α := Bool) () (z (i, .inl ⟨j, ()⟩))
  have reads : IsProj outcomes := .pi fun i => .pi fun j => (IsProj.apply (δ := fun _ => Bool) _).bit _
  obtain ⟨D, size, same⟩ := (once.blockwise (α := Fin (5 * n))).exists_attacker hG ((small n).comp_proj reads)
  refine ⟨D, size.trans (by simp [Complexity.card_idx]; ring_nf; omega), fun g => ?_⟩
  let e : (Fin (5 * n) → Word (n + 1) × Word n) ≃ (Fin (5 * n) × Wires (n + 1) n → Bool) :=
    (Equiv.piCongrRight fun _ => ((spell _).prodCongr (spell _)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
      (Equiv.curry _ _ _).symm
  have start : zeros = fun x : Fin (5 * n) × Wires (n + 1) n → Bool => ∏ a, zeros (curry x a) := funext fun x => by
    simp only [zeros, ket_apply, Fintype.prod_ite_zero, prod_const_one, funext_iff, Prod.forall]
    rfl
  rw [same, passes, start, blockwise_mulVec_prod, ← outcomeProb_comp_equiv _ _ e]
  congr 1
  · exact funext fun z => prod_congr rfl fun i _ => runOp_mulVec_zeros g (z i).1 (z i).2
  · have rows (z) : outcomes (e z) = fun i => (z i).1 := funext₂ fun i j => (bit_eq_ite ((z i).1 j)).symm
    simp only [rows, decide_eq_true_eq]
    exact funext fun z => propext kernelProjection_ne_zero

/-- So two oracles do not look alike if a small circuit `g` turns them into functions that the test tells apart. -/
theorem not_lookAlike (hG : IsGateSet gates) {X : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Complexity.Faithful (X n)]
    {μ ν : ∀ n, Law (X n → Block n)} (g : ∀ n, (X n → Block n) → Word (n + 1) → Word n)
    (circuit : ∀ n, HasOracleCirc (g n) (7 * n)) (short : Shared.PolyBounded fun n => len (X n))
    (apart : ∀ n, 1 - 1090 / 2 ^ n ≤
      |((μ n).ex fun O => passes (5 * n) (g n O)) - (ν n).ex fun O => passes (5 * n) (g n O)|) : ¬LookAlike gates μ ν := by
  intro alike
  obtain ⟨S, polynomial, test⟩ := exists_circuit hG
  have behind := alike.behind hG (X := fun n => Word (n + 1)) (Y := Word) (fun _ => toBools_surjective) (fun _ => .pure ())
    (fun n _ => g n) (fun n _ _ => circuit n) (by simp; fun_prop)
  obtain ⟨n, secure, large⟩ := ((eventually_le_half behind polynomial 0).and (Filter.eventually_ge_atTop 12)).exists
  obtain ⟨D, size, same⟩ := test n
  have wins := (apart n).trans_eq (show _ = circuitAdvantage D ((μ n).map (g n)) ((ν n).map (g n)) by
    simp only [circuitAdvantage, circuitAccepts_eq, Law.ex_map, same])
  have few : (1090 : ℝ) / 2 ^ n ≤ 1090 / 2 ^ 12 := by gcongr; norm_num
  have := wins.trans (secure D size)
  norm_num at this few
  linarith

theorem isProj_plaintext : IsProj (plaintext (n := n)) :=
  have reads (i : Fin (n + 1)) : IsProj fun x : Word (n + 1) => x i := .apply i
  (IsProj.pi fun i : Fin n => reads i.succ).prodMk (.pi fun _ : Fin n => reads 0)

/-- Both attackers add the right half of the plaintext to the right half of an answer. -/
theorem hasCirc_keep : HasCirc (fun p : Word (n + 1) × Block n => p.2.2 + (plaintext p.1).2) (0 + 0 + len (Word n)) :=
  IsProj.id.snd.snd.hasCirc.add (isProj_plaintext.comp IsProj.id.fst).snd.hasCirc

theorem _root_.QuantumLubyRackoff.three_rounds_not_prp : ThreeRoundsNotPRP := fun _ hG F =>
  not_lookAlike hG (fun _ => keptOfThree)
    (fun n => ((HasOracleCirc.query.comp_proj isProj_plaintext).share hasCirc_keep.hasOracleCirc).mono (by simp; omega))
    (by simp; fun_prop) fun n => test_separates keptOfThree _ (by omega) (fun hn x => ⟨_, redraws_keptOfThree hn x⟩) _
      fun _ O hO => by
        obtain ⟨f, -, rfl⟩ := Law.mem_support_map (μ := F n) (f := fun f => ⇑(feistel (curry f))).1 hO
        exact hasPeriod_keptOfThree _

theorem _root_.QuantumLubyRackoff.four_rounds_not_strong_prp : FourRoundsNotStrongPRP := fun _ hG F => by
  refine not_lookAlike hG (fun _ => keptOfFour) (fun n => ?_) (by simp; fun_prop) fun n =>
    test_separates keptOfFour _ (by omega) (fun hn x => ⟨_, redraws_thereAndBack hn x⟩) _ fun _ O hO => ?_
  · have there : HasOracleCirc (fun (O : Bool × Block n → Block n) x => O (false, plaintext x)) _ :=
      HasOracleCirc.query.comp_proj ((IsProj.const false).prodMk isProj_plaintext)
    have turn : HasCirc (fun y : Block n => (true, y + (0, 1))) (0 + (0 + 0 + len (Block n))) :=
      (IsProj.const true).hasCirc.prodMk (IsProj.id.hasCirc.add (IsProj.const _).hasCirc)
    exact ((HasOracleCirc.query.comp (turn.hasOracleCirc.comp there)).share hasCirc_keep.hasOracleCirc).mono (by simp; omega)
  · obtain ⟨f, -, rfl⟩ := Law.mem_support_map (μ := F n) (f := fun f => bothWays (feistel (curry f))).1 hO
    exact hasPeriod_keptOfFour _

end QuantumLubyRackoff.Simon
