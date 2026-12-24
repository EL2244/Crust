import QuantumOracleQueries.Background.Compiling.Boolean

/-!
# Classical polynomial time inside a quantum circuit

This is Bennett's trick: run a Boolean circuit, use its result, and run it backwards to clean up. The result is first used
as a phase. Between two Hadamard gates a phase flips a bit, and flipping bits gives every classical involution.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Complexity Shared.Quantum

/-- Compute, apply a phase, and uncompute. -/
theorem implements_diagonal {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {U U' : Op (ι ⊕ κ → Bool)}
    {g : (ι → Bool) → ι ⊕ κ → Bool} (computes : ∀ x, U *ᵥ ket (Sum.elim x fun _ => false) = ket (g x)) (undoes : U' * U = 1)
    (phase : (ι ⊕ κ → Bool) → ℂ) : Implements (U' * diagonal phase * U) (diagonal fun x => phase (g x)) := fun x => by
  have turns (z) : diagonal phase *ᵥ ket z = phase z • ket z := funext fun y => by by_cases h : y = z <;> simp [ket_apply, h]
  rw [inputState_zeros, ← mulVec_mulVec, ← mulVec_mulVec, computes, turns, mulVec_smul, ← computes, mulVec_mulVec, undoes,
    one_mulVec, ← sideBySide_ket]
  ext z
  by_cases h : z ∘ Sum.inl = x <;> simp [sideBySide, zeros, ket_apply, h]

namespace Compiles
variable {α M : Type} [Coded M] {e : α → Tree} {O : M → QGate}
  {ι κ : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)] {test : ∀ a, (ι a → Bool) → Bool} {t : ∀ a, ι a}

/-! ## Phases -/

/-- The gate `S = T²`. -/
theorem quarterTurn_qubit (hι : Listed e ι) (ht : PTime e t) :
    Compiles e (fun a => diagonal fun z : ι a → Bool => if z (t a) then Complex.I else 1) O := by
  refine (standardGate (2 + 4) hι (ht.cons .nil)).congr fun a => Eq.symm ?_
  have quarter : Complex.exp (((2 : ℕ) * Real.pi / 4 : ℝ) * Complex.I) = Complex.I :=
    (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_div_two_mul_I
  refine (gateOn_ofFn (.phase ((2 : ℕ) * Real.pi / 4)) (wire₁ (t a))).trans ?_
  rw [QGate.phase_matrix, quarter]
  exact onWires_diagonal _ _

/-- The phase `i` on the strings that pass a test. -/
theorem quarterTurn (hι : Listed e ι) (htest : PTime (ext e fun a => ι a → Bool) fun p => test p.1 p.2) :
    Compiles e (fun a => diagonal fun z => if test a z then Complex.I else 1) O := by
  obtain ⟨N, hN, run⟩ := PTime.exists_netlist (e := e)
    (f := fun a (x : ι a → F2) (_ : Unit) => F2.ofBool (test a fun i => F2.toBool (x i))) (by ptime) hι
  have hC : PTime e fun a => (N a).2 := by ptime
  obtain ⟨U, hU, computes⟩ := exists_compiles_wireValues (s := fun a => (N a).1) hι (by ptime) hC
  have turn := quarterTurn_qubit (O := Empty.elim) hU.listed (PTime.app _ _ hC.gatesOut (.const ()))
  refine ((((hU.conjTranspose.mul turn).mul hU).hide fun a =>
    implements_diagonal (computes a) (hU.isUnitary a) _).withOracle O).congr fun a => ?_
  simp only [wireValues_out, show (N a).2.run = _ from run a, Function.comp_apply, F2.toBool_ofBool]

/-- A phase that is a classically computed power of `i`. -/
protected theorem phase {f : ∀ a, (ι a → Bool) → ℕ} (hι : Listed e ι)
    (hf : PTime (ext e fun a => ι a → Bool) fun p => f p.1 p.2) :
    Compiles e (fun a => diagonal fun z => Complex.I ^ f a z) O := by
  have above (k : ℕ) := quarterTurn (O := O) (test := fun a z => decide (k < f a z % 4)) hι (by ptime)
  refine (((above 0).mul (above 1)).mul (above 2)).congr fun a => ?_
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun z => ?_)
  rw [Complex.I_pow_eq_pow_mod]
  obtain h | h | h | h : f a z % 4 = 0 ∨ f a z % 4 = 1 ∨ f a z % 4 = 2 ∨ f a z % 4 = 3 := by omega
  all_goals simp [h, pow_succ]

/-- A minus sign on the strings that pass a test. -/
protected theorem sign (hι : Listed e ι) (htest : PTime (ext e fun a => ι a → Bool) fun p => test p.1 p.2) :
    Compiles e (fun a => diagonal fun z => if test a z then -1 else 1) O :=
  (Compiles.phase (f := fun a z => if test a z then 2 else 0) hι (by ptime)).congr fun a => by
    simp only [pow_ite, Complex.I_sq, pow_zero]

/-! ## Permutations -/

/-- Between two Hadamard gates, a sign becomes a flip. -/
theorem flip_of_sign (h : Compiles e (fun a => diagonal fun z => if z (t a) && test a z then -1 else 1) O) (ht : PTime e t)
    (ignores : ∀ a, DependsOn (test a) {t a}ᶜ) : Compiles e (fun a => basisMap (flipIf (t a) (test a))) O :=
  (((Compiles.hadamardOn h.listed ht).mul h).mul (.hadamardOn h.listed ht)).congr fun a =>
    (hadamardOn_sign_hadamardOn _ _ (apply_update_of_dependsOn (ignores a))).symm

/-- Adding a computed string to the qubits, if no qubit is both read and written. -/
theorem addBits {g : ∀ a, (ι a → Bool) → ι a → Bool} (hι : Listed e ι)
    (hg : PTime (ext e fun a => ι a → Bool) fun p => g p.1 p.2)
    (apart : ∀ a i, (∀ z, g a z i = false) ∨ DependsOn (g a) {i}ᶜ) :
    Compiles e (fun a => basisMap fun z i => xor (z i) (g a z i)) O := by
  have oneBit : Compiles (ext e ι) (fun p => basisMap (flipIf p.2 fun z => g p.1 z p.2)) O :=
    (Compiles.sign (hι.pull _ ptree_ext) (by ptime)).flip_of_sign .var fun ⟨a, i⟩ _ _ same =>
      (apart a i).elim (fun unwritten => (unwritten _).trans (unwritten _).symm) fun unread => congrFun (unread same) i
  refine (accumulate (V := fun a i => basisMap (flipIf i fun z => g a z i))
    (fun a s => basisMap fun z i => xor (z i) (decide (i ∈ s) && g a z i)) hι hι oneBit (fun a => ?_)
    fun a s i new => ?_).congr fun a => by simp
  · exact (congrArg basisMap (by ext; simp)).trans basisMap_id
  · have same (z) : g a (flipIf i (fun z => g a z i) z) = g a z :=
      (apart a i).elim (fun unwritten => by simp [flipIf, unwritten]) fun unread => apply_update_of_dependsOn unread _ _
    rw [basisMap_mul_basisMap]
    refine congrArg basisMap (funext fun z => funext fun j => ?_)
    rw [Function.comp_apply, same]
    by_cases eq : j = i <;> simp [flipIf, eq, new]

/-- `|x, y⟩ ↦ |x, y ⊕ f x⟩`, for any `f` in polynomial time. -/
protected theorem xorOracle {f : ∀ a, (ι a → Bool) → κ a → Bool} (hι : Listed e ι) (hκ : Listed e κ)
    (hf : PTime (ext e fun a => ι a → Bool) fun p => f p.1 p.2) : Compiles e (fun a => xorOracle (f a)) O := by
  refine (addBits (g := fun a z j => Sum.elim (fun _ => false) (fun k => f a (fun i => z (.inl i)) k) j) (hι.sum hκ)
    (by ptime) ?_).congr fun a => congrArg basisMap (by ext z (_ | _) <;> simp [comp_def])
  rintro a (i | k)
  exacts [.inl fun _ => rfl, .inr fun _ _ same => by simp [same]]

/-- A classical involution: `|x, 0⟩ ↦ |x, x ⊕ f x⟩ ↦ |f x, x ⊕ f x⟩ ↦ |f x, 0⟩`. -/
protected theorem basisMap {f : ∀ a, (ι a → Bool) → ι a → Bool} (hι : Listed e ι)
    (hf : PTime (ext e fun a => ι a → Bool) fun p => f p.1 p.2) (involutive : ∀ a, Function.Involutive (f a)) :
    Compiles e (fun a => basisMap (f a)) O := by
  have difference := Compiles.xorOracle (O := O) (f := fun a x i => xor (x i) (f a x i)) hι hι (by ptime)
  have change := addBits (O := O) (g := fun a (z : ι a ⊕ ι a → Bool) j => Sum.elim (fun i => z (.inr i)) (fun _ => false) j)
    (hι.sum hι) (by ptime) (by rintro a (i | i); exacts [.inr fun _ _ same => by simp [same], .inl fun _ => rfl])
  replace change := change.congr (V := fun a => basisMap fun z => Sum.elim (fun i => xor (z (.inl i)) (z (.inr i))) (z ∘ .inr))
    fun a => congrArg basisMap (by ext z (_ | _) <;> simp)
  refine ((difference.mul change).mul difference).hide fun a => implements_basisMap fun x => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, xorOracle_mulVec_ket, basisMap_mulVec_ket, xorOracle_mulVec_ket]
  simp [involutive a x]

end Compiles
end QuantumOracleQueries
