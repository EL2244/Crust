import LossyFunctions.OneShot.Definitions
import Shared.Quantum.Circuits.Uniform
import Shared.Complexity.Bits.Strings

/-!
# Numbered gates on basis states

A basis state is given by an infinite row of bits, of which a circuit on `q` qubits sees the first `q`. Registers are
placed at offsets in the row, and all other bits are zero.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Function Matrix Shared.Quantum

variable {q m l o t : ℕ}

/-- The operator of a circuit on `q` qubits. -/
abbrev act (q : ℕ) (code : QuantumCode) : Op (Fin q → Bool) := codeOp numberedGate q code

/-- The basis state that holds the first `q` bits of a row. -/
def basis (q : ℕ) (z : ℕ → F2) : Ket (Fin q → Bool) := ket fun j => decide (z j = 1)

/-- The row with the string `x` at the offset `o`. -/
def place (o : ℕ) (x : Str m) : ℕ → F2 := fun j => if h : o ≤ j ∧ j - o < m then x ⟨j - o, h.2⟩ else 0

@[simp] theorem place_zero : place o (0 : Str m) = 0 := funext fun j => by simp [place]
@[simp] theorem place_nil (x : Str 0) : place o x = 0 := funext fun j => by simp [place]
theorem place_inside (x : Str m) (j : Fin m) : place o x (o + j) = x j := by simp [place]
theorem place_outside (x : Str m) {j : ℕ} (h : j < o ∨ o + m ≤ j) : place o x j = 0 := dite_eq_right (by omega)

theorem place_append (x : Str m) (y : Str l) : place o (Fin.append x y) = place o x + place (o + m) y := by
  funext j
  rw [Pi.add_apply]
  by_cases h : j < o ∨ o + (m + l) ≤ j
  · rw [place_outside _ h, place_outside x (by omega), place_outside y (by omega), add_zero]
  obtain ⟨i, rfl⟩ : ∃ i : Fin (m + l), j = o + i := ⟨⟨j - o, by omega⟩, by dsimp only; omega⟩
  rw [place_inside]
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left, Fin.val_castAdd, place_inside, place_outside y (by omega), add_zero]
  | right i => rw [Fin.append_right, Fin.val_natAdd, ← add_assoc, place_inside, place_outside x (by omega), zero_add]

theorem place_snoc (x : Str m) (b : F2) :
    place o (Fin.snoc x b : Str (m + 1)) = place o x + Pi.single (o + m) b := by
  rw [← Fin.append_right_eq_snoc x fun _ => b, place_append]
  exact congrArg _ (funext fun j => by simp only [place, Pi.single_apply]; split_ifs <;> first | rfl | omega)

theorem place_fit_succ (x : Str m) (g : Fin m) :
    place o (fit (g + 1) x) = place o (fit g x) + Pi.single (o + g) (x g) := by
  rw [← place_snoc]
  exact congrArg _ (funext fun j => by cases j using Fin.lastCases <;> simp [fit])

theorem basis_add_single (z : ℕ → F2) (t : Fin q) (b : F2) :
    basis q (z + Pi.single t.val b) = ket (update (fun j : Fin q => decide (z j = 1)) t (decide (z t + b = 1))) :=
  congrArg ket (funext fun j => by by_cases h : j = t <;> simp [h, Fin.val_inj])

theorem diagonal_mulVec_basis (d : (Fin q → Bool) → ℂ) (z : ℕ → F2) :
    diagonal d *ᵥ basis q z = (d fun j => decide (z j = 1)) • basis q z := by
  rw [basis, ket, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul']

/-! ## Sequences of gates -/

theorem act_append (code code' : QuantumCode) (ψ : Ket (Fin q → Bool)) :
    act q (code ++ code') *ᵥ ψ = act q code' *ᵥ act q code *ᵥ ψ := by
  rw [act, codeOp_append, mulVec_mulVec]

theorem act_flatMap {code : Fin m → QuantumCode} (ψ : ℕ → Ket (Fin q → Bool))
    (h : ∀ g, act q (code g) *ᵥ ψ g = ψ (g + 1)) :
    act q ((List.finRange m).flatMap code) *ᵥ ψ 0 = ψ m := by
  induction m generalizing ψ with
  | zero => simp [codeOp]
  | succ m ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, act_append]
    exact (congrArg _ (h 0)).trans (ih (fun g => ψ (g + 1)) fun g => h g.succ)

theorem act_single (g : ℕ) {wires : List ℕ} (w : Fin (numberedGate g).arity ↪ Fin q)
    (h : wires = List.ofFn fun j => (w j).val) :
    act q [(g, wires)] = onWires w (numberedGate g).matrix := by
  rw [act, codeOp_singleton, h, gateAt_ofFn]

/-- NOT, CNOT, Toffoli and Hadamard gates are undone by running them backwards. -/
theorem act_reverse {code : QuantumCode} (real : ∀ c ∈ code, c.1 ≤ 3) (ψ : Ket (Fin q → Bool)) :
    act q code.reverse *ᵥ act q code *ᵥ ψ = ψ := by
  induction code generalizing ψ with
  | nil => simp [codeOp]
  | cons c code ih =>
    obtain ⟨g, wires⟩ := c
    have mem : numberedGate g ∈ toffoliHadamard := by
      have : g ≤ 3 := real _ List.mem_cons_self
      interval_cases g <;> simp [numberedGate, toffoliHadamard]
    have square : (numberedGate g).matrix * (numberedGate g).matrix = 1 := by
      obtain ⟨unitary, self⟩ := selfInverse_of_mem_toffoliHadamard mem
      exact (congrArg (· * _) self.symm).trans unitary
    rw [List.reverse_cons, act_append, ← List.singleton_append (l := code), act_append,
      ih fun c h => real c (List.mem_cons_of_mem _ h)]
    simp only [codeOp, Matrix.one_mul, gateAt]
    split_ifs
    · rw [mulVec_mulVec, ← onWires_mul, square, onWires_one, one_mulVec]
    · simp

/-! ## Single gates -/

theorem act_not (z : ℕ → F2) (ht : t < q) : act q [(0, [t])] *ᵥ basis q z = basis q (z + Pi.single t 1) := by
  rw [(act_single 0 (wires := [t]) (wire₁ ⟨t, ht⟩) rfl).trans (onWires_not _), basis_add_single z ⟨t, ht⟩, basis,
    basisMap_mulVec_ket]
  exact congrArg (fun b => ket (update _ _ b)) ((by decide : ∀ c : F2, (!decide (c = 1)) = decide (c + 1 = 1)) (z t))

/-- Adds `c` times the product of the bits `a` and `b` to the bit `t`. -/
def addProduct (c : F2) (a b t : ℕ) : QuantumCode :=
  if c = 1 then if a = b then [(1, [a, t])] else [(2, [a, b, t])] else []

theorem addProduct_real (c : F2) (a b t : ℕ) : ∀ g ∈ addProduct c a b t, g.1 ≤ 3 := by
  unfold addProduct
  split_ifs <;> simp

theorem act_addProduct (c : F2) {a b : ℕ} (ha : a < q ∧ a ≠ t) (hb : b < q ∧ b ≠ t) (ht : t < q) (z : ℕ → F2) :
    act q (addProduct c a b t) *ᵥ basis q z = basis q (z + Pi.single t (c * (z a * z b))) := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · simp [addProduct, codeOp]
  rw [addProduct, ite_eq_left rfl, basis_add_single z ⟨t, ht⟩, basis, one_mul]
  split_ifs with same
  · subst same
    rw [(act_single 1 (wires := [a, t]) (wire₂ ⟨a, ha.1⟩ ⟨t, ht⟩ (by simp [ha.2])) rfl).trans (onWires_cnot _),
      basisMap_mulVec_ket]
    exact congrArg (fun b => ket (update _ _ b))
      ((by decide : ∀ c a : F2, xor (decide (c = 1)) (decide (a = 1)) = decide (c + a * a = 1)) (z t) (z a))
  · rw [(act_single 2 (wires := [a, b, t])
      (wire₃ ⟨a, ha.1⟩ ⟨b, hb.1⟩ ⟨t, ht⟩ (by simp [same]) (by simp [ha.2]) (by simp [hb.2]))
      rfl).trans (onWires_toffoli _), basisMap_mulVec_ket]
    exact congrArg (fun b => ket (update _ _ b))
      ((by decide : ∀ c a b : F2, xor (decide (c = 1)) (decide (a = 1) && decide (b = 1)) = decide (c + a * b = 1))
        (z t) (z a) (z b))

theorem act_phase (z : ℕ → F2) (ht : t < q) :
    act q [(6, [t])] *ᵥ basis q z = (if z t = 1 then Complex.I else 1) • basis q z := by
  have quarter : Complex.exp ((((2 : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I) = Complex.I :=
    (congrArg _ (by push_cast; ring)).trans Complex.exp_pi_div_two_mul_I
  have : act q [(6, [t])] = onWires (wire₁ ⟨t, ht⟩) (QGate.phase (((2 : ℕ) : ℝ) * Real.pi / 4)).matrix :=
    act_single 6 (wire₁ ⟨t, ht⟩) rfl
  rw [this, QGate.phase_matrix, quarter, onWires_diagonal, diagonal_mulVec_basis]
  by_cases one : z t = 1 <;> simp [one]

/-- Multiplies by `i` if the bit `t` is `b`. -/
def phaseAt (t : ℕ) (b : F2) : QuantumCode := if b = 1 then [(6, [t])] else [(0, [t])] ++ [(6, [t])] ++ [(0, [t])]

theorem act_phaseAt (z : ℕ → F2) (ht : t < q) (b : F2) :
    act q (phaseAt t b) *ᵥ basis q z = (if z t = b then Complex.I else 1) • basis q z := by
  rcases F2.eq_zero_or_one b with rfl | rfl
  · rw [phaseAt, ite_eq_right (by decide), act_append, act_append, act_not _ ht, act_phase _ ht, mulVec_smul, act_not _ ht,
      add_assoc, ← Pi.single_add, CharTwo.add_self_eq_zero (1 : F2), Pi.single_zero, add_zero]
    simp
  · exact act_phase z ht

end LossyFunctions.OneShot
