import QuantumIdealCipher.Definitions.Efficiency
import Shared.Quantum.Circuits.Uniform

/-! # The operator of a list of gates

Data are written as strings of bits on the first qubits, and all further qubits are clean ancillas. `Code.Carries` says
that a circuit applies a given operator to such data. It is preserved when circuits are run one after the other, and it
holds for a single gate on the first qubits. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {N : ℕ} {O : QGate} {Y Y' Z Z' Z'' R : Type}

/-! ## Maps between bases -/

theorem basisMap_beside [DecidableEq Z'] [DecidableEq R] (f : Z → Z') :
    basisMap f ⊗ₖ (1 : Op R) = basisMap fun p => (f p.1, p.2) := by
  ext p q
  simp [basisMap_apply, Matrix.one_apply, Prod.ext_iff, ← ite_and, and_comm]

theorem beside_basisMap [DecidableEq Z'] [DecidableEq R] (f : Z → Z') :
    (1 : Op R) ⊗ₖ basisMap f = basisMap fun p => (p.1, f p.2) := by
  ext p q
  simp [basisMap_apply, Matrix.one_apply, Prod.ext_iff, ← ite_and, and_comm]

/-- `V` restricts to `U`, if it maps the range of `i` into that of `j`. -/
theorem mul_basisMap_eq [Fintype Y'] [Fintype Z] [DecidableEq Z] [DecidableEq Z'] {V : Matrix Z' Z ℂ}
    {U : Matrix Y' Y ℂ} {i : Y → Z} {j : Y' → Z'} (injective : j.Injective)
    (entries : ∀ y' y, U y' y = V (j y') (i y)) (closed : ∀ z y, V z (i y) ≠ 0 → ∃ y', j y' = z) :
    V * basisMap i = basisMap j * U := by
  ext z y
  rw [mul_basisMap]
  by_cases inside : ∃ y', j y' = z
  · obtain ⟨y', rfl⟩ := inside
    exact ((basisMap_mulVec_image injective (U · y) y').trans (entries y' y)).symm
  · have left : V z (i y) = 0 := not_not.1 (mt (closed z y) inside)
    have right : (basisMap j * U) z y = 0 :=
      Finset.sum_eq_zero fun y' _ => mul_eq_zero_of_left (ite_eq_right fun e => inside ⟨y', e.symm⟩) _
    exact left.trans right.symm

/-! ## Single gates -/

theorem gateAt_shift (g : QGate) (l : List ℕ) (o : ℕ) :
    gateAt (o + N) g (l.map (o + ·)) = onWires (Fin.natAddEmb o) (gateAt N g l) := by
  by_cases wellFormed : ∃ w : Fin g.arity ↪ Fin N, l = List.ofFn fun i => (w i).val
  · obtain ⟨w, rfl⟩ := wellFormed
    rw [gateAt_ofFn, onWires_onWires, ← gateAt_ofFn, List.map_ofFn]
    rfl
  -- An ill-formed gate does nothing, and it stays ill-formed when it is shifted.
  rw [gateAt, gateAt, dite_eq_right wellFormed, onWires_one, dite_eq_right]
  rintro ⟨w, e⟩
  have above (i) : o ≤ w i := by
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (e ▸ List.mem_ofFn.2 ⟨i, rfl⟩ : (w i).val ∈ l.map (o + ·))
    omega
  let back (i) : Fin N := ⟨w i - o, Nat.sub_lt_left_of_lt_add (above i) (w i).2⟩
  have injective : back.Injective := fun i j same =>
    w.injective (Fin.ext ((Nat.sub_add_cancel (above i)).symm.trans (Fin.mk.inj same ▸ Nat.sub_add_cancel (above j))))
  refine wellFormed ⟨⟨back, injective⟩, ?_⟩
  change l = List.ofFn fun i => (w i).val - o
  simpa [Function.comp_def] using congrArg (List.map (· - o)) e

/-! ## Circuits -/

namespace Code

/-- The operator of a circuit on `N` qubits, if its queries are the gate `O`. -/
def matrix (code : Code) (O : QGate) (N : ℕ) : Op (Fin N → Bool) := codeOp (fun g => g.elim O (numberedGate ·)) N code

theorem matrix_nil : matrix [] O N = 1 := rfl

theorem matrix_cons (g : Option (Fin 12) × List ℕ) (code : Code) :
    matrix (g :: code) O N = code.matrix O N * gateAt N (g.1.elim O (numberedGate ·)) g.2 := rfl

theorem matrix_append (code code' : Code) : (code ++ code').matrix O N = code'.matrix O N * code.matrix O N :=
  codeOp_append ..

theorem isUnitary_matrix (h : IsUnitary O.matrix) (code : Code) : IsUnitary (code.matrix O N) :=
  isUnitary_codeOp (code := code) fun
    | none => h
    | some k => invertibleGates_standardGates.unitary _ (numberedGate_mem k)

@[simp] theorem queries_append (code code' : Code) : (code ++ code').queries = code.queries + code'.queries :=
  List.countP_append

/-- The same circuit on the qubits from number `o` on. -/
def shift (o : ℕ) (code : Code) : Code := code.map fun g => (g.1, g.2.map (o + ·))

@[simp] theorem queries_shift (o : ℕ) (code : Code) : (code.shift o).queries = code.queries := List.countP_map

theorem matrix_shift (o : ℕ) (code : Code) :
    (code.shift o).matrix O (o + N) = onWires (Fin.natAddEmb o) (code.matrix O N) := by
  induction code with
  | nil => exact (onWires_one _).symm
  | cons g code ih =>
    rw [shift, List.map_cons, matrix_cons, matrix_cons, onWires_mul, ← ih, gateAt_shift]
    rfl

theorem Uses.append {code code' : Code} {k : ℕ} (h : code.Uses k) (h' : code'.Uses k) : (code ++ code').Uses k :=
  List.forall_mem_append.2 ⟨h, h'⟩

theorem Uses.shift {code : Code} {k : ℕ} (h : code.Uses k) (o : ℕ) : (code.shift o).Uses k := List.forall_mem_map.2 h

theorem Uses.mono {code : Code} {k k' : ℕ} (h : code.Uses k) (le : k ≤ k') : code.Uses k' :=
  fun g hg i hi => (h g hg i hi).trans_le le

end Code

/-! ## Data on the first qubits -/

/-- A string of bits followed by zeros. -/
def pad (N : ℕ) (l : List Bool) : Fin N → Bool := fun i => l.getD i false

theorem pad_append (l l' : List Bool) (i : Fin N) :
    pad N (l ++ l') i = if i.val < l.length then l.getD i false else l'.getD (i - l.length) false := by
  grind [pad]

theorem pad_append_zeros (l : List Bool) (k : ℕ) : pad N (l ++ List.replicate k false) = pad N l := by
  funext i
  grind [pad]

theorem ofFn_pad {l : List Bool} (h : l.length ≤ N) :
    List.ofFn (pad N l) = l ++ List.replicate (N - l.length) false := by
  refine List.ext_getElem (by simp [h]) fun i _ _ => ?_
  by_cases hi : i < l.length <;> simp [pad, hi, List.getElem_append]

variable [Fintype Z] [Fintype Z'] [Fintype Z''] [Fintype R] [DecidableEq R]

/-- The circuit applies `U` to data that are written as `inp` says, and leaves the result written as `out` says. All
further qubits are clean before and after. -/
def Code.Carries (code : Code) (O : QGate) (N : ℕ) (inp : Z → List Bool) (out : Z' → List Bool)
    (U : Matrix Z' Z ℂ) : Prop :=
  code.matrix O N * basisMap (fun z => pad N (inp z)) = basisMap (fun z => pad N (out z)) * U

omit [Fintype Z] in
theorem Code.Carries.append {code code' : Code} {inp : Z → List Bool} {mid : Z' → List Bool} {out : Z'' → List Bool}
    {U U'} (h : code.Carries O N inp mid U) (h' : code'.Carries O N mid out U') :
    (code ++ code').Carries O N inp out (U' * U) := by
  rw [Carries, matrix_append, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc]

/-- The same circuit on a part of its domain. -/
theorem Code.Carries.restrict [Fintype Y'] [DecidableEq Z] [DecidableEq Z'] {code : Code} {inp : Z → List Bool}
    {out : Z' → List Bool} {U V} (h : code.Carries O N inp out U) {i : Y → Z} {j : Y' → Z'}
    (commutes : U * basisMap i = basisMap j * (V : Matrix Y' Y ℂ)) :
    code.Carries O N (fun y => inp (i y)) (fun y => out (j y)) V := by
  have restricted := congrArg (· * basisMap i) h
  simp only [Matrix.mul_assoc, commutes] at restricted
  rwa [← Matrix.mul_assoc (basisMap _), basisMap_mul_basisMap, basisMap_mul_basisMap] at restricted

/-- An operator on the first `k` qubits leaves alone what is written behind them. -/
theorem onWires_front {k : ℕ} (room : k ≤ N) (G : Op (Fin k → Bool)) (tail : R → List Bool) :
    let put (p : (Fin k → Bool) × R) := pad N (List.ofFn p.1 ++ tail p.2)
    onWires (Fin.castLEEmb room) G * basisMap put = basisMap put * G ⊗ₖ (1 : Op R) := by
  intro put
  set w := Fin.castLEEmb room
  have front (p) : put p ∘ w = p.1 := funext fun i => by simp [put, w, pad_append]
  have rest (v v' r) : put (v, r) = overwrite w v (put (v', r)) := by
    refine (eq_overwrite_iff ..).2 ⟨fun i hi => ?_, front _⟩
    have behind : ¬ i.val < k := fun h => hi ⟨⟨i, h⟩, rfl⟩
    simp [put, pad_append, behind]
  ext y ⟨v, r⟩
  rw [mul_basisMap, Matrix.mul_apply, Finset.sum_eq_single (y ∘ w, r)]
  · simp [basisMap_apply, onWires, rest (y ∘ w) v, eq_overwrite_iff, front]
  · rintro ⟨v', r'⟩ - ne
    by_cases e : y = put (v', r')
    · simp [show r' ≠ r from fun h => ne (by rw [e, front, h])]
    · simp [basisMap_apply, e]
  · simp

/-- One gate on the first qubits. -/
theorem Code.carries_front (name : Option (Fin 12)) (g : QGate) (hg : name.elim O (numberedGate ·) = g)
    (room : g.arity ≤ N) {bits : Z → Fin g.arity → Bool} {U : Op Z}
    (h : g.matrix * basisMap bits = basisMap bits * U) (tail : R → List Bool) :
    Carries [(name, List.range g.arity)] O N (fun p : Z × R => List.ofFn (bits p.1) ++ tail p.2)
      (fun p => List.ofFn (bits p.1) ++ tail p.2) (U ⊗ₖ 1) := by
  have wires : List.range g.arity = List.ofFn fun i => (Fin.castLEEmb room i).val :=
    List.ext_getElem (by simp) (by simp)
  have onStrings : Carries [(name, List.range g.arity)] O N (fun p : _ × R => List.ofFn p.1 ++ tail p.2)
      (fun p => List.ofFn p.1 ++ tail p.2) (g.matrix ⊗ₖ 1) := by
    rw [Carries, matrix_cons, matrix_nil, Matrix.one_mul]
    dsimp only
    rw [hg, wires, gateAt_ofFn]
    exact onWires_front room g.matrix tail
  refine onStrings.restrict (i := fun p : Z × R => (bits p.1, p.2)) (j := fun p : Z × R => (bits p.1, p.2)) ?_
  rw [← basisMap_beside, ← mul_kronecker_mul, ← mul_kronecker_mul, h]

end QuantumIdealCipher
