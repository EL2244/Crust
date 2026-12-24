import QuantumIdealCipher.Gates.Codes
import QuantumIdealCipher.Background.Forms

/-! # Classical reversible gates

A NOT, CNOT or Toffoli gate adds to one bit the constant 1 or a product of two other bits. We run such gates on an
infinite row of bits, where no bounds on indices are needed, and show that the quantum circuit does the same to basis
states (`Code.matrix_ofFlips`). -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
variable {N : ℕ} {O : QGate}

/-! ## Rows of bits -/

/-- The first `N` of an infinite row of bits. -/
def qubits (N : ℕ) (z : ℕ → F2) : Fin N → Bool := fun i => z i = 1

/-- A string as an infinite row of bits. -/
def bitRow (l : List Bool) (i : ℕ) : F2 := if l.getD i false = true then 1 else 0

theorem decide_bitRow (l : List Bool) (i : ℕ) : decide (bitRow l i = 1) = l.getD i false := by
  rw [bitRow]
  cases l.getD i false <;> rfl

theorem qubits_bitRow (l : List Bool) : qubits N (bitRow l) = pad N l := funext fun _ => decide_bitRow ..

theorem bitRow_eq_zero {l : List Bool} {i : ℕ} (h : l.length ≤ i) : bitRow l i = 0 := by simp [bitRow, h]

theorem ofFn_bitRow {l : List Bool} (h : l.length ≤ N) :
    (List.ofFn fun i : Fin N => decide (bitRow l i = 1)) = l ++ List.replicate (N - l.length) false :=
  (congrArg List.ofFn (qubits_bitRow l)).trans (ofFn_pad h)

theorem exists_qubits (x : Fin N → Bool) : ∃ z, qubits N z = x :=
  ⟨bitRow (List.ofFn x), (qubits_bitRow _).trans (funext fun i => by simp [pad])⟩

/-! ## One gate -/

/-- The target, and the two controls if there are any. For a CNOT gate the two controls are equal. -/
abbrev Flip : Type := ℕ × Option (ℕ × ℕ)

namespace Flip

/-- What the gate adds to its target. -/
def value (g : Flip) (z : ℕ → F2) : F2 := g.2.elim 1 fun p => z p.1 * z p.2

/-- The effect of the gate. -/
def run (g : Flip) (z : ℕ → F2) : ℕ → F2 := fun i => z i + if g.1 = i then g.value z else 0

/-- The controls are at positions in `P`. -/
def Reads (g : Flip) (P : ℕ → Prop) : Prop := g.2.elim True fun p => P p.1 ∧ P p.2

/-- The gate acts on the first `N` bits, and its target is not one of its controls. -/
def Valid (N : ℕ) (g : Flip) : Prop := g.1 < N ∧ g.Reads fun i => i < N ∧ g.1 ≠ i

/-- The gate as an entry of a circuit. -/
def gate (g : Flip) : Option (Fin 12) × List ℕ :=
  g.2.elim (some 0, [g.1]) fun p => if p.1 = p.2 then (some 1, [p.1, g.1]) else (some 2, [p.1, p.2, g.1])

variable {g : Flip} {P Q : ℕ → Prop} {z z' : ℕ → F2}

theorem Reads.mono (h : g.Reads P) (le : ∀ i, P i → Q i) : g.Reads Q := by
  obtain ⟨t, _ | p⟩ := g
  exacts [trivial, ⟨le _ h.1, le _ h.2⟩]

theorem Valid.mono {N' : ℕ} (h : g.Valid N) (le : N ≤ N') : g.Valid N' :=
  ⟨h.1.trans_le le, h.2.mono fun _ h => ⟨h.1.trans_le le, h.2⟩⟩

theorem Reads.value_eq (h : g.Reads P) (same : ∀ i, P i → z i = z' i) : g.value z = g.value z' := by
  obtain ⟨t, _ | p⟩ := g
  exacts [rfl, congrArg₂ (· * ·) (same _ h.1) (same _ h.2)]

theorem Valid.run_run (h : g.Valid N) : g.run (g.run z) = z := by
  have same : g.value (g.run z) = g.value z := h.2.value_eq fun i hi => by simp [run, hi.2]
  funext i
  rw [run, same]
  exact add_add_cancel_right _ _

/-- A permutation `f` of the bits at the positions `w`, among them the target, is `g` if it agrees with `g` there. -/
theorem gateAt_eq_run {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool) (w : Fin k → ℕ) (target : ∃ i, w i = g.1)
    (lt : ∀ i, w i < N) (injective : w.Injective)
    (effect : ∀ i, f (fun j => z (w j) = 1) i = decide (g.run z (w i) = 1)) :
    gateAt N ⟨k, basisMap f⟩ (List.ofFn w) *ᵥ ket (qubits N z) = ket (qubits N (g.run z)) := by
  let w' : Fin k ↪ Fin N := ⟨fun i => ⟨w i, lt i⟩, fun i j e => injective (Fin.mk.inj e)⟩
  have placed : gateAt N ⟨k, basisMap f⟩ (List.ofFn w) = onWires w' (basisMap f) := gateAt_ofFn ⟨k, basisMap f⟩ w'
  rw [placed, onWires_basisMap, basisMap_mulVec_ket]
  refine congrArg ket (Eq.symm ((eq_overwrite_iff ..).2 ⟨fun i outside => ?_, funext fun i => (effect i).symm⟩))
  have other : g.1 ≠ i := fun e => outside (target.imp fun j hj => Fin.ext (hj.trans e))
  simp [qubits, run, other]

/-- The quantum gate does to a basis state what the classical gate does. We compare the three truth tables. -/
theorem gateAt_gate (h : g.Valid N) (z : ℕ → F2) :
    gateAt N (g.gate.1.elim O (numberedGate ·)) g.gate.2 *ᵥ ket (qubits N z) = ket (qubits N (g.run z)) := by
  have bit (i) := F2.eq_zero_or_one (z i)
  obtain ⟨t, _ | ⟨a, b⟩⟩ := g
  · refine gateAt_eq_run (fun x => ![!x 0]) ![t] ⟨0, rfl⟩ (by simpa using h.1) (fun _ _ _ => Subsingleton.elim _ _) ?_
    rcases bit t with zt | zt <;> simp +decide [run, value, zt]
  obtain ⟨ht, ⟨ha, ta⟩, hb, tb⟩ : t < N ∧ (a < N ∧ t ≠ a) ∧ b < N ∧ t ≠ b := h
  obtain rfl | ab := eq_or_ne a b
  · rw [show gate (t, some (a, a)) = (some 1, [a, t]) from ite_eq_left rfl]
    refine gateAt_eq_run (fun x => ![x 0, xor (x 1) (x 0)]) ![a, t] ⟨1, rfl⟩ ?_ ?_ ?_
    · simp [Fin.forall_fin_succ, ha, ht]
    · simp [Function.Injective, Fin.forall_fin_succ, ta, ta.symm]
    · rcases bit t with zt | zt <;> rcases bit a with za | za <;>
        simp +decide [Fin.forall_fin_succ, run, value, ta, zt, za]
  · rw [show gate (t, some (a, b)) = (some 2, [a, b, t]) from ite_eq_right ab]
    refine gateAt_eq_run (fun x => ![x 0, x 1, xor (x 2) (x 0 && x 1)]) ![a, b, t] ⟨2, rfl⟩ ?_ ?_ ?_
    · simp [Fin.forall_fin_succ, ha, hb, ht]
    · simp [Function.Injective, Fin.forall_fin_succ, ta, ta.symm, tb, tb.symm, ab, ab.symm]
    · rcases bit t with zt | zt <;> rcases bit a with za | za <;> rcases bit b with zb | zb <;>
        simp +decide [Fin.forall_fin_succ, run, value, ta, tb, zt, za, zb]

end Flip

/-! ## Lists of gates -/

/-- The effect of a list of gates. -/
def flips (l : List Flip) (z : ℕ → F2) : ℕ → F2 := l.foldl (fun z g => g.run z) z

/-- The gates as a quantum circuit. -/
def Code.ofFlips (l : List Flip) : Code := l.map Flip.gate

variable {l l' : List Flip} {z y : ℕ → F2}

theorem flips_cons (g : Flip) : flips (g :: l) z = flips l (g.run z) := rfl

theorem flips_append : flips (l ++ l') z = flips l' (flips l z) := List.foldl_append

/-- The quantum circuit does to basis states what the gates do to bits. -/
theorem Code.matrix_ofFlips {Z : Type} (valid : ∀ g ∈ l, g.Valid N) (z : Z → ℕ → F2) :
    (ofFlips l).matrix O N * basisMap (fun x => qubits N (z x)) = basisMap fun x => qubits N (flips l (z x)) := by
  induction l generalizing z with
  | nil => exact Matrix.one_mul _
  | cons g l ih =>
    obtain ⟨first, later⟩ := List.forall_mem_cons.1 valid
    rw [ofFlips, List.map_cons, matrix_cons, Matrix.mul_assoc]
    refine Eq.trans (congrArg (_ * ·) (Matrix.ext fun y x => ?_)) (ih later fun x => g.run (z x))
    have effect := Flip.gateAt_gate (O := O) first (z x)
    rw [mulVec_ket] at effect
    rw [mul_basisMap]
    exact (congrFun effect y).trans (ket_apply ..)

/-- There are no queries, and only classical gates. -/
theorem Code.name_ofFlips {g} (h : g ∈ ofFlips l) : g.1 ≠ none ∧ ∀ i, g.1 = some i → i.val < 3 := by
  obtain ⟨⟨t, _ | p⟩, -, rfl⟩ := List.mem_map.1 h
  · simp [Flip.gate]
  · by_cases e : p.1 = p.2 <;> simp [Flip.gate, e]

theorem Code.uses_ofFlips : (ofFlips l).Uses 3 := fun _ h => (name_ofFlips h).2

@[simp] theorem Code.queries_ofFlips : (ofFlips l).queries = 0 :=
  List.countP_eq_zero.2 fun _ h => by simpa using (name_ofFlips h).1

/-- The gates are undone by reading them backwards. -/
theorem flips_reverse (valid : ∀ g ∈ l, g.Valid N) : flips l.reverse (flips l z) = z := by
  induction l generalizing z with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨first, later⟩ := List.forall_mem_cons.1 valid
    rw [List.reverse_cons, flips_append, flips_cons (l := l), ih later]
    exact first.run_run

/-- Only the targets change. -/
theorem flips_of_ne {i : ℕ} (h : ∀ g ∈ l, g.1 ≠ i) : flips l z i = z i :=
  List.foldlRecOn (motive := fun y : ℕ → F2 => y i = z i) l _ rfl fun y same g hg => by
    rw [Flip.run, ite_eq_right (h g hg), add_zero, same]

/-- Gates that do not read one another's targets act independently. -/
theorem flips_parallel (P : ℕ → Prop) (h : ∀ g ∈ l, ¬ P g.1 ∧ g.Reads P) (i : ℕ) :
    flips l z i = z i + (l.map fun g => if g.1 = i then g.value z else 0).sum := by
  induction l generalizing z with
  | nil => exact (add_zero _).symm
  | cons g l ih =>
    obtain ⟨⟨target, -⟩, later⟩ := List.forall_mem_cons.1 h
    have unchanged (j) (hj : P j) : g.run z j = z j := by simp [Flip.run, show g.1 ≠ j from fun e => target (e ▸ hj)]
    rw [flips_cons, ih later, List.map_cons, List.sum_cons, ← add_assoc]
    refine congrArg (_ + List.sum ·) (List.map_congr_left fun g' hg' => ?_)
    rw [(later g' hg').2.value_eq unchanged]

/-- A change in bits that are never read passes through. -/
theorem flips_add (h : ∀ g ∈ l, g.Reads fun i => y i = 0) : flips l (z + y) = flips l z + y := by
  induction l generalizing z with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨first, later⟩ := List.forall_mem_cons.1 h
    rw [flips_cons, flips_cons, ← ih later]
    refine congrArg _ (funext fun i => ?_)
    rw [Flip.run, first.value_eq (z' := z) fun j hj => by simp [hj]]
    exact add_right_comm ..

/-! ## Copying -/

/-- Adds the bits `source k` to the `w` bits from `dst` on. -/
def copyBits {w : ℕ} (source : Fin w → ℕ) (dst : ℕ) : List Flip :=
  (List.finRange w).map fun k => (dst + k.val, some (source k, source k))

variable {w dst : ℕ} {source : Fin w → ℕ} (apart : ∀ k, source k < dst ∨ dst + w ≤ source k)
include apart

theorem valid_copyBits (lt : ∀ k, source k < N) (room : dst + w ≤ N) : ∀ g ∈ copyBits source dst, g.Valid N := by
  simp only [copyBits, List.forall_mem_map, Flip.Valid, Flip.Reads, Option.elim_some]
  intro k _
  specialize apart k
  specialize lt k
  omega

/-- Copying adds the row `y` that has the copied bits at their destination and zeros elsewhere. -/
theorem flips_copyBits (inside : ∀ k, z (source k) = y (dst + k.val)) (outside : ∀ i, i < dst ∨ dst + w ≤ i → y i = 0) :
    flips (copyBits source dst) z = z + y := by
  funext i
  have parallel : ∀ g ∈ copyBits source dst, ¬(g.1 < dst ∨ dst + w ≤ g.1) ∧ g.Reads fun i => i < dst ∨ dst + w ≤ i :=
    List.forall_mem_map.2 fun k _ => ⟨by omega, apart k, apart k⟩
  rw [flips_parallel (fun i => i < dst ∨ dst + w ≤ i) parallel, copyBits, List.map_map, ← Fin.sum_univ_def]
  refine congrArg _ ?_
  by_cases h : i < dst ∨ dst + w ≤ i
  · exact (Finset.sum_eq_zero fun k _ => ite_eq_right (show dst + k.val ≠ i by omega)).trans (outside i h).symm
  obtain ⟨k, rfl⟩ : ∃ k : Fin w, dst + k.val = i := ⟨⟨i - dst, by omega⟩, Nat.add_sub_cancel' (by omega)⟩
  refine (Fintype.sum_eq_single k fun j hj => ?_).trans ?_
  · exact ite_eq_right fun e => hj (Fin.ext (Nat.add_left_cancel e))
  rw [← inside]
  rcases F2.eq_zero_or_one (z (source k)) with e | e <;> simp [Flip.value, e]

end QuantumIdealCipher
