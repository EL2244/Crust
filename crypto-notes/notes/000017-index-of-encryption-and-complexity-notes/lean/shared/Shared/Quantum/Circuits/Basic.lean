import Shared.Quantum.Circuits.Gates

/-! # Building circuits

Concatenation, renaming of the qubits and inversion, with their effect on the operator and on the depth. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function
variable {G G' : Set QGate} {ι κ : Type}

namespace PlacedGate

def relabel (w : ι ↪ κ) (g : PlacedGate G ι) : PlacedGate G κ := ⟨g.gate, g.mem, g.wires.trans w⟩

def ofSubset (h : G ⊆ G') (g : PlacedGate G ι) : PlacedGate G' ι := ⟨g.gate, h g.mem, g.wires⟩

def inv (h : InvertibleGates G) (g : PlacedGate G ι) : PlacedGate G ι := ⟨g.gate.inv, h.inv_mem _ g.mem, g.wires⟩

/-- The two gates share a qubit. -/
def Overlaps (g h : PlacedGate G ι) : Prop := ∃ a b, g.wires a = h.wires b

theorem op_relabel (w : ι ↪ κ) (g : PlacedGate G ι) : (g.relabel w).op = onWires w g.op := (onWires_onWires ..).symm

theorem op_inv (h : InvertibleGates G) (g : PlacedGate G ι) : (g.inv h).op = g.opᴴ := (conjTranspose_onWires ..).symm

end PlacedGate

namespace QCircuit

/-- The same circuit on the qubits `w`. -/
def relabel (C : QCircuit G ι) (w : ι ↪ κ) : QCircuit G κ := C.map (PlacedGate.relabel w)

/-- The same circuit over a larger set of gates. -/
def ofSubset (C : QCircuit G ι) (h : G ⊆ G') : QCircuit G' ι := C.map (PlacedGate.ofSubset h)

/-- The circuit run backwards. -/
def inv (C : QCircuit G ι) (h : InvertibleGates G) : QCircuit G ι := (C.map (PlacedGate.inv h)).reverse

@[simp] theorem length_relabel (C : QCircuit G ι) (w : ι ↪ κ) : (C.relabel w).length = C.length := List.length_map _

@[simp] theorem length_ofSubset (C : QCircuit G ι) (h : G ⊆ G') : (C.ofSubset h).length = C.length := List.length_map _

@[simp] theorem length_inv (C : QCircuit G ι) (h : InvertibleGates G) : (C.inv h).length = C.length := by simp [inv]

/-! ## The operator -/

section Operator
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

@[simp] theorem op_nil : op ([] : QCircuit G ι) = 1 := rfl

@[simp] theorem op_cons (g : PlacedGate G ι) (C : QCircuit G ι) : op (g :: C) = op C * g.op := rfl

@[simp] theorem op_append (C D : QCircuit G ι) : op (C ++ D) = op D * op C := by
  induction C with
  | nil => simp
  | cons g C ih => rw [List.cons_append, op_cons, op_cons, ih, Matrix.mul_assoc]

@[simp] theorem op_relabel (C : QCircuit G ι) (w : ι ↪ κ) : (C.relabel w).op = onWires w C.op := by
  induction C with
  | nil => exact (onWires_one w).symm
  | cons g C ih => rw [op_cons, onWires_mul, ← ih, ← g.op_relabel]; rfl

@[simp] theorem op_ofSubset (C : QCircuit G ι) (h : G ⊆ G') : (C.ofSubset h).op = C.op := by
  induction C with
  | nil => rfl
  | cons g C ih => rw [op_cons, ← ih]; rfl

@[simp] theorem op_inv (C : QCircuit G ι) (h : InvertibleGates G) : (C.inv h).op = C.opᴴ := by
  unfold inv
  induction C with
  | nil => simp
  | cons g C ih => simp [ih, PlacedGate.op_inv]

theorem isUnitary_op (hG : UnitaryGates G) : ∀ C : QCircuit G ι, IsUnitary C.op
  | [] => isUnitary_one
  | g :: C => IsIsometry.mul (isUnitary_op hG C) (IsIsometry.onWires (hG _ g.mem) g.wires)

end Operator

/-! ## Depth -/

variable {C D : QCircuit G ι} {d e : ℕ}

/-- Depth, in terms of the list of the gates with their layers. -/
theorem depthAtMost_iff : DepthAtMost C d ↔ ∃ L : List (PlacedGate G ι × ℕ),
    L.map Prod.fst = C ∧ (∀ p ∈ L, p.2 < d) ∧ L.Pairwise fun p q => p.1.Overlaps q.1 → p.2 < q.2 := by
  constructor
  · rintro ⟨layer, h⟩
    refine ⟨List.ofFn fun i => (C.get i, (layer i).val), List.ext_getElem (by simp) (by simp), fun p hp => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact (layer i).2
    · refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact h _ _ hij
  · rintro ⟨L, rfl, lt, h⟩
    have bound (i : Fin (L.map Prod.fst).length) : i.val < L.length := i.2.trans_eq (List.length_map _)
    have get (i : Fin (L.map Prod.fst).length) : (L.map Prod.fst).get i = (L[i.val]'(bound i)).1 := List.getElem_map ..
    refine ⟨fun i => ⟨(L[i.val]'(bound i)).2, lt _ (List.getElem_mem _)⟩, fun i j hij overlap => ?_⟩
    refine List.pairwise_iff_getElem.1 h i j (bound i) (bound j) hij ?_
    rw [← get, ← get]; exact overlap

theorem depthAtMost_length (C : QCircuit G ι) : DepthAtMost C C.length := ⟨id, fun _ _ h _ => h⟩

theorem DepthAtMost.mono (h : DepthAtMost C d) (le : d ≤ e) : DepthAtMost C e :=
  let ⟨layer, h⟩ := h
  ⟨fun i => (layer i).castLE le, h⟩

theorem DepthAtMost.map (h : DepthAtMost C d) {f : PlacedGate G ι → PlacedGate G' κ}
    (hf : ∀ g g', (f g).Overlaps (f g') → g.Overlaps g') : DepthAtMost (C.map f) d := by
  obtain ⟨L, rfl, lt, h⟩ := depthAtMost_iff.1 h
  exact depthAtMost_iff.2 ⟨L.map fun p => (f p.1, p.2), by simp, List.forall_mem_map.2 lt,
    List.pairwise_map.2 (h.imp fun hpq overlap => hpq (hf _ _ overlap))⟩

theorem DepthAtMost.relabel (h : DepthAtMost C d) (w : ι ↪ κ) : DepthAtMost (C.relabel w) d :=
  h.map fun _ _ ⟨a, b, e⟩ => ⟨a, b, w.injective e⟩

theorem DepthAtMost.ofSubset (h : DepthAtMost C d) (sub : G ⊆ G') : DepthAtMost (C.ofSubset sub) d :=
  h.map fun _ _ ⟨a, b, e⟩ => ⟨a, b, e⟩

theorem DepthAtMost.reverse (h : DepthAtMost C d) : DepthAtMost C.reverse d := by
  obtain ⟨L, rfl, lt, h⟩ := depthAtMost_iff.1 h
  refine depthAtMost_iff.2 ⟨L.reverse.map fun p => (p.1, d - 1 - p.2), by simp [comp_def],
    List.forall_mem_map.2 fun p hp => ?_, List.pairwise_map.2 (List.pairwise_reverse.2 (h.imp_of_mem ?_))⟩
  · have := lt p (List.mem_reverse.1 hp)
    dsimp only; omega
  · rintro p q _ hq hpq ⟨a, b, e⟩
    have := hpq ⟨b, a, e.symm⟩
    have := lt q hq
    dsimp only; omega

theorem DepthAtMost.inv (h : DepthAtMost C d) (hG : InvertibleGates G) : DepthAtMost (C.inv hG) d :=
  (h.map (f := PlacedGate.inv hG) fun _ _ ⟨a, b, e⟩ => ⟨a, b, e⟩).reverse

/-- Depths add up in sequence. -/
theorem DepthAtMost.append (hC : DepthAtMost C d) (hD : DepthAtMost D e) : DepthAtMost (C ++ D) (d + e) := by
  obtain ⟨L, rfl, ltL, hL⟩ := depthAtMost_iff.1 hC
  obtain ⟨M, rfl, ltM, hM⟩ := depthAtMost_iff.1 hD
  exact depthAtMost_iff.2 ⟨L ++ M.map fun p => (p.1, d + p.2), by simp [comp_def],
    List.forall_mem_append.2 ⟨fun p hp => Nat.lt_add_right e (ltL p hp),
      List.forall_mem_map.2 fun p hp => Nat.add_lt_add_left (ltM p hp) d⟩,
    List.pairwise_append.2 ⟨hL, List.pairwise_map.2 (hM.imp fun h overlap => Nat.add_lt_add_left (h overlap) d),
      fun p hp => List.forall_mem_map.2 fun q _ _ => Nat.lt_add_right _ (ltL p hp)⟩⟩

/-- Circuits that share no qubit run at the same time. -/
theorem DepthAtMost.append_of_disjoint (hC : DepthAtMost C d) (hD : DepthAtMost D d)
    (h : ∀ g ∈ C, ∀ g' ∈ D, ¬g.Overlaps g') : DepthAtMost (C ++ D) d := by
  obtain ⟨L, rfl, ltL, hL⟩ := depthAtMost_iff.1 hC
  obtain ⟨M, rfl, ltM, hM⟩ := depthAtMost_iff.1 hD
  exact depthAtMost_iff.2 ⟨L ++ M, List.map_append, List.forall_mem_append.2 ⟨ltL, ltM⟩, List.pairwise_append.2
    ⟨hL, hM, fun p hp q hq overlap => (h _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) overlap).elim⟩⟩

end QCircuit

end Shared.Quantum
