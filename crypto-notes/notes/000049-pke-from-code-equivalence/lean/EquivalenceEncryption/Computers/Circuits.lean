import Shared.Quantum.Circuits.GateSets
import Shared.Quantum.Circuits.Uniform

/-! # Quantum circuits that a machine can write down

The library's quantum programs number their qubits. For building one circuit from others it is easier to give the qubits names
from any finite type, so we do that, and translate at the two ends. -/

noncomputable section
namespace EquivalenceEncryption.Circuits
open Matrix Function Complexity Shared.Quantum

/-! ## The standard gates -/

theorem eighthTurn_pow_eight : eighthTurn ^ 8 = 1 := by
  rw [pow_mul eighthTurn 4 2, eighthTurn_pow_four, neg_one_sq]

/-- A standard gate is undone by seven more copies of itself. -/
theorem standardGate_pow_eight {g : QGate} (h : g ∈ standardGates) : g.matrix ^ 8 = 1 := by
  rcases h with h | ⟨k, rfl⟩
  · obtain ⟨unitary, hermitian⟩ := selfInverse_of_mem_toffoliHadamard h
    have square : g.matrix * g.matrix = 1 := by simpa only [hermitian] using unitary.conjTranspose_mul
    rw [pow_mul g.matrix 2 4, sq, square, one_pow]
  · have turns (θ : (Fin 1 → Bool) → ℕ) : eighthTurns θ ^ 8 = 1 := by
      rw [eighthTurns, diagonal_pow, ← diagonal_one]
      exact congrArg diagonal (funext fun z => by rw [Pi.pow_apply, pow_right_comm, eighthTurn_pow_eight, one_pow])
    exact (congrArg (· ^ 8) (QGate.phase_matrix_eq_eighthTurns k)).trans (turns _)

/-! ## Circuits on named qubits -/

/-- The number of a standard gate, and the qubits on which it acts. The last of these is its target. -/
abbrev Gate (ι : Type) : Type := ℕ × List ι

section Named
variable {ι κ : Type} {k : ℕ} {l : List ι}

/-- The gate has the right number of qubits, and they are distinct. -/
def Proper (g : Gate ι) : Prop := g.2.length = (if g.1 < 3 then g.1 + 1 else 1) ∧ g.2.Nodup

theorem proper_iff : Proper (k, l) ↔ ∃ w : Fin (numberedGate k).arity ↪ ι, l = List.ofFn w := by
  have arity : (if k < 3 then k + 1 else 1) = (numberedGate k).arity := by
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | k + 4 => exact ite_eq_right (by omega)
  simp only [Proper, arity]
  generalize (numberedGate k).arity = r
  constructor
  · rintro ⟨rfl, distinct⟩
    exact ⟨⟨l.get, List.nodup_iff_injective_get.1 distinct⟩, (List.ofFn_get l).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨List.length_ofFn, List.nodup_ofFn.2 w.injective⟩

/-- The same circuit on other qubits. -/
def relabel (w : ι → κ) (c : List (Gate ι)) : List (Gate κ) := c.map fun g => (g.1, g.2.map w)

variable [Fintype ι] [Fintype κ]

open Classical in
/-- The operator of a gate. As in the library, an improper gate does nothing. -/
def gateOp (g : Gate ι) : Op (ι → Bool) :=
  if h : Proper (g.1, g.2) then onWires (proper_iff.1 h).choose (numberedGate g.1).matrix else 1

theorem gateOp_of_not_proper {g : Gate ι} (h : ¬Proper g) : gateOp g = 1 := dite_eq_right h

theorem gateOp_nil (k : ℕ) : gateOp (k, ([] : List ι)) = 1 :=
  gateOp_of_not_proper fun h => by have length := h.1; split_ifs at length <;> cases length

theorem gateOp_ofFn (k : ℕ) (w : Fin (numberedGate k).arity ↪ ι) :
    gateOp (k, List.ofFn w) = onWires w (numberedGate k).matrix := by
  have h : Proper (k, List.ofFn w) := proper_iff.2 ⟨w, rfl⟩
  have same : (proper_iff.1 h).choose = w := DFunLike.coe_injective (List.ofFn_injective (proper_iff.1 h).choose_spec.symm)
  exact (dite_eq_left h).trans (congrArg (onWires · _) same)

theorem gateOp_map (w : ι ↪ κ) (k : ℕ) (l : List ι) : gateOp (k, l.map w) = onWires w (gateOp (k, l)) := by
  by_cases h : Proper (k, l)
  · obtain ⟨u, rfl⟩ := proper_iff.1 h
    rw [gateOp_ofFn, onWires_onWires, ← gateOp_ofFn, List.map_ofFn]
    rfl
  · rw [gateOp_of_not_proper h, onWires_one]
    exact gateOp_of_not_proper fun h' => h ⟨by simpa using h'.1, h'.2.of_map _⟩

variable [DecidableEq ι] [DecidableEq κ]

theorem isUnitary_gateOp (g : Gate ι) : IsUnitary (gateOp g) := by
  unfold gateOp
  split_ifs
  exacts [IsIsometry.onWires (invertibleGates_standardGates.unitary _ (numberedGate_mem _)) _, isUnitary_one]

theorem gateOp_pow_eight (g : Gate ι) : gateOp g ^ 8 = 1 := by
  unfold gateOp
  split_ifs
  · rw [← onWires_pow, standardGate_pow_eight (numberedGate_mem _), onWires_one]
  · exact one_pow 8

/-- A circuit is written like a product of matrices, so its last gate acts first. -/
def circuitOp (c : List (Gate ι)) : Op (ι → Bool) := (c.map gateOp).prod

@[simp] theorem circuitOp_nil : circuitOp ([] : List (Gate ι)) = 1 := rfl

@[simp] theorem circuitOp_cons (g : Gate ι) (c : List (Gate ι)) : circuitOp (g :: c) = gateOp g * circuitOp c := List.prod_cons

@[simp] theorem circuitOp_append (c d : List (Gate ι)) : circuitOp (c ++ d) = circuitOp c * circuitOp d := by
  simp only [circuitOp, List.map_append, List.prod_append]

theorem circuitOp_flatMap {β : Type} (l : List β) (c : β → List (Gate ι)) :
    circuitOp (l.flatMap c) = (l.map fun b => circuitOp (c b)).prod := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem circuitOp_relabel (w : ι ↪ κ) (c : List (Gate ι)) : circuitOp (relabel w c) = onWires w (circuitOp c) := by
  induction c with
  | nil => exact (onWires_one w).symm
  | cons g c ih => rw [circuitOp_cons, onWires_mul, ← ih, ← gateOp_map w g.1 g.2]; exact circuitOp_cons ..

theorem isUnitary_circuitOp : ∀ c : List (Gate ι), IsUnitary (circuitOp c)
  | [] => isUnitary_one
  | g :: c => circuitOp_cons g c ▸ IsIsometry.mul (isUnitary_gateOp g) (isUnitary_circuitOp c)

theorem circuitOp_backwards (c : List (Gate ι)) : circuitOp (c.reverse.flatMap (List.replicate 7)) * circuitOp c = 1 := by
  induction c with
  | nil => exact Matrix.one_mul 1
  | cons g c ih =>
    have undo : circuitOp (List.replicate 7 g) * gateOp g = 1 := by
      rw [circuitOp, List.map_replicate, List.prod_replicate, ← pow_succ, gateOp_pow_eight]
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, circuitOp_append, circuitOp_cons, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (gateOp g), undo, Matrix.one_mul, ih]

end Named

/-! ## Numbered qubits -/

section Numbered
variable {n : ℕ}

theorem codeOp_eq_prod {N : Type} (gate : N → QGate) (code : List (N × List ℕ)) :
    codeOp gate n code = (code.reverse.map fun g => gateAt n (gate g.1) g.2).prod := by
  induction code with
  | nil => rfl
  | cons g code ih => simp [codeOp, ih]

theorem gateAt_map_val (k : ℕ) (l : List (Fin n)) : gateAt n (numberedGate k) (l.map Fin.val) = gateOp (k, l) := by
  have same (w : Fin (numberedGate k).arity ↪ Fin n) : (l.map Fin.val = List.ofFn fun i => (w i).val) ↔ l = List.ofFn w := by
    rw [← (List.map_injective_iff.2 Fin.val_injective).eq_iff (a := l), List.map_ofFn]
    rfl
  unfold gateAt
  split_ifs with h
  · rw [← gateOp_ofFn, ← (same _).1 h.choose_spec]
  · exact (gateOp_of_not_proper fun proper => h ((proper_iff.1 proper).imp fun w => (same w).2)).symm

/-- Reads numbers as qubits. If one is out of range then no qubit is returned, which makes the gate improper. -/
def readQubits (n : ℕ) (l : List ℕ) : List (Fin n) :=
  if ∀ i ∈ l, i < n then l.filterMap fun i => if h : i < n then some ⟨i, h⟩ else none else []

theorem gateOp_readQubits (k : ℕ) (l : List ℕ) : gateOp (k, readQubits n l) = gateAt n (numberedGate k) l := by
  unfold readQubits
  split_ifs with h
  · obtain ⟨l, rfl⟩ : ∃ l' : List (Fin n), l'.map Fin.val = l := ⟨l.pmap Fin.mk h, by simp [List.map_pmap]⟩
    simp [gateAt_map_val, List.filterMap_map, comp_def]
  · rw [gateOp_nil, gateAt, dite_eq_right]
    rintro ⟨w, rfl⟩
    simp at h

end Numbered

/-! ## Families of circuits -/

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {ι κ β : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
  [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]

/-- From the data `e a`, a machine writes a circuit for the operator `U a` in polynomial time. -/
def Buildable (e : α → Tree) (U : ∀ a, Op (ι a → Bool)) : Prop :=
  ∃ c : ∀ a, List (Gate (ι a)), PTime e c ∧ ∀ a, circuitOp (c a) = U a

namespace Buildable
variable {U V : ∀ a, Op (ι a → Bool)}

theorem of_circuit {c : ∀ a, List (Gate (ι a))} (h : PTime e c) : Buildable e fun a => circuitOp (c a) := ⟨c, h, fun _ => rfl⟩

theorem congr (h : Buildable e U) (eq : ∀ a, V a = U a) : Buildable e V := (funext eq : V = U) ▸ h

theorem pull (h : Buildable e U) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Buildable e' fun a => U (φ a) :=
  let ⟨_, hc, eq⟩ := h
  ⟨_, hc.pull φ hφ, fun a => eq (φ a)⟩

theorem isUnitary (h : Buildable e U) (a : α) : IsUnitary (U a) :=
  let ⟨_, _, eq⟩ := h
  eq a ▸ isUnitary_circuitOp _

protected theorem mul (hU : Buildable e U) (hV : Buildable e V) : Buildable e fun a => U a * V a := by
  obtain ⟨c, hc, ec⟩ := hU
  obtain ⟨d, hd, ed⟩ := hV
  exact ⟨_, hc.append hd, fun a => by rw [circuitOp_append, ec, ed]⟩

protected theorem prod {l : ∀ a, List (β a)} {U : ∀ a, β a → Op (ι a → Bool)} (hl : PTime e l)
    (h : Buildable (ext e β) fun x => U x.1 x.2) : Buildable e fun a => ((l a).map (U a)).prod := by
  obtain ⟨c, hc, eq⟩ := h
  exact ⟨_, PTime.flatMap (f := fun a b => c ⟨a, b⟩) hl hc, fun a => by simp only [circuitOp_flatMap, eq]⟩

protected theorem onWires (h : Buildable e U) (w : ∀ a, ι a ↪ κ a) (hw : PTime (ext e ι) fun x => w x.1 x.2) :
    Buildable e fun a => onWires (w a) (U a) := by
  obtain ⟨c, hc, eq⟩ := h
  have fast (f : ∀ a, ι a → κ a) (hf : PTime (ext e ι) fun x => f x.1 x.2) : PTime e fun a => relabel (f a) (c a) := by polytime
  exact ⟨_, fast (fun a => w a) hw, fun a => by rw [circuitOp_relabel, eq]⟩

theorem exists_inverse (h : Buildable e U) : ∃ V : ∀ a, Op (ι a → Bool), Buildable e V ∧ ∀ a, V a * U a = 1 := by
  obtain ⟨c, hc, eq⟩ := h
  exact ⟨_, of_circuit (c := fun a => (c a).reverse.flatMap fun g => List.replicate 7 g) (by polytime),
    fun a => eq a ▸ circuitOp_backwards (c a)⟩

variable {n : α → ℕ}

/-- The library's circuits on numbered qubits are buildable. -/
theorem of_code {code : α → List (Gate ℕ)} (hn : PTime e n) (h : PTime e code) :
    Buildable e fun a => codeOp numberedGate (n a) (code a) :=
  ⟨fun a => (code a).reverse.map fun g => (g.1, readQubits (n a) g.2), by polytime,
    fun a => by simp only [circuitOp, codeOp_eq_prod, List.map_map, comp_def, gateOp_readQubits]⟩

/-- And conversely. -/
theorem exists_code {U : ∀ a, Op (Fin (n a) → Bool)} (h : Buildable e U) :
    ∃ code : α → List (Gate ℕ), PTime e code ∧ ∀ a, codeOp numberedGate (n a) (code a) = U a := by
  obtain ⟨c, hc, eq⟩ := h
  refine ⟨fun a => (relabel (fun i => i.val) (c a)).reverse, by polytime, fun a => ?_⟩
  simp only [← eq, circuitOp, codeOp_eq_prod, List.reverse_reverse, relabel, List.map_map, comp_def, gateAt_map_val]

end Buildable

/-- A number that is computed from `a` and from some short data has a bound that is computed from `a` alone. -/
theorem exists_common_bound {r : (Σ a, β a) → ℕ} (hr : PTime (ext e β) r) (short : Bounded e β) :
    ∃ N : α → ℕ, PTime e N ∧ ∀ x, r x ≤ N x.1 := by
  obtain ⟨b, hb, le⟩ := hr.pbound.exists_forall_le short
  obtain ⟨N, hN, le'⟩ := hb.exists_ptime
  exact ⟨N, hN, fun x => (le x).trans (le' _)⟩

end EquivalenceEncryption.Circuits
