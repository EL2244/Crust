import TwoWeak.Uniform.Algorithms
import TwoWeak.Uniform.Sampling

/-!
# A uniform quantum algorithm may toss coins first

A reduction draws keys, and then runs a circuit that depends on them. But the machine of a uniform algorithm is deterministic,
and writes a single circuit. So that circuit has to hold the coins in superposition, and run whichever circuit they select.

This takes some care, because an oracle for a unitary cannot be controlled by a qubit. Instead we control where it is applied.
At each step the circuit applies a gate of every kind to a spare register. If the selected instruction is of that kind, its qubits
are swapped into the spare register before the gate, and back after it. The other gates just leave junk in the spare register.
-/

noncomputable section
namespace TwoWeak.Uniform
open Complexity Cryptography Function Matrix Programs Shared.Quantum

/-! ## The spare register -/

section Spare
variable {n : ℕ} {l : List (Fin n)}

/-- Exchanges the qubits `l` of the first register with the first qubits of the second. -/
def swapIn (l : List (Fin n)) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | .inl i => if h : i ∈ l ∧ l.idxOf i < n then .inr ⟨l.idxOf i, h.2⟩ else .inl i
  | .inr j => l[j.val]?.elim (.inr j) .inl

theorem involutive_swapIn (distinct : l.Nodup) : Involutive (swapIn l)
  | .inl i => by
    by_cases h : i ∈ l ∧ l.idxOf i < n
    · simp [swapIn, h]
    · simp only [swapIn, dite_eq_right h]
  | .inr j => by
    by_cases h : j.val < l.length
    · simp [swapIn, h, distinct.idxOf_getElem]
    · simp [swapIn, h]

theorem map_swapIn (distinct : l.Nodup) : (((List.finRange n).take l.length).map .inr).map (swapIn l) = l.map .inl :=
  List.ext_getElem (by simpa using distinct.length_le_card) fun j _ lt => by
    rw [List.length_map] at lt
    simp [swapIn, lt]

theorem swapIn_nil : swapIn ([] : List (Fin n)) = id := funext fun i => by cases i <;> simp [swapIn]

end Spare

variable {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
  {c n : α → ℕ}

/-- The coins may exchange pairs of qubits before and after a circuit. -/
theorem runs_rewired {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)] {U : ∀ a, Op (ι a → Bool)}
    (h : Runs e E U) (hc : PTime e c) (σ : ∀ a, Block (c a) → ι a → ι a) (pairs : ∀ a r, Involutive (σ a r))
    (hσ : PTime (ext (ext e fun a => Block (c a)) fun x => ι x.1) fun x => σ x.1.1 x.1.2 x.2) :
    Runs e E fun a => selectedBy fun r => onWires ((pairs a r).toPerm _).toEmbedding (U a) := by
  have hι := h.listed
  let move a (z : Fin (c a) ⊕ ι a → Bool) := Sum.elim (fun j => z (.inl j)) fun i => z (.inr (σ a (fun j => z (.inl j)) i))
  have back a : Involutive (move a) := fun z => funext (Sum.rec (fun _ => rfl) fun i => congrArg (z ∘ .inr) (pairs a _ i))
  have moves : Runs e E fun a => basisMap (move a) := .of_involutive (by dsimp only [move]; ptime) (by ptime) back
  refine ((moves.mul (h.onWires (fun _ => .inr) PTime.var.inr (by ptime))).mul moves).congr fun a => ?_
  have first (M : Op _) : basisMap (move a) * M = M.submatrix (move a) id :=
    Matrix.ext fun y x => congrFun (basisMap_mulVec_of_involutive (back a) (M · x)) y
  ext y x
  rw [mul_basisMap, first]
  simp only [selectedBy, of_apply, controlled_apply, onWires_equiv_apply, submatrix_apply, id]
  split_ifs with same
  · rw [onWires_of_agree Embedding.inr _ (y := move a y) (x := move a x)
      (Sum.rec (fun j _ => congrFun same j) fun i out => (out ⟨i, rfl⟩).elim)]
    exact congrArg (fun r => U a _ ((x ∘ .inr) ∘ σ a r)) same
  · exact (onWires_of_not_agree _ _ fun agree => same (funext fun j => agree (.inl j) (by simp))).symm

/-! ## Circuits that coins can select -/

/-- One circuit applies `U a r` when its first register holds the coins `r`, while it applies some junk to a spare register. -/
def Steers (e : α → Tree) (E : α → Env Name) (U : ∀ a, Block (c a) → Op (Block (n a))) : Prop :=
  ∃ junk : ∀ a, Block (c a) → Op (Block (n a)), (∀ a r, IsUnitary (junk a r)) ∧
    Runs e E fun a => selectedBy fun r => beside (U a r) (junk a r)

/-- The kind of an instruction is the name of its gate and the number of its qubits. -/
def kind {ι : Type} (i : (ℕ ⊕ Name) × List ι) : (ℕ ⊕ Name) × ℕ := (i.1, i.2.length)

namespace Steers
variable {U V : ∀ a, Block (c a) → Op (Block (n a))} {i : ∀ a, Block (c a) → (ℕ ⊕ Name) × List (Fin (n a))}

protected theorem congr (h : Steers e E U) (eq : ∀ a r, V a r = U a r) : Steers e E V := funext₂ eq ▸ h

variable (hc : PTime e c) (hn : PTime e n)
include hc hn

protected theorem listProd {U : ∀ x : Σ a, X a, Block (c x.1) → Op (Block (n x.1))} {l : ∀ a, List (X a)}
    (h : Steers (ext e X) (fun x => E x.1) U) (hl : PTime e l) : Steers e E fun a r => ((l a).map fun x => U ⟨a, x⟩ r).prod := by
  obtain ⟨junk, unitary, runs⟩ := h
  have product := Runs.listProd (E := E) (U := fun a x => selectedBy fun r => beside (U ⟨a, x⟩ r) (junk ⟨a, x⟩ r)) runs hl
    ((Listed.fin hc).sum ((Listed.fin hn).sum (.fin hn)))
  have allJunk a (r : Block (c a)) := isUnitary_prod_map (ι := Block (n a)) (fun x => junk ⟨a, x⟩ r) (unitary ⟨a, ·⟩ r) (l a)
  refine ⟨_, allJunk, product.congr fun a => ?_⟩
  dsimp only
  induction l a with
  | nil => simp [beside, selectedBy_one]
  | cons x l ih => simp only [List.map_cons, List.prod_cons, ← ih, selectedBy_mul, beside_mul]

/-- One gate on the spare register carries out the selected instruction, if that is of the kind `k`. -/
theorem if_kind [DecidableEq Name] {k : α → (ℕ ⊕ Name) × ℕ} (hk : PTime e k)
    (hi : PTime (ext e fun a => Block (c a)) fun x => i x.1 x.2) :
    Steers e E fun a r => if kind (i a r) = k a then run (E a).oracle [i a r] else 1 := by
  let gate a : Code Name (Fin (n a)) := [((k a).1, (List.finRange (n a)).take (k a).2)]
  let qubits a r := if kind (i a r) = k a ∧ (i a r).2.Nodup then (i a r).2 else []
  have distinct a r : (qubits a r).Nodup := by grind
  have runs : Runs e E fun a => run (E a).oracle (relabel (Sum.inr (α := Fin (n a))) (gate a)) :=
    .exactly (by dsimp only [gate]; polytime) (by ptime)
  refine ⟨fun a r => run (E a).oracle (if kind (i a r) = k a ∧ (i a r).2.Nodup then [] else gate a),
    fun a _ => isUnitary_run (E a).unitary _,
    (runs_rewired runs hc (fun a r => swapIn (qubits a r)) (fun a r => involutive_swapIn (distinct a r))
      (by dsimp only [qubits]; polytime)).congr fun a => congrArg selectedBy (funext fun r => ?_)⟩
  rw [← run_relabel]
  change _ = run _ (relabel (swapIn (qubits a r)) _)
  by_cases selected : kind (i a r) = k a ∧ (i a r).2.Nodup
  · simp only [qubits, ite_eq_left selected, ite_eq_left selected.1, beside, run_nil, onWires_one, Matrix.mul_one, ← run_relabel]
    simp only [gate, ← selected.1, kind, relabel, List.map_singleton, map_swapIn selected.2]
    rfl
  · have idle : (if kind (i a r) = k a then run (E a).oracle [i a r] else 1) = 1 :=
      ite_eq_right_iff.2 fun same => by rw [run_cons, placed_of_invalid fun valid => selected ⟨same, valid.2⟩]; simp
    simp only [qubits, ite_eq_right selected, idle, beside, onWires_one, Matrix.one_mul, ← run_relabel, swapIn_nil]
    simp only [gate, relabel, List.map_singleton, List.map_id]
    rfl

variable [Finite Name]

/-- There are polynomially many kinds, so the circuit can try them all. -/
theorem instruction (hi : PTime (ext e fun a => Block (c a)) fun x => i x.1 x.2) :
    Steers e E fun a r => run (E a).oracle [i a r] := by
  classical
  have size : PTime (ext e fun a => Block (c a)) fun x => (i x.1 x.2).1.getLeft?.getD 0 + (i x.1 x.2).2.length := by ptime
  obtain ⟨b, hb, le⟩ := exists_ptime_bound size (by ptime)
  let kinds a := ((allOf ((Fin (b a + 1) ⊕ Name) × Fin (b a + 1))).map fun k => (k.1.map Fin.val id, k.2.val)).dedup
  have all a r : kind (i a r) ∈ kinds a := by
    have le := le ⟨a, r⟩
    dsimp only at le
    generalize i a r = i at le
    refine List.mem_dedup.2 (List.mem_map.2 ?_)
    obtain ⟨k | name, l⟩ := i
    · exact ⟨(.inl ⟨k, by grind⟩, ⟨l.length, by grind⟩), mem_allOf _, rfl⟩
    · exact ⟨(.inr name, ⟨l.length, by grind⟩), mem_allOf _, rfl⟩
  refine (Steers.listProd hc hn (l := kinds)
    (if_kind (i := fun x : Σ _ : α, (ℕ ⊕ Name) × ℕ => i x.1) hc.weaken hn.weaken .var (by ptime))
    (by dsimp only [kinds]; polytime)).congr fun a r => ?_
  let : BEq ((ℕ ⊕ Name) × ℕ) := instBEqOfDecidableEq
  rw [List.prod_map_eq_pow_single (kind (i a r)) _ fun _ other _ => ite_eq_right other.symm, ite_eq_left rfl,
    List.count_eq_one_of_mem (List.nodup_dedup _) (all a r), pow_one]

/-- **The universal circuit.** The coins may select any circuit that a machine writes from them. -/
theorem circuit {C : ∀ x : Σ a, Block (c a), Code Name (Fin (n x.1))} (written : PTime (ext e fun a => Block (c a)) C) :
    Steers e E fun a r => run (E a).oracle (C ⟨a, r⟩) := by
  obtain ⟨steps, hsteps, le⟩ := exists_ptime_bound written.length (by ptime)
  -- After the end of the circuit, the instruction is a NOT gate on no qubits, which does nothing.
  refine (Steers.listProd hc hn (l := fun a => (List.range (steps a)).reverse)
    (instruction (i := fun x r => (C ⟨x.1, r⟩).getD x.2 (.inl 0, [])) hc.weaken hn.weaken (by ptime))
    (by ptime)).congr fun a r => ?_
  refine (congrArg _ (List.take_of_length_le (le ⟨a, r⟩))).symm.trans ?_
  dsimp only
  induction steps a with
  | zero => rfl
  | succ t ih =>
    rw [List.take_add_one, run_append, ih, List.range_succ, List.reverse_append, List.map_append, List.prod_append]
    cases last : (C ⟨a, r⟩)[t]? <;> simp [last, run_cons, placed_of_invalid, numberedGate]

end Steers

/-! ## Tossing the coins -/

theorem runs_hadamardTransform (hc : PTime e c) : Runs e E fun a => hadamardTransform (Fin (c a)) :=
  (Runs.exactly (C := fun a => below (c a) ((List.range (c a)).map fun i => (.inl 3, [i]))) (by polytime) (.fin hc)).congr
    fun a => by rw [run_below, codeOp_hadamards]

variable [Finite Name]

/-- Put the coins in uniform superposition, and run the universal circuit. -/
theorem QSample.coins {ν : ∀ x : Σ a, Block (c a), Law (Y x.1)} (hc : PTime e c)
    (next : QSample (ext e fun a => Block (c a)) (fun x => E x.1) ν) : QSample e E fun a => (unif _).bind fun r => ν ⟨a, r⟩ := by
  obtain ⟨n, hn, C, output, written, computed, close⟩ := next.common (by ptime)
  obtain ⟨junk, unitary, selected⟩ := Steers.circuit (E := E) hc hn written
  have toss := (runs_hadamardTransform (E := E) hc).onWires (κ := fun a => Fin (c a) ⊕ Fin (n a) ⊕ Fin (n a)) (fun _ => .inl)
    PTime.var.inl (by ptime)
  refine .of_runs (selected.mul toss) (fun a z => output ⟨a, fun j => z (.inl j)⟩ fun i => z (.inr (.inl i))) (by ptime) hn
    fun a => ?_
  have runs (r : Block (c a)) := isUnitary_run (ι := Fin (n a)) (E a).unitary (C ⟨a, r⟩)
  have both (r : Block (c a)) := isUnitary_beside (runs r) (unitary a r)
  rw [outcome_selectedBy isUnitary_hadamardTransform both, outcome_hadamardTransform, Law.bind_map]
  refine .bind _ fun r => ?_
  simp only [outcome_beside (runs r) (unitary a r), Law.bind_map, Law.map_map, Sum.elim_inl, Sum.elim_inr, Law.map_const]
  exact close ⟨a, r⟩

/-- An algorithm may first draw a classical sample, and then run an algorithm that depends on it. -/
protected theorem QSample.bind {μ : ∀ a, Law (X a)} {ν : ∀ x : Σ a, X a, Law (Y x.1)} (first : PSample e μ)
    (next : QSample (ext e X) (fun x => E x.1) ν) : QSample e E fun a => (μ a).bind fun x => ν ⟨a, x⟩ := by
  obtain ⟨c, sample, hc, drawn, same⟩ := exists_sampler first
  have tossed := next.pull (e' := ext e fun a => Block (c a)) (fun x => ⟨x.1, sample x.1 x.2⟩) (.ext_mk ptree_ext drawn)
  exact (QSample.coins (Y := Y) (E := E) hc tossed).congr fun a => by rw [same, law, Law.map_bind]

end TwoWeak.Uniform
