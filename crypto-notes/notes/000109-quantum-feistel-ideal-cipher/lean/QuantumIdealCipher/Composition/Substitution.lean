import QuantumIdealCipher.Composition.Codes

/-! # Answering the queries of one circuit by other circuits

Each query gate of the outer circuit is replaced by an inner circuit, on the `k` qubits of that gate and on a memory of
its own. The first `o` qubits of the outer circuit belong to its caller and stay in place. After them the two memories
grow independently, so one gets the even places and the other the odd places. -/

noncomputable section
namespace QuantumIdealCipher.Code
open Matrix Shared.Quantum Complexity
open scoped Kronecker
variable {k m m' o size : ℕ} {O : QGate}

/-- The place of a qubit of the outer circuit. -/
def outer (o i : ℕ) : ℕ := if i < o then i else o + 2 * (i - o)

/-- The place of a qubit of the inner circuit that answers a query on the qubits `l`. -/
def inner (o k : ℕ) (l : List ℕ) (i : ℕ) : ℕ := if i < k then outer o (l.getD i 0) else o + 2 * (i - k) + 1

/-- What becomes of one gate. -/
def substGate (o k : ℕ) (g : Option (Fin 12) × List ℕ) (body : Code) : Code :=
  if g.1 = none then body.rename (inner o k g.2) else rename (outer o) [g]

/-- Replaces the queries by the circuits `body j`, `body (j + 1)` and so on. -/
def subst (o k : ℕ) (body : ℕ → Code) (code : Code) (j : ℕ) : Code :=
  (List.range code.length).flatMap fun i => substGate o k (code.getD i (none, [])) (body (j + queries (code.take i)))

theorem subst_cons (body : ℕ → Code) (g) (code : Code) (j : ℕ) :
    subst o k body (g :: code) j = substGate o k g (body j) ++ code.subst o k body (j + queries [g]) := by
  rw [subst, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  refine congrArg (_ ++ List.flatMap · _) (funext fun i => ?_)
  rw [add_assoc, ← queries_append]
  rfl

/-- Substitution brings in no new kind of gate. -/
theorem forall_mem_subst {allowed : Option (Fin 12) → Prop} {body : ℕ → Code}
    (inside : ∀ j, ∀ g ∈ body j, allowed g.1) :
    ∀ (code : Code) (j), (∀ g ∈ code, allowed g.1) → ∀ g ∈ code.subst o k body j, allowed g.1
  | [], _, _ => by simp [subst]
  | g :: code, j, outside => by
    rw [subst_cons, List.forall_mem_append]
    refine ⟨?_, forall_mem_subst inside code _ fun g h => outside g (.tail _ h)⟩
    unfold substGate rename
    split_ifs <;> rw [List.forall_mem_map]
    exacts [inside j, List.forall_mem_singleton.2 (outside g (.head _))]

/-! ## The two memories in their places -/

/-- The outer qubits and the inner memory, woven together. -/
def weave {N : ℕ} (o size : ℕ) (p : (Fin N → Bool) × (Fin m' → Bool)) (i : Fin size) : Bool :=
  if i < o then (List.ofFn p.1).getD i false
  else if (i - o) % 2 = 0 then (List.ofFn p.1).getD (o + (i - o) / 2) false
  else (List.ofFn p.2).getD ((i - o) / 2) false

theorem weave_outer {N : ℕ} (p : (Fin N → Bool) × (Fin m' → Bool)) (i : Fin N) (h) :
    weave o size p ⟨outer o i, h⟩ = p.1 i := by
  by_cases lt : i < o
  · simp [weave, outer, lt]
  · simp [weave, outer, lt, Nat.add_sub_cancel' (not_lt.1 lt)]

theorem weave_inner {N : ℕ} (p : (Fin N → Bool) × (Fin m' → Bool)) (i : Fin m') (h) :
    weave o size p ⟨o + 2 * i + 1, h⟩ = p.2 i := by
  rw [weave, ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega), show (o + 2 * i + 1 - o) / 2 = i by omega]
  simp

theorem weave_append (u : Fin o → Bool) (μ : Fin m → Bool) (ν : Fin m' → Bool) :
    weave o (o + size) (Fin.append u μ, ν) = Fin.append u (weave 0 size (μ, ν)) := by
  refine funext (Fin.addCases (fun i => ?_) fun i => ?_)
  · simp [weave, List.getElem?_append_left]
  · simp [weave, List.getElem?_append_right]

theorem weave_false : weave o size ((fun _ : Fin m => false), fun _ : Fin m' => false) = fun _ => false := by
  ext i
  simp only [weave, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

variable (room : 2 * (m + m') ≤ size)

include room in
theorem weave_injective : Function.Injective (weave (N := m) (m' := m') 0 size) := fun p p' same =>
  Prod.ext
    (funext fun i => by rw [← weave_outer (o := 0) (size := size) p i (by simp [outer]; omega), same, weave_outer])
    (funext fun i => by rw [← weave_inner (o := 0) (size := size) p i (by omega), same, weave_inner])

variable (o) in
/-- The places of the outer qubits. -/
def outerWires : Fin (o + m) ↪ Fin (o + size) where
  toFun i := ⟨outer o i, by unfold outer; split_ifs <;> omega⟩
  inj' i j same := by
    have : outer o i = outer o j := congrArg Fin.val same
    unfold outer at this
    split_ifs at this <;> omega

variable (o) in
/-- The places of the inner memory. -/
def innerWires : Fin m' ↪ Fin (o + size) where
  toFun i := ⟨o + 2 * i + 1, by omega⟩
  inj' i j same := by have : o + 2 * i + 1 = o + 2 * j + 1 := congrArg Fin.val same; omega

theorem outerWires_ne (i j) : outerWires o room i ≠ innerWires o room j := fun same => by
  have : outer o i = o + 2 * j + 1 := congrArg Fin.val same
  unfold outer at this
  split_ifs at this <;> omega

@[simp] theorem weave_outerWires (p : (Fin (o + m) → Bool) × (Fin m' → Bool)) (i) :
    weave o _ p (outerWires o room i) = p.1 i := weave_outer ..

@[simp] theorem weave_innerWires (p : (Fin (o + m) → Bool) × (Fin m' → Bool)) (i) :
    weave o _ p (innerWires o room i) = p.2 i := weave_inner ..

/-- Every other place is unused. -/
theorem weave_cases (i : Fin (o + size)) : (∃ a, outerWires o room a = i) ∨ (∃ a, innerWires o room a = i) ∨
    ∀ p : (Fin (o + m) → Bool) × (Fin m' → Bool), weave o _ p i = false := by
  simp only [weave, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs with lt _ even inside inside
  any_goals exact .inr (.inr fun _ => rfl)
  · exact .inl ⟨⟨i, ‹_›⟩, Fin.ext (ite_eq_left lt)⟩
  · exact .inl ⟨⟨_, inside⟩, Fin.ext ((ite_eq_right (by simp)).trans (by simp only; omega))⟩
  · exact .inr (.inl ⟨⟨_, inside⟩, Fin.ext (show o + 2 * ((i - o) / 2) + 1 = i by omega)⟩)

/-! ## The effect of the new circuit -/

/-- The operator of a circuit on the `k` qubits of a query and `m` qubits of memory. -/
def asOracle (code : Code) (O : QGate) (k m : ℕ) : Op ((Fin k → Bool) × (Fin m → Bool)) :=
  (code.matrix O (k + m)).submatrix (Fin.appendEquiv k m) (Fin.appendEquiv k m)

include room

theorem actsOn_rename_outer {code : Code} (below : code.Below (o + m)) :
    ActsOn ((code.rename (outer o)).matrix O (o + size)) (weave o _)
      (code.matrix O (o + m) ⊗ₖ (1 : Op (Fin m' → Bool))) := fun ψ p => by
  have read (p : _ × (Fin m' → Bool)) : weave o _ p ∘ outerWires o room = p.1 := funext (weave_outerWires room p)
  rw [matrix_rename (outerWires o room) (fun _ => rfl) below, onWires_mulVec, kronecker_one_mulVec, read]
  refine congrFun (congrArg _ (funext fun x => congrArg ψ ?_)) _
  refine ((eq_overwrite_iff ..).2 ⟨fun i hi => ?_, read (x, p.2)⟩).symm
  rcases weave_cases room i with used | ⟨a, rfl⟩ | unused
  · exact (hi used).elim
  · simp only [weave_innerWires]
  · simp only [unused]

theorem actsOn_rename_inner {body : Code} (below : body.Below (k + m')) (w : Fin k ↪ Fin (o + m)) :
    ActsOn ((body.rename (inner o k (List.ofFn fun i => (w i).val))).matrix O (o + size)) (weave o _)
      (onWiresWith w (body.asOracle O k m')) := fun ψ p => by
  obtain ⟨E, left, right⟩ : ∃ E : Fin (k + m') ↪ Fin (o + size),
      (∀ i, E (Fin.castAdd m' i) = outerWires o room (w i)) ∧ ∀ i, E (Fin.natAdd k i) = innerWires o room i :=
    ⟨finSumFinEquiv.symm.toEmbedding.trans ⟨_, (w.trans (outerWires o room)).injective.sumElim
      (innerWires o room).injective fun _ _ => outerWires_ne room _ _⟩, by simp, by simp⟩
  have places : ∀ i, (E i).val = inner o k (List.ofFn fun i => (w i).val) i :=
    Fin.addCases (fun i => (congrArg Fin.val (left i)).trans (show outer o (w i) = _ by simp [inner]))
      fun i => (congrArg Fin.val (right i)).trans (show o + 2 * i + 1 = _ by simp [inner])
  have read (p : _ × _) : weave o _ p ∘ E = Fin.append (p.1 ∘ w) p.2 :=
    funext (Fin.addCases (fun i => by simp [left]) fun i => by simp [right])
  rw [matrix_rename E places below, onWires_mulVec, onWiresWith_mulVec, read]
  refine (ActsOn.submatrix _ (Fin.appendEquiv k m') _ (p.1 ∘ w, p.2)).trans
    (congrFun (congrArg _ (funext fun x => congrArg ψ ?_)) _)
  refine ((eq_overwrite_iff ..).2 ⟨fun i hi => ?_, by rw [read, overwrite_comp]; rfl⟩).symm
  rcases weave_cases room i with ⟨a, rfl⟩ | ⟨a, rfl⟩ | unused
  · simp only [weave_outerWires]
    exact overwrite_of_notMem _ _ _ fun ⟨b, hb⟩ => hi ⟨_, hb ▸ left b⟩
  · exact (hi ⟨_, right a⟩).elim
  · simp only [unused]

/-- The new circuit runs the outer circuit against the oracle that the inner circuits form. -/
theorem actsOn_subst {body : ℕ → Code} {code : Code} {j : ℕ} (below : code.Below (o + m)) (tidy : code.Tidy k)
    (bodies : ∀ i < j + code.queries, (body i).Below (k + m')) :
    ActsOn ((code.subst o k body j).matrix O (o + size)) (weave o _)
      (code.withMemory (o + m) (fun i => (body i).asOracle O k m') j) := by
  induction code generalizing j with
  | nil => exact .one
  | cons g code ih =>
    have rest := ih (j := j + queries [g]) (fun g h => below g (.tail _ h)) (fun g h => tidy g (.tail _ h))
      (by rwa [add_assoc, ← queries_append])
    rw [subst_cons, matrix_append]
    obtain ⟨_ | g, l⟩ := g <;> refine rest.mul ?_
    · have wires := exists_wires_iff.2 ⟨tidy _ (.head _) rfl, below _ (.head _)⟩
      have acts := actsOn_rename_inner (O := O) room (bodies j (by simp)) wires.choose
      rw [← wires.choose_spec] at acts
      rwa [dite_eq_left wires]
    · have acts := actsOn_rename_outer (O := O) room (List.forall_mem_singleton.2 (below _ (.head _)))
      rwa [matrix_cons, matrix_nil, Matrix.one_mul] at acts

end QuantumIdealCipher.Code
