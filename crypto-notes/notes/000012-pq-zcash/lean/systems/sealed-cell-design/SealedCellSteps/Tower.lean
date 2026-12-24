import SealedCellSteps.AuthSoundness
/-! The tower on witnesses. -/
namespace SealedCell
open TowerField Leaf
variable {E : Env} {Q : Qy → Prop}
/-- All that tower nodes can export: any number of children, depth, order, repeats, Canon slots. A = what an Au slot admits (a parameter: supply takes any A).
other = a fact of any other kind, told apart by length; allowing these only makes the model more general. -/
inductive Tw (E : Env) (Q : Qy → Prop) (A : Dg → Prop) : Dg → Prop
  | zero : Tw E Q A Z
  | p {y} : ObjP E Q y → Tw E Q A y
  | au {y} : A y → Q (auQ y) → Tw E Q A (ev E (auQ y))
  | other {m} : Q ("st", m) → m.length ∉ [5, 8, 34] → Tw E Q A (ev E ("st", m))
  | sn {l r} : Tw E Q A l → Tw E Q A r → Q (snQ l r) → Tw E Q A (ev E (snQ l r))
  | left {l r} : Tw E Q A (ev E (snQ l r)) → Q (snQ l r) → Tw E Q A l
  | right {l r} : Tw E Q A (ev E (snQ l r)) → Q (snQ l r) → Tw E Q A r
  | td {y} : Td E Q → Tw E Q A y
inductive Tr (E : Env) (Q : Qy → Prop) (A : Dg → Prop) : Dg → Prop
  | zero : Tr E Q A Z
  | p {x w} : PRel E x w → All Q (PQ E x w) → Tr E Q A (ev E x.Q)
  | au {y} : A y → Q (auQ y) → Tr E Q A (ev E (auQ y))
  | other {m} : Q ("st", m) → m.length ∉ [5, 8, 34] → Tr E Q A (ev E ("st", m))
  | sn {l r} : Tr E Q A l → Tr E Q A r → Q (snQ l r) → Tr E Q A (ev E (snQ l r))
variable {A : Dg → Prop}
theorem PQ_x {x w} (q : All Q (PQ E x w)) : Q x.Q := q _ (by simp [PQ])
theorem Tr.inv (J : Inj E Q) {y m} (t : Tr E Q A y) (q : Q ("st", m)) (e : y = ev E ("st", m)) : (∃ x w, PRel E x w ∧ All Q (PQ E x w) ∧ x.Q.2 = m) ∨ (∃ z, A z ∧ (auQ z).2 = m) ∨
    m.length ∉ [5, 8, 34] ∨ ∃ l r, Tr E Q A l ∧ Tr E Q A r ∧ (snQ l r).2 = m := by
  cases t with
  | zero => exact absurd e.symm (J.nz q (.inl rfl))
  | p a b => exact .inl ⟨_, _, a, b, J.inj (PQ_x b) q rfl e⟩
  | au a b => exact .inr (.inl ⟨_, a, J.inj b q rfl e⟩)
  | other a b => exact .inr (.inr (.inl (by have := J.inj a q rfl e; simp only at this; exact this ▸ b)))
  | sn a b c => exact .inr (.inr (.inr ⟨_, _, a, b, J.inj c q rfl e⟩))
theorem Tr.inv_sn (J : Inj E Q) {l r} (t : Tr E Q A (ev E (snQ l r))) (q : Q (snQ l r)) : Tr E Q A l ∧ Tr E Q A r := by
  rcases t.inv J q rfl with ⟨_, _, _, _, e⟩ | ⟨_, _, e⟩ | e | ⟨_, _, a, b, e⟩
  · cases (by simpa [Stmt.Q, D.l] using congrArg List.length e : False)
  · cases (by simpa [auQ, D.l] using congrArg List.length e : False)
  · simp [D.l] at e
  · obtain ⟨rfl, rfl⟩ := l_inj2 e; exact ⟨a, b⟩
theorem Stmt.inj {x y : Stmt} (e : x.Q.2 = y.Q.2) : x = y := by
  obtain ⟨f, l, o, a1, a2, a3, a4, a5, a6, a7, a8⟩ := x; obtain ⟨f', l', o', b1, b2, b3, b4, b5, b6, b7, b8⟩ := y
  simp only [Stmt.Q, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨k, rfl, e⟩ := e
  have e1 := l_inj e; have e2 := l_inj e1.2; have e3 := l_inj e2.2; have e4 := l_inj e3.2; have e5 := l_inj e4.2; have e6 := l_inj e5.2; have e7 := l_inj2 e6.2
  rw [e1.1, e2.1, e3.1, e4.1, e5.1, e6.1, e7.1, e7.2]; clear e e1 e2 e3 e4 e5 e6 e7
  revert k; cases f <;> cases l <;> cases f' <;> cases l' <;> simp <;> decide
theorem Tr.inv_d (J : Inj E Q) {x : Stmt} (t : Tr E Q A (ev E x.Q)) (q : Q x.Q) : ∃ w, PRel E x w ∧ All Q (PQ E x w) := by
  rcases t.inv J q rfl with ⟨_, w, a, b, e⟩ | ⟨_, _, e⟩ | e | ⟨_, _, a, b, e⟩
  · cases Stmt.inj (y := x) e; exact ⟨w, a, b⟩
  · cases (by simpa [auQ, D.l] using congrArg List.length e : False)
  · simp [D.l] at e
  · cases (by simpa [snQ, D.l] using congrArg List.length e : False)
theorem Tr.inv_au (J : Inj E Q) {y} (t : Tr E Q A (ev E (auQ y))) (q : Q (auQ y)) : A y := by
  rcases t.inv J q rfl with ⟨_, w, a, b, e⟩ | ⟨_, a, e⟩ | e | ⟨_, _, a, b, e⟩
  · cases (by simpa [Stmt.Q, D.l] using congrArg List.length e : False)
  · exact l_inj1 (List.cons.inj e).2 ▸ a
  · simp [D.l] at e
  · cases (by simpa [snQ, D.l] using congrArg List.length e : False)
theorem Tw.sound (J : Inj E Q) {y} (t : Tw E Q A y) : Tr E Q A y := by
  induction t with
  | zero => exact .zero
  | p o => obtain ⟨_, _, a, b, rfl⟩ := o.resolve_right J.td; exact .p a b
  | au a b => exact .au a b
  | other a b => exact .other a b
  | sn _ _ q a b => exact .sn a b q
  | left _ q a => exact (a.inv_sn J q).1
  | right _ q a => exact (a.inv_sn J q).2
  | td t => exact absurd t J.td
/-- a tree the validator hashes -/
inductive BT | leaf (y : Dg) | node (l r : BT)
def BT.root (E : Env) : BT → Dg | leaf y => y | node l r => ev E (snQ (l.root E) (r.root E))
def BT.qs (E : Env) : BT → List Qy | leaf _ => [] | node l r => snQ (l.root E) (r.root E) :: (l.qs E ++ r.qs E)
def BT.leaves : BT → List Dg | leaf y => [y] | node l r => l.leaves ++ r.leaves
theorem Tw.leaves : ∀ {b : BT}, Tw E Q A (b.root E) → All Q (b.qs E) → ∀ y ∈ b.leaves, Tw E Q A y
  | .leaf _, t, _ => List.forall_mem_singleton.2 t
  | .node .., t, q => by
    simp only [All, BT.qs, List.forall_mem_cons, List.forall_mem_append] at q
    exact List.forall_mem_append.2 ⟨(t.left q.1).leaves q.2.1, (t.right q.1).leaves q.2.2⟩
def layer : List BT → List BT | a :: b :: l => .node a b :: layer l | l => l
/-- left-packed tree, an odd value moves up -/
def pack : Nat → List BT → BT | _, [] => .leaf Z | _, [a] => a | 0, a :: _ => a | n+1, l => pack n (layer l)
theorem layer_leaves : ∀ l, (layer l).flatMap BT.leaves = l.flatMap BT.leaves ∧ 2 * (layer l).length ≤ l.length + 1
  | [] => by simp [layer] | [_] => by simp [layer]
  | a :: b :: l => by have := layer_leaves l; simp [layer, BT.leaves, this.1]; omega
theorem pack_leaves : ∀ n l, l ≠ [] → l.length ≤ n + 1 → (pack n l).leaves = l.flatMap BT.leaves
  | _, [], h, _ => absurd rfl h
  | n, [a], _, _ => by cases n <;> simp [pack]
  | 0, _ :: _ :: _, _, h => by simp at h
  | n+1, a :: b :: l, _, h => by
    have := layer_leaves (a :: b :: l)
    rw [show pack (n+1) (a :: b :: l) = pack n (layer (a :: b :: l)) from rfl, pack_leaves n _ (by simp [layer]) (by simp only [List.length_cons] at *; omega), this.1]
end SealedCell
