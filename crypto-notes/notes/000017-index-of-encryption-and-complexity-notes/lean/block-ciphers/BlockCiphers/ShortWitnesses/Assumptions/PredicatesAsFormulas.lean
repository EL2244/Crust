import BlockCiphers.Definitions.PseudorandomFunctions
import BlockCiphers.SchemeSecurity.Background.Translation.SimulatingBinaryGates

/-! Literals, conjunctions, disjunctions and inner products are expressed by formulas of fixed depth (`Tree`) whose
descriptions are computed from the instance with two gates per bit (`Has`). A circuit for parity-SAT then computes
the parity of the number of solutions of any such family, with linear growth in size (`solve`). -/

namespace SizeBridge
open Classical SizeModel SizeModel.Code SizeModel.Code.Circ SizeModel.KeyShrink
variable {v : Nat} {Y : Type}

def clen (v : Nat) : Nat → Nat | 0 => v + 1 | d + 1 => 4 + (clen v d + clen v d)
theorem code_len : ∀ {d} (φ : ThreeXors.Tree v d), φ.code.length = clen v d
  | _, .leaf _ _ => by simp [ThreeXors.Tree.code, clen]
  | _, .gate _ l r => by simp [ThreeXors.Tree.code, clen, code_len l, code_len r]; omega
def Cheap (c : Bits Y → List (Fin 2)) : Prop := ∀ j, PComp 2 fun y (_ : Unit) => tb ((c y).getD j 0)
theorem cheap_const (l : List (Fin 2)) : Cheap fun _ : Bits Y => l := fun _ => Comp.plain (Comp.consts _)
theorem cheap_append {c c' : Bits Y → List (Fin 2)} {n : Nat} (h : Cheap c) (h' : Cheap c') (l : ∀ y, (c y).length = n) :
    Cheap fun y => c y ++ c' y := fun j => by
  by_cases e : j < n
  · exact pmono (h j) (Nat.le_refl _) fun y => by
      simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (l y ▸ e)]
  · exact pmono (h' (j - n)) (Nat.le_refl _) fun y => by
      simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by rw [l y]; omega), l y]
def Has (d : Nat) (P : Bits Y → ThreeXors.Bits (Fin v) → Prop) : Prop :=
  ∃ φ : Bits Y → ThreeXors.Tree v d, Cheap (fun y => (φ y).code) ∧ ∀ y x, (φ y).val x = 1 ↔ P y x
variable {d : Nat} {P Q : Bits Y → ThreeXors.Bits (Fin v) → Prop}
theorem Has.congr (h : Has d P) (e : ∀ y x, P y x ↔ Q y x) : Has d Q :=
  let ⟨φ, a, b⟩ := h; ⟨φ, a, fun y x => (b y x).trans (e y x)⟩
theorem has_leaf (i : Option (Fin v)) (c : Bits Y → Bool) (h : PComp 2 fun y (_ : Unit) => c y) :
    Has 0 fun y x => i.elim 0 x + fb (c y) = 1 := by
  refine ⟨fun y => .leaf i (fb (c y)), fun j => ?_, fun _ _ => Iff.rfl⟩
  cases j with
  | zero => exact pmono h (Nat.le_refl _) fun y => funext fun _ => (tb_fb _).symm
  | succ j => exact pmono (cheap_const (List.ofFn fun j : Fin v => if i = some j then 1 else 0) j) (Nat.le_refl _) fun y => rfl
theorem has_const (p : Prop) : Has (Y := Y) (v := v) 0 fun _ _ => p :=
  (has_leaf none (fun _ => decide p) (Comp.plain (Comp.consts _))).congr fun _ _ => by
    by_cases h : p <;> simp [h, fb]
theorem lit_iff (u : Fin 2) (b : Bool) : u + fb (!b) = 1 ↔ tb u = b := by revert u b; decide
theorem has_lit (i : Fin v) (b : Bool) : Has (Y := Y) 0 fun _ x => tb (x i) = b :=
  (has_leaf (some i) (fun _ => !b) (Comp.plain (Comp.consts _))).congr fun _ _ => lit_iff _ _
theorem has_gate (θ : Fin 4) (op : Prop → Prop → Prop)
    (e : ∀ u w : Fin 2, (if θ.val ≤ u.val + w.val then (1 : Fin 2) else 0) = 1 ↔ op (u = 1) (w = 1))
    (h : Has d P) (k : Has d Q) : Has (d + 1) fun y x => op (P y x) (Q y x) := by
  obtain ⟨φ, a, b⟩ := h
  obtain ⟨ψ, a', b'⟩ := k
  refine ⟨fun y => .gate θ (φ y) (ψ y), cheap_append (cheap_const _) (cheap_append a a' fun y => code_len _) fun _ => rfl,
    fun y x => (e _ _).trans ?_⟩
  rw [propext (b y x), propext (b' y x)]
theorem Has.and (h : Has d P) (k : Has d Q) : Has (d + 1) fun y x => P y x ∧ Q y x := has_gate 2 And (by decide) h k
theorem Has.or (h : Has d P) (k : Has d Q) : Has (d + 1) fun y x => P y x ∨ Q y x := has_gate 1 Or (by decide) h k
theorem Has.mono (h : Has d P) {d' : Nat} (l : d ≤ d') : Has d' P := by
  induction l with
  | refl => exact h
  | step _ ih => exact (ih.and ih).congr fun _ _ => and_self_iff

theorem tree_ind {α : Type} (G : α → Prop) (Q : Nat → List α → Prop) (h0 : Q 0 []) (h1 : ∀ a, G a → Q 0 [a])
    (hs : ∀ e l l', Q e l → Q e l' → Q (e + 1) (l ++ l')) : ∀ e l, (∀ a ∈ l, G a) → l.length ≤ 2 ^ e → Q e l
  | 0, [], _, _ => h0
  | 0, [a], g, _ => h1 a (g a (by simp))
  | 0, _ :: _ :: _, _, h => by simp at h
  | e + 1, l, g, h => List.take_append_drop (2 ^ e) l ▸ hs e _ _
      (tree_ind G Q h0 h1 hs e _ (fun a m => g a (List.mem_of_mem_take m)) (by simp))
      (tree_ind G Q h0 h1 hs e _ (fun a m => g a (List.mem_of_mem_drop m)) (by rw [Nat.pow_succ] at h; simp; omega))

theorem has_all {α : Type} (R : α → Bits Y → ThreeXors.Bits (Fin v) → Prop) (l : List α) (h : ∀ a ∈ l, Has d (R a)) {e : Nat}
    (n : l.length ≤ 2 ^ e) : Has (d + e) fun y x => ∀ a ∈ l, R a y x :=
  tree_ind (fun a => Has d (R a)) (fun e l => Has (d + e) fun y x => ∀ a ∈ l, R a y x)
    (((has_const True).mono (Nat.zero_le _)).congr fun _ _ => by simp) (fun a g => g.congr fun _ _ => by simp)
    (fun _ _ _ p q => (p.and q).congr fun _ _ => List.forall_mem_append.symm) e l h n
theorem has_any {α : Type} (R : α → Bits Y → ThreeXors.Bits (Fin v) → Prop) (l : List α) (h : ∀ a ∈ l, Has d (R a)) {e : Nat}
    (n : l.length ≤ 2 ^ e) : Has (d + e) fun y x => ∃ a, a ∈ l ∧ R a y x :=
  tree_ind (fun a => Has d (R a)) (fun e l => Has (d + e) fun y x => ∃ a, a ∈ l ∧ R a y x)
    (((has_const False).mono (Nat.zero_le _)).congr fun _ _ => by simp) (fun a g => g.congr fun _ _ => by simp)
    (fun _ _ _ p q => (p.or q).congr fun _ _ => by simp only [List.mem_append, or_and_right, exists_or]) e l h n

/-- The inner product of a and x over the positions in a list. -/
def dot {I : Type} (L : List I) (a x : Bits I) : Bool := L.foldr (fun i b => xor (a i && x i) b) false
theorem dot_append {I : Type} (l l' : List I) (a x : Bits I) : dot (l ++ l') a x = xor (dot l a x) (dot l' a x) := by
  induction l with
  | nil => simp [dot]
  | cons i l ih => simp only [dot, List.cons_append, List.foldr_cons] at *; rw [ih, Bool.xor_assoc]
theorem has_dot {I : Type} (ι : I → Fin v) (r : Bits I) (l : List I) {e : Nat} (n : l.length ≤ 2 ^ e) :
    ∀ b, Has (Y := Y) (2 * e) fun _ x => dot l r (fun i => tb (x (ι i))) = b :=
  tree_ind (fun _ => True) (fun e l => ∀ b, Has (Y := Y) (2 * e) fun _ x => dot l r (fun i => tb (x (ι i))) = b)
    (fun b => has_const (false = b))
    (fun a _ b => by
      cases h : r a
      · exact (has_const (false = b)).congr fun _ _ => by simp [dot, h]
      · exact (has_lit (ι a) b).congr fun _ _ => by simp [dot, h])
    (fun _ l l' p q b => (((p false).and (q b)).or ((p true).and (q (!b)))).congr fun _ x => by
      rw [dot_append]; cases dot l r _ <;> cases dot l' r _ <;> cases b <;> simp) e l (fun _ _ => trivial) n

/-- With a circuit for parity-SAT one counts the solutions of any family of trees whose codes are cheap. -/
theorem solve {D S L : Nat} {A : ThreeXors.Bits (Fin L) → ThreeXors.Bits Unit} (hA : ThreeXors.HasCircuit A S)
    (ok : ∀ φ : ThreeXors.Tree v D, (A (fun j => φ.code.getD j 0) ()).val = ((ThreeXors.bits v).filter fun x => φ.val x = 1).length % 2)
    (h : Has D P) : PComp ((5 * S + 2) * 5 + 2) fun y (_ : Unit) =>
      ((ThreeXors.bits v).filter fun x => decide (P y x)).length % 2 == 1 := by
  obtain ⟨φ, a, b⟩ := h
  refine pmono (cells (hasWB hA) (fun y (j : Fin L) => tb ((φ y).code.getD j 0)) fun j => a j) (Nat.le_refl _) fun y => funext fun _ => ?_
  have := ok (φ y)
  simp only [b] at this
  show tb (A (up (dn fun j : Fin L => (φ y).code.getD j 0)) ()) = _
  rw [up_dn, ← this]; generalize A _ () = u; revert u; decide

theorem has_y (o : Y) (b : Bool) : Has (v := v) 0 fun y _ => y o = b := by
  cases b
  · exact (has_leaf none (fun y => !y o) (pmono (Comp.plain (Comp.nand o o)) (by omega) fun y => by simp)).congr
      fun y _ => by cases y o <;> simp [fb]
  · exact (has_leaf none (fun y => y o) (pwire 2 fun _ => o)).congr fun y _ => by cases y o <;> simp [fb]

end SizeBridge
