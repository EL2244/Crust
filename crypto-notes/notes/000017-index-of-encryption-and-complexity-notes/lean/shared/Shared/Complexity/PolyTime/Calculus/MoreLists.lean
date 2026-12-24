import Shared.Complexity.PolyTime.Calculus.Finset
import Shared.Complexity.PolyTime.Calculus.Algebra

/-! Rules for Boolean operations, for further operations on lists, and for loops whose state grows slowly. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {β γ δ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (δ a)]
variable {l l' : ∀ a, List (β a)} {m n : α → ℕ} {x y : ∀ a, β a}

/-! ## Bits and options -/
section
variable {b c : α → Bool}
@[ptime] theorem PTime.boolNot (hb : PTime e b) : PTime e fun a => !b a := PTime.app (fun _ => not) b (.const _) hb
theorem PTime.boolOp (op : Bool → Bool → Bool) (hb : PTime e b) (hc : PTime e c) : PTime e fun a => op (b a) (c a) :=
  PTime.app (fun a => op (b a)) c (PTime.app (fun _ => op) b (.const _) hb) hc
@[ptime] theorem PTime.boolAnd (hb : PTime e b) (hc : PTime e c) : PTime e fun a => b a && c a := .boolOp and hb hc
@[ptime] theorem PTime.boolOr (hb : PTime e b) (hc : PTime e c) : PTime e fun a => b a || c a := .boolOp or hb hc
@[ptime] theorem PTime.boolXor (hb : PTime e b) (hc : PTime e c) : PTime e fun a => b a ^^ c a := .boolOp xor hb hc
end
@[ptime] protected theorem PTime.beq [∀ a, BEq (β a)] [∀ a, LawfulBEq (β a)] (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => x a == y a := PTime.congr (PDec.eq hx hy) fun _ => Bool.eq_iff_iff.2 (by simp)
@[ptime] protected theorem PTime.bne [∀ a, BEq (β a)] [∀ a, LawfulBEq (β a)] (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => x a != y a := (hx.beq hy).boolNot
@[ptime] protected theorem PTime.isSome {o : ∀ a, Option (β a)} (ho : PTime e o) : PTime e fun a => (o a).isSome :=
  PTime.optionCases (f := fun _ o => o.isSome) ho (.const false) (.const true)
@[ptime] protected theorem PTime.isNone {o : ∀ a, Option (β a)} (ho : PTime e o) : PTime e fun a => (o a).isNone :=
  PTime.optionCases (f := fun _ o => o.isNone) ho (.const true) (.const false)
@[ptime] theorem PTime.optionToList {o : ∀ a, Option (β a)} (ho : PTime e o) : PTime e fun a => (o a).toList :=
  PTime.optionCases (f := fun _ o => o.toList) ho .nil (.cons .var .nil)
@[ptime] theorem PTime.optionGet {o : ∀ a, Option (β a)} {h : ∀ a, (o a).isSome} (ho : PTime e o) :
    PTime e fun a => (o a).get (h a) := .of_some (ho.congr fun _ => Option.some_get _)

/-! ## Lists -/
section
variable {p : ∀ a, β a → Bool}

@[ptime] theorem PTime.listAll (hl : PTime e l) (hp : PTime (ext e β) fun x => p x.1 x.2) :
    PTime e fun a => (l a).all (p a) :=
  PTime.congr (PDec.ballList (p := fun a b => p a b = true) hl (.eq hp (.const _))) fun _ => Bool.eq_iff_iff.2 (by simp)
@[ptime] theorem PTime.listAny (hl : PTime e l) (hp : PTime (ext e β) fun x => p x.1 x.2) :
    PTime e fun a => (l a).any (p a) :=
  PTime.congr (PDec.bexList (p := fun a b => p a b = true) hl (.eq hp (.const _))) fun _ => Bool.eq_iff_iff.2 (by simp)
@[ptime] protected theorem PTime.countP (hl : PTime e l) (hp : PTime (ext e β) fun x => p x.1 x.2) :
    PTime e fun a => (l a).countP (p a) := (hl.filter hp).length.congr fun _ => List.countP_eq_length_filter
@[ptime] protected theorem PTime.findIdx (hl : PTime e l) (hp : PTime (ext e β) fun x => p x.1 x.2) :
    PTime e fun a => (l a).findIdx (p a) :=
  (PTime.idxOf (.const true) (hl.map hp)).congr fun a => by simp [List.idxOf, List.findIdx_map, Function.comp_def]
@[ptime] protected theorem PTime.takeWhile (hl : PTime e l) (hp : PTime (ext e β) fun x => p x.1 x.2) :
    PTime e fun a => (l a).takeWhile (p a) :=
  ((hl.findIdx (p := fun a b => !p a b) hp.boolNot).take hl).congr fun _ => List.takeWhile_eq_take_findIdx_not
@[ptime] protected theorem PTime.dropWhile (hl : PTime e l) (hp : PTime (ext e β) fun x => p x.1 x.2) :
    PTime e fun a => (l a).dropWhile (p a) :=
  ((hl.findIdx (p := fun a b => !p a b) hp.boolNot).drop hl).congr fun _ => List.dropWhile_eq_drop_findIdx_not
end
section
variable [∀ a, BEq (β a)] [∀ a, LawfulBEq (β a)]
@[ptime] protected theorem PTime.count (hx : PTime e x) (hl : PTime e l) : PTime e fun a => (l a).count (x a) :=
  hl.countP (p := fun a b => b == x a) (PTime.var.beq hx.weaken)
@[ptime] theorem PTime.idxOfBEq (hx : PTime e x) (hl : PTime e l) : PTime e fun a => (l a).idxOf (x a) :=
  hl.findIdx (p := fun a b => b == x a) (PTime.var.beq hx.weaken)
@[ptime] protected theorem PTime.contains (hl : PTime e l) (hx : PTime e x) : PTime e fun a => (l a).contains (x a) :=
  PTime.congr (PDec.memList hx hl) fun _ => Bool.eq_iff_iff.2 (by simp)
@[ptime] protected theorem PTime.lookup {t : ∀ a, List (β a × γ a)} (hx : PTime e x) (ht : PTime e t) :
    PTime e fun a => (t a).lookup (x a) := by
  refine PTime.congr (f := fun a => ((t a).find? fun r => x a == r.1).map fun r => r.2) (by ptime) fun a => ?_
  induction t a with
  | nil => rfl
  | cons r t ih => cases h : x a == r.1 <;> simp [List.lookup, List.find?, h, ih]
end
@[ptime] protected theorem PTime.isEmpty (hl : PTime e l) : PTime e fun a => (l a).isEmpty :=
  hl.head?.isNone.congr fun a => by cases l a <;> rfl
@[ptime] protected theorem PTime.headD (hl : PTime e l) (hx : PTime e x) : PTime e fun a => (l a).headD (x a) :=
  (hl.head?.optionGetD hx).congr fun a => by cases l a <;> rfl
@[ptime] protected theorem PTime.getLast? (hl : PTime e l) : PTime e fun a => (l a).getLast? :=
  hl.reverse.head?.congr fun _ => List.head?_reverse.symm
@[ptime] protected theorem PTime.getLastD (hl : PTime e l) (hx : PTime e x) : PTime e fun a => (l a).getLastD (x a) :=
  (hl.getLast?.optionGetD hx).congr fun _ => List.getLastD_eq_getLast?
@[ptime] theorem PTime.listGet {i : ∀ a, Fin (l a).length} (hl : PTime e l) (hi : PTime e i) :
    PTime e fun a => (l a).get (i a) := PTime.getElem (h := fun a => (i a).2) hl hi.finVal
@[ptime] protected theorem PTime.dropLast (hl : PTime e l) : PTime e fun a => (l a).dropLast :=
  (hl.length.pred.take hl).congr fun _ => List.dropLast_eq_take
@[ptime] protected theorem PTime.eraseIdx (hl : PTime e l) (hn : PTime e n) : PTime e fun a => (l a).eraseIdx (n a) :=
  ((hn.take hl).append (hn.succ.drop hl)).congr fun _ => List.eraseIdx_eq_take_drop_succ ..
@[ptime] theorem PTime.listErase [∀ a, BEq (β a)] [∀ a, LawfulBEq (β a)] (hl : PTime e l) (hx : PTime e x) :
    PTime e fun a => (l a).erase (x a) :=
  (hl.eraseIdx (hx.idxOfBEq hl)).congr fun _ => List.erase_eq_eraseIdx_of_idxOf rfl
@[ptime] protected theorem PTime.mapIdx {f : ∀ a, ℕ → β a → γ a} (hl : PTime e l)
    (hf : PTime (ext (ext e fun _ => ℕ) fun p => β p.1) fun p => f p.1.1 p.1.2 p.2) :
    PTime e fun a => (l a).mapIdx (f a) :=
  PTime.congr (f := fun a => List.ofFn fun i : Fin (l a).length => f a i.1 ((l a)[i.1]'i.2)) (by ptime)
    fun _ => List.ext_getElem (by simp) (by simp)
@[ptime] theorem PTime.listSet (hl : PTime e l) (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => (l a).set (n a) (x a) :=
  PTime.congr (f := fun a => (l a).mapIdx fun i b => if n a = i then x a else b) (by ptime)
    fun _ => List.ext_getElem (by simp) (by simp [List.getElem_set])
@[ptime] protected theorem PTime.zipIdx (hl : PTime e l) (hn : PTime e n) : PTime e fun a => (l a).zipIdx (n a) :=
  PTime.congr (f := fun a => (l a).mapIdx fun i b => (b, n a + i)) (by ptime) fun _ => List.ext_getElem (by simp) (by simp)
@[ptime] protected theorem PTime.zipWith {k : ∀ a, List (γ a)} {f : ∀ a, β a → γ a → δ a} (hl : PTime e l) (hk : PTime e k)
    (hf : PTime (ext e fun a => β a × γ a) fun p => f p.1 p.2.1 p.2.2) :
    PTime e fun a => List.zipWith (f a) (l a) (k a) :=
  ((hl.zip hk).map (f := fun a p => f a p.1 p.2) hf).congr fun _ => List.ext_getElem (by simp) (by simp)
@[ptime] protected theorem PTime.range' {k : α → ℕ} (hm : PTime e m) (hn : PTime e n) (hk : PTime e k) :
    PTime e fun a => List.range' (m a) (n a) (k a) :=
  PTime.congr (f := fun a => (List.range (n a)).map fun i => m a + k a * i) (by ptime)
    fun _ => List.ext_getElem (by simp) (by simp)
@[ptime] protected theorem PTime.findSome? {f : ∀ a, β a → Option (γ a)} (hl : PTime e l)
    (hf : PTime (ext e β) fun p => f p.1 p.2) : PTime e fun a => (l a).findSome? (f a) :=
  (hl.filterMap hf).head?.congr fun _ => List.head?_filterMap.symm
@[ptime] protected theorem PDec.pairwise {r : ∀ a, β a → β a → Prop} (hl : PTime e l)
    (hr : PDec (ext e fun a => β a × β a) fun p => r p.1 p.2.1 p.2.2) : PDec e fun a => (l a).Pairwise (r a) :=
  PDec.congr (p := fun a => ∀ i j : Fin (l a).length, i.1 < j.1 → r a ((l a)[i.1]'i.2) ((l a)[j.1]'j.2)) (by ptime)
    fun _ => List.pairwise_iff_getElem.trans ⟨fun h i j => h i j i.2 j.2, fun h i j hi hj => h ⟨i, hi⟩ ⟨j, hj⟩⟩
@[ptime] protected theorem PDec.nodup (hl : PTime e l) : PDec e fun a => (l a).Nodup :=
  PDec.pairwise (r := fun _ x y => x ≠ y) hl (by ptime)
@[ptime] protected theorem PDec.isPrefix (hl : PTime e l) (hl' : PTime e l') : PDec e fun a => l a <+: l' a :=
  (PDec.eq hl (hl.length.take hl')).congr fun _ => List.prefix_iff_eq_take
@[ptime] theorem PDec.listPerm (hl : PTime e l) (hl' : PTime e l') : PDec e fun a => (l a).Perm (l' a) := by
  classical
  refine PDec.congr (p := fun a => ∀ b ∈ l a ++ l' a, (l a).count b = (l' a).count b) (by ptime) fun a =>
    List.perm_iff_count.trans ⟨fun h b _ => h b, fun h b => ?_⟩
  by_cases hb : b ∈ l a ++ l' a
  · exact h b hb
  · rw [List.mem_append, not_or] at hb
    rw [List.count_eq_zero_of_not_mem hb.1, List.count_eq_zero_of_not_mem hb.2]

/-! ## Loops -/

/-- A right fold is a left fold over the reversed list. -/
@[ptime] protected theorem PTime.foldr {f : ∀ a, β a → γ a → γ a} {z : ∀ a, γ a} (hγ : Bounded e γ) (hl : PTime e l)
    (hz : PTime e z) (hf : PTime (ext (ext e γ) fun p => β p.1) fun p => f p.1.1 p.2 p.1.2) :
    PTime e fun a => (l a).foldr (f a) (z a) :=
  (PTime.foldl (f := fun a y x => f a x y) hγ hl.reverse hz hf).congr fun _ => List.foldl_reverse.symm

/-- The elements with the property `P a` have codes of polynomial size. -/
def SmallIf (e : α → Tree) (P : ∀ a, β a → Prop) : Prop := ∃ b, PBound e b ∧ ∀ a x, P a x → (enc x).size ≤ b a

namespace SmallIf
variable {P Q : ∀ a, β a → Prop} {R : ∀ a, γ a → Prop}

theorem mono (h : SmallIf e P) (imp : ∀ a x, Q a x → P a x) : SmallIf e Q :=
  let ⟨b, hb, le⟩ := h
  ⟨b, hb, fun a x hx => le a x (imp a x hx)⟩
theorem of_bounded (h : Bounded e β) : SmallIf e P :=
  let ⟨b, hb, le⟩ := h
  ⟨b, hb, fun a x _ => le a x⟩
theorem le (hn : PBound e n) : SmallIf e fun a k => k ≤ n a :=
  ⟨_, hn.size_enc_nat, fun a k h => by simp only [size_enc_nat]; omega⟩
theorem mem (hl : PTime e l) : SmallIf e fun a x => x ∈ l a := ⟨_, hl.size, fun _ _ => size_enc_le_of_mem⟩
theorem prod (h : SmallIf e P) (h' : SmallIf e R) : SmallIf e fun a (p : β a × γ a) => P a p.1 ∧ R a p.2 :=
  let ⟨_, hb, le⟩ := h
  let ⟨_, hb', le'⟩ := h'
  ⟨_, (hb.add hb').add (.const 1), fun a x hx => Nat.succ_le_succ (Nat.add_le_add (le a x.1 hx.1) (le' a x.2 hx.2))⟩
theorem list (hn : PBound e n) (h : SmallIf e P) :
    SmallIf e fun a (l : List (β a)) => l.length ≤ n a ∧ ∀ x ∈ l, P a x :=
  let ⟨_, hb, le⟩ := h
  ⟨_, (hn.mul (hb.add (.const 1))).add (.const 1), fun a _ hl =>
    (size_enc_list_le fun x hx => le a x (hl.2 x hx)).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hl.1))⟩
theorem length_le (hn : PBound e n) (h : Bounded e β) : SmallIf e fun a (l : List (β a)) => l.length ≤ n a :=
  (list hn (of_bounded (P := fun _ _ => True) h)).mono fun _ _ h => ⟨h, fun _ _ => trivial⟩
end SmallIf

variable {P : ∀ a, γ a → Prop}

/-- **Recursion on a number**, when the values have a property that makes them small. -/
theorem PTime.recursion {σ : ∀ a, ℕ → γ a} (f : ∀ a, ℕ → γ a → γ a) (h : ∀ a i, σ a (i + 1) = f a i (σ a i))
    (small : SmallIf e P) (inv : ∀ a, ∀ i ≤ n a, P a (σ a i)) (hn : PTime e n) (start : PTime e fun a => σ a 0)
    (hf : PTime (ext (ext e fun _ => ℕ) fun p => γ p.1) fun p => f p.1.1 p.1.2 p.2) : PTime e fun a => σ a (n a) :=
  let ⟨_, hb, le⟩ := small
  .recurrence_of_small (fun a i _ => h a i) hn start hf hb fun a i hi => le a _ (inv a i hi)

/-- **Recursion on a list**, when the values on its suffixes have a property that makes them small. The step is given
the head, the tail and the value on the tail. -/
theorem PTime.listRecursion {σ : ∀ a, List (β a) → γ a} (f : ∀ a, β a → List (β a) → γ a → γ a)
    (h : ∀ a x s, σ a (x :: s) = f a x s (σ a s)) (small : SmallIf e P) (inv : ∀ a s, s <:+ l a → P a (σ a s))
    (hl : PTime e l) (start : PTime e fun a => σ a [])
    (hf : PTime (ext e fun a => β a × List (β a) × γ a) fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) :
    PTime e fun a => σ a (l a) :=
  let ⟨_, hb, le⟩ := small
  (PTime.listRec (σ := fun a s => (s, σ a s)) (f := fun a x r => (x :: r.1, f a x r.1 r.2)) (fun a x s => by rw [h]) hl
    (PTime.nil.pair start) (by ptime) ((hl.size.add hb).add (.const 1)) fun a s hs =>
      Nat.succ_le_succ (Nat.add_le_add (size_enc_le_of_sublist hs.sublist) (le a _ (inv a s hs)))).snd

/-- **A fold with an invariant** that makes the state small. The invariant may mention the number of steps made. -/
theorem PTime.foldl_of_invariant {f : ∀ a, γ a → β a → γ a} {z : ∀ a, γ a} (I : ∀ a, ℕ → γ a → Prop)
    (small : SmallIf e fun a y => ∃ i ≤ (l a).length, I a i y) (start : ∀ a, I a 0 (z a))
    (step : ∀ a i y, ∀ x ∈ l a, I a i y → I a (i + 1) (f a y x)) (hl : PTime e l) (hz : PTime e z)
    (hf : PTime (ext (ext e γ) fun p => β p.1) fun p => f p.1.1 p.1.2 p.2) :
    PTime e fun a => (l a).foldl (f a) (z a) := by
  obtain ⟨b, hb, le⟩ := small
  have run (a) (s : List (β a)) : (∀ x ∈ s, x ∈ l a) → ∀ i y, I a i y → I a (i + s.length) (s.foldl (f a) y) := by
    induction s with
    | nil => exact fun _ _ _ h => h
    | cons x s ih =>
      intro sub i y h
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      exact ih (fun x hx => sub x (List.mem_cons_of_mem _ hx)) _ _ (step a i y x (sub x List.mem_cons_self) h)
  exact .foldl_of_small hl hz hf hb fun a i =>
    le a _ ⟨_, by simp, run a _ (fun _ => List.mem_of_mem_take) 0 _ (start a)⟩

/-- **Iteration**, when the states have a property that makes them small. -/
theorem PTime.iterate_of_invariant {f : ∀ a, γ a → γ a} {z : ∀ a, γ a} (small : SmallIf e P)
    (inv : ∀ a, ∀ i ≤ n a, P a ((f a)^[i] (z a))) (hf : PTime (ext e γ) fun p => f p.1 p.2) (hn : PTime e n)
    (hz : PTime e z) : PTime e fun a => (f a)^[n a] (z a) :=
  let ⟨_, hb, le⟩ := small
  .iterate_of_small hf hn hz hb fun a i hi => le a _ (inv a i hi)

end Complexity
