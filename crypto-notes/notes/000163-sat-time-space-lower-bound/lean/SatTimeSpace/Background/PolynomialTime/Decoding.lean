import SatTimeSpace.Background.PolynomialTime.SmallNumbers
import SatTimeSpace.Background.Rows
/-!
# Coding, decoding and comparing short data

Numbers, pairs and lists are read back from their codes in polynomial time, and a code is turned into
a bit string and back. Data are measured and compared through these strings.
-/
namespace SatTimeSpace
open scoped BinaryTree

variable {α β : Type} [Enc α] [Enc β]

/-! ## The types of short data -/

/-- The list of trees that a tree is the code of. -/
def items : Tree → List Tree
  | .nil => []
  | .node _ a b => a :: items b

theorem items_enc (l : List α) : items (enc l) = l.map enc := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (enc a :: ·) ih

theorem sz_list_eq (each : ∀ a : α, sz a = (enc a).numNodes) (l : List α) : sz l = (enc l).numNodes := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sz_cons, ih, each]; rfl

@[pt] protected theorem PolyTime.items {t : α → Tree} (ht : PolyTime t) :
    PolyTime fun x => items (t x) := by
  have code (t : Tree) : enc (items t) = t := by
    induction t with
    | nil => rfl
    | node _ a b _ ih => exact congrArg (a △ ·) ih
  exact ht.of_enc (fun _ => code _) <| ht.poly.of_le fun x => by
    rw [sz_list_eq fun _ => rfl, code]; exact le_rfl

@[pt] theorem PolyTime.dec [Data β] {t : α → Tree} (ht : PolyTime t) :
    PolyTime fun x => (Data.dec (t x) : β) :=
  Data.dec_pt.comp ht

instance : Data Tree := ⟨fun _ => rfl, fun t => t, fun _ => rfl, PolyTime.id⟩

instance : Data Bool where
  sz_eq := by decide
  dec t := !decide (t = .nil)
  dec_enc := by decide
  dec_pt := by pt

instance [Data α] [Data β] : Data (α × β) where
  sz_eq := fun (a, b) => by rw [sz_pair, Data.sz_eq, Data.sz_eq]; rfl
  dec t := (Data.dec t.left, Data.dec t.right)
  dec_enc p := Prod.ext (Data.dec_enc p.1) (Data.dec_enc p.2)
  dec_pt := by pt

instance [Data α] : Data (List α) where
  sz_eq := sz_list_eq Data.sz_eq
  dec t := (items t).map fun u => Data.dec u
  dec_enc l := by simp [items_enc, Function.comp_def, Data.dec_enc]
  dec_pt := by pt

instance : Data ℕ where
  sz_eq n := Data.sz_eq n.bits
  dec t := ofBits (Data.dec t)
  dec_enc n := (congrArg ofBits (Data.dec_enc n.bits)).trans (ofBits_bits n)
  dec_pt := by pt

instance : Data Unary where
  sz_eq u := by
    obtain ⟨n⟩ := u
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· + 1) (ih.trans (Nat.zero_add _).symm)
  dec t := ⟨(items t).length⟩
  dec_enc u := by
    show Unary.mk (items (enc (List.replicate u.val ()))).length = u
    rw [items_enc, List.length_map, List.length_replicate]
  dec_pt := by pt

/-! ## Trees as bit strings -/

/-- A tree is serialized with a stack. Take the tree at the top, write its first bit, and put its
halves on the stack. -/
def writeStep (z : List Tree × List Bool) : List Tree × List Bool :=
  if z.1.headD .nil = .nil then (z.1.tail, z.2 ++ [false])
  else ((z.1.headD .nil).left :: (z.1.headD .nil).right :: z.1.tail, z.2 ++ [true])

/-- After `k` steps, `k` bits are written, and the stack holds the trees that remain. -/
theorem writeStep_invariant (t : Tree) (k : ℕ) (hk : k ≤ (serialize t).length) :
    ∃ stack written, writeStep^[k] ([t], []) = (stack, written) ∧ written.length = k ∧
      serialize t = written ++ stack.flatMap serialize := by
  induction k with
  | zero => exact ⟨_, _, rfl, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨stack, written, now, rfl, whole⟩ := ih (by omega)
    rw [whole] at hk ⊢
    rw [Function.iterate_succ_apply', now]
    rcases stack with _ | ⟨_ | _, stack⟩
    · simp at hk
    · exact ⟨_, _, ite_eq_left rfl, by simp, by simp [serialize]⟩
    · exact ⟨_, _, ite_eq_right nofun, by simp, by simp [serialize]⟩

@[pt] protected theorem PolyTime.serialize {t : α → Tree} (ht : PolyTime t) :
    PolyTime fun x => serialize (t x) := by
  have length : Poly fun x => (serialize (t x)).length :=
    (((Poly.const (c := 2)).mul ht.poly).add (Poly.const (c := 1))).of_le
      fun x => (length_serialize (t x)).le
  have sz_stack (stack : List Tree) : sz stack ≤ (stack.flatMap serialize).length := by
    induction stack with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [sz_cons, List.flatMap_cons, List.length_append, length_serialize,
        show sz a = a.numNodes from rfl]
      omega
  have ends (t : Tree) : writeStep^[(serialize t).length] ([t], []) = ([], serialize t) := by
    obtain ⟨stack, written, now, all, whole⟩ := writeStep_invariant t _ le_rfl
    rw [whole, List.length_append] at all
    obtain rfl : stack = [] :=
      List.eq_nil_of_length_eq_zero (by have := sz_stack stack; have := length_le_sz stack; omega)
    rw [now, whole, List.flatMap_nil, List.append_nil]
  suffices loop : PolyTime fun x => writeStep^[(serialize (t x)).length] ([t x], []) from
    loop.snd.congr fun x => by rw [ends]
  refine while_loop (f := fun _ => writeStep) (c := fun _ z => !z.1.isEmpty)
    (B := fun x => 2 * (serialize (t x)).length + 1) (by unfold writeStep; pt) (by pt) (by pt) length
    ((Poly.const.mul length).add Poly.const) (fun x k hk => ?_) (fun x k hk => ?_)
    fun x => by rw [ends]; rfl
  · obtain ⟨stack, written, now, -, whole⟩ := writeStep_invariant (t x) k hk
    have := sz_stack stack
    have := sz_bools written
    rw [now, whole, sz_pair, List.length_append]; omega
  · obtain ⟨stack, written, now, rfl, whole⟩ := writeStep_invariant (t x) k (le_of_lt hk)
    rw [now]
    cases stack
    · simp [whole] at hk
    · rfl

@[pt] protected theorem PolyTime.parse {l : α → List Bool} (hl : PolyTime l) :
    PolyTime fun x => parse (l x) := by
  refine headD (foldr_grow (f := fun _ => parseStep) (by unfold parseStep; pt) const hl
    (Poly.const (c := 2)) fun _ b stack => ?_) const
  have sz_tree (t : Tree) : sz t = t.numNodes := rfl
  cases b <;> rcases stack with _ | ⟨_, _ | _⟩ <;>
    simp [parseStep, sz_cons, sz_nil, sz_tree] <;> omega

/-! ## Sizes and comparisons -/

variable [Data β] {a b : α → β}

@[pt] protected theorem PolyTime.enc (ha : PolyTime a) : PolyTime fun x => enc (a x) :=
  ha.of_enc (fun _ => rfl) (ha.poly.of_le fun _ => le_of_eq (Data.sz_eq _).symm)

@[pt] protected theorem Small.sz (ha : PolyTime a) : Small fun x => sz (a x) :=
  Small.congr (n := fun x => (serialize (enc (a x))).length / 2) (by pt) fun x => by
    rw [length_serialize, Data.sz_eq]; omega

@[pt] protected theorem Small.lg (ha : PolyTime a) : Small fun x => lg (a x) := by unfold lg; pt

@[pt] theorem PolyPred.eq (ha : PolyTime a) (hb : PolyTime b) : PolyPred fun x => a x = b x := by
  refine PolyPred.congr (p := fun x => (serialize (enc (a x))).length = (serialize (enc (b x))).length ∧
    ∀ i < (serialize (enc (a x))).length,
      ((serialize (enc (a x))).getD i false).toNat = ((serialize (enc (b x))).getD i false).toNat) (by pt)
    fun x => ⟨fun same => by simp [same], fun ⟨length, agree⟩ => ?_⟩
  have strings : serialize (enc (a x)) = serialize (enc (b x)) := List.ext_getElem length fun i left right =>
    (by decide : ∀ p q : Bool, p.toNat = q.toNat → p = q) _ _ (by simpa [left, right] using agree i left)
  rw [← Data.dec_enc (a x), ← parse_serialize (enc (a x)) [], strings, parse_serialize, Data.dec_enc]

@[pt] theorem PolyPred.ne (ha : PolyTime a) (hb : PolyTime b) : PolyPred fun x => a x ≠ b x :=
  (eq ha hb).not

@[pt] theorem PolyPred.mem {l : α → List β} (ha : PolyTime a) (hl : PolyTime l) :
    PolyPred fun x => a x ∈ l x :=
  (exists_mem (p := fun x y => a x = y) (by pt) hl).congr fun x => by simp

end SatTimeSpace
