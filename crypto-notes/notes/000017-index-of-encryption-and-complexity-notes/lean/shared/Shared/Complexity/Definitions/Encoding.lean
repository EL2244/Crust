import Mathlib

/-!
# Data as bit strings

Data are written as nested pairs, that is, as binary trees, and a tree is written out in preorder.

**Numbers are written in unary** (`ℕ`, `ℤ`, `Fin n`, `ZMod n`), as suits a dimension, an index or a security
parameter. A number that is to be written in binary has the type `Binary ℕ`, `Binary ℤ`, and so on. A finite set is
written as the list of its members, and a function on a finite type as its table.
-/

noncomputable section

namespace Complexity

/-- Binary trees without labels. -/
inductive Tree : Type
  | nil
  | node (l r : Tree)
deriving DecidableEq

namespace Tree

/-- The bit string that a tree gives when it is read in preorder. -/
def word : Tree → List Bool
  | .nil => [false]
  | .node l r => true :: (l.word ++ r.word)

/-- The tree that carries the members of a list along its right spine. -/
def ofList : List Tree → Tree
  | [] => nil
  | a :: l => node a (ofList l)

/-- The tree that codes a truth value. -/
def ofBool (b : Bool) : Tree := if b then node nil nil else nil

/-- No word of a tree is a proper prefix of another. -/
theorem word_append_inj {x y : Tree} {u v : List Bool} (h : x.word ++ u = y.word ++ v) : x = y ∧ u = v := by
  induction x generalizing y u v with
  | nil => cases y <;> simp_all [word]
  | node l r hl hr =>
    cases y with
    | nil => simp [word] at h
    | node l' r' =>
      simp only [word, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h'⟩ := hl h
      obtain ⟨rfl, h''⟩ := hr h'
      exact ⟨rfl, h''⟩

theorem word_injective : Function.Injective word := fun _ _ h =>
  (word_append_inj (u := []) (v := []) (by simpa using h)).1

theorem ofBool_injective : Function.Injective ofBool := by
  rintro (_ | _) (_ | _) h <;> simp_all [ofBool]

theorem ofList_injective : Function.Injective ofList := by
  intro l l' h
  induction l generalizing l' with
  | nil => cases l' <;> simp_all [ofList]
  | cons a l ih =>
    cases l' with
    | nil => simp [ofList] at h
    | cons b l' =>
      obtain ⟨rfl, h'⟩ := node.inj h
      rw [ih h']

/-- Trees are ordered by comparing their words lexicographically. -/
instance : LinearOrder Tree := LinearOrder.lift' word word_injective

end Tree

/-- A type whose elements are written as trees. The class asks only that different elements have different trees, so
an instance is part of what a statement says. -/
class Coded (β : Type) : Type where
  enc : β → Tree
  enc_injective : Function.Injective enc

export Coded (enc enc_injective)

variable {β γ : Type} [Coded β] [Coded γ]

/-- The bit string that stands for `b`. -/
def encode (b : β) : List Bool := (enc b).word

/-- The length of that string. It is at least 1. -/
def codeLength (b : β) : ℕ := (encode b).length

/-- Writing `x` as `φ x` is written. This gives a structure the code of the tuple of its fields. -/
@[reducible] def Coded.comap {δ : Type} (φ : δ → β) (h : Function.Injective φ) : Coded δ :=
  ⟨fun x => enc (φ x), enc_injective.comp h⟩

/-! ## Bits, lists, pairs and alternatives -/

instance : Coded Tree := ⟨id, Function.injective_id⟩
instance : Coded Unit := ⟨fun _ => .nil, fun _ _ _ => rfl⟩
instance : Coded Empty := ⟨fun x => x.elim, fun x => x.elim⟩
instance : Coded Bool := ⟨Tree.ofBool, Tree.ofBool_injective⟩
instance : Coded (List β) :=
  ⟨fun l => .ofList (l.map enc), Tree.ofList_injective.comp (List.map_injective_iff.2 enc_injective)⟩
/-- An element of a subtype is written as it stands. As the type of an input, a subtype is a promise. -/
instance {p : β → Prop} : Coded (Subtype p) := .comap Subtype.val Subtype.val_injective
instance : Coded (β × γ) :=
  ⟨fun p => .node (enc p.1) (enc p.2), fun _ _ h =>
    Prod.ext (enc_injective (Tree.node.inj h).1) (enc_injective (Tree.node.inj h).2)⟩
instance {δ : β → Type} [∀ b, Coded (δ b)] : Coded (Σ b, δ b) :=
  ⟨fun p => .node (enc p.1) (enc p.2), by
    rintro ⟨b, x⟩ ⟨c, y⟩ h
    obtain rfl : b = c := enc_injective (Tree.node.inj h).1
    obtain rfl : x = y := enc_injective (Tree.node.inj h).2
    rfl⟩
instance : Coded (Option β) :=
  ⟨fun p => p.elim .nil fun b => .node (enc b) .nil, by
    rintro (_ | _) (_ | _) h <;> simp_all [enc_injective.eq_iff]⟩
instance : Coded (β ⊕ γ) :=
  ⟨Sum.elim (fun b => .node .nil (enc b)) fun c => .node (.node .nil .nil) (enc c), by
    rintro (_ | _) (_ | _) h <;> simp_all [enc_injective.eq_iff]⟩

/-! ## Numbers in unary -/

instance : Coded ℕ :=
  ⟨fun n => .ofList (List.replicate n .nil), fun _ _ h => by simpa using congrArg List.length (Tree.ofList_injective h)⟩
instance {n : ℕ} : Coded (Fin n) := .comap Fin.val Fin.val_injective
instance {n : ℕ} [NeZero n] : Coded (ZMod n) := .comap ZMod.val (ZMod.val_injective n)
instance : Coded ℤ := .comap (fun z : ℤ => (z.toNat, (-z).toNat)) fun _ _ h => by
  simp only [Prod.mk.injEq] at h
  omega

/-! ## Numbers in binary -/

/-- A number that is to be written in binary. -/
@[ext] structure Binary (α : Type) : Type where
  val : α
deriving DecidableEq

/-- A natural number is the list of its binary digits, lowest first. -/
instance : Coded (Binary ℕ) := .comap (fun n : Binary ℕ => (List.range (n.val.log2 + 1)).map n.val.testBit) <| by
  have digit (n i : ℕ) : (((List.range (n.log2 + 1)).map n.testBit)[i]?).getD false = n.testBit i := by
    by_cases h : i < n.log2 + 1
    · simp [h]
    · rw [List.getElem?_eq_none (by simpa using h), Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt h)))]
      rfl
  exact fun m n h => Binary.ext <| Nat.eq_of_testBit_eq fun i =>
    (digit _ i).symm.trans ((congrArg (fun l => l[i]?.getD false) h).trans (digit _ i))
instance {n : ℕ} : Coded (Binary (Fin n)) :=
  .comap (fun x : Binary (Fin n) => Binary.mk x.val.val) fun _ _ h => Binary.ext (Fin.ext (Binary.mk.inj h))
instance {n : ℕ} [NeZero n] : Coded (Binary (ZMod n)) :=
  .comap (fun x : Binary (ZMod n) => Binary.mk x.val.val) fun _ _ h =>
    Binary.ext (ZMod.val_injective n (Binary.mk.inj h))
/-- An integer is its sign and its absolute value. -/
instance : Coded (Binary ℤ) := .comap (fun z : Binary ℤ => (decide (z.val < 0), Binary.mk z.val.natAbs)) fun _ _ h => by
  simp only [Prod.mk.injEq, decide_eq_decide, Binary.mk.injEq] at h
  exact Binary.ext (by omega)
/-- A rational number is its numerator and its denominator, in lowest terms. -/
instance : Coded (Binary ℚ) := .comap (fun q : Binary ℚ => (Binary.mk q.val.num, Binary.mk q.val.den)) fun _ _ h => by
  simp only [Prod.mk.injEq, Binary.mk.injEq] at h
  exact Binary.ext (Rat.ext h.1 h.2)

/-! ## Finite sets and tables -/

/-- The linear order that compares elements by their codes. -/
@[reducible] def codeOrder (β : Type) [Coded β] : LinearOrder β := LinearOrder.lift' enc enc_injective

/-- The list of members of a finite set, sorted by code. -/
def sorted (s : Finset β) : List β := letI := codeOrder β; s.sort (· ≤ ·)

/-- The list of all elements of a finite type, sorted by code. -/
def allOf (β : Type) [Finite β] [Coded β] : List β := sorted (@Finset.univ β (Fintype.ofFinite β))

@[simp] theorem mem_sorted {s : Finset β} {b : β} : b ∈ sorted s ↔ b ∈ s := by simp [sorted]
@[simp] theorem mem_allOf [Finite β] (b : β) : b ∈ allOf β := by simp [allOf]

instance : Coded (Finset β) := .comap sorted fun s t h => Finset.ext fun b => by
  rw [← mem_sorted, h, mem_sorted]
/-- A function on a finite type is the list of the pairs `(i, f i)`. So a string `Fin n → Bool` takes about `n ^ 2` bits,
and a function of `n` bits more than `2 ^ n`. -/
instance {ι : Type} [Finite ι] [Coded ι] {δ : ι → Type} [∀ i, Coded (δ i)] : Coded (∀ i, δ i) :=
  .comap (fun f => (allOf ι).map fun i => (⟨i, f i⟩ : Σ i, δ i)) fun _ _ h => funext fun i =>
    eq_of_heq (Sigma.mk.inj (List.map_inj_left.1 h i (mem_allOf i))).2
instance {ι κ : Type} [Finite ι] [Coded ι] [Finite κ] [Coded κ] : Coded (Matrix ι κ β) :=
  inferInstanceAs (Coded (ι → κ → β))
instance [Finite β] : Coded (β ≃ γ) := .comap (fun σ : β ≃ γ => (σ : β → γ)) DFunLike.coe_injective

end Complexity
