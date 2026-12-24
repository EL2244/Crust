import Foundations.PolyTime.Calculus.Order

/-! Canonical tree codes for data, and the notion of polynomial time for families of values, of predicates
and of index types. A number is written in unary, a finite set as the list of its members ordered by their
codes, and a function as the list of its graph. -/

noncomputable section

namespace Pke.Unif

universe u v

theorem Tree.ofBool_injective : Function.Injective Tree.ofBool := by
  rintro (_ | _) (_ | _) h <;> simp_all [Tree.ofBool]

theorem Tree.ofList_injective : Function.Injective Tree.ofList := by
  intro l l' h
  induction l generalizing l' with
  | nil => cases l' <;> simp_all [Tree.ofList]
  | cons a l ih =>
    cases l' with
    | nil => simp [Tree.ofList] at h
    | cons b l' =>
      obtain ⟨rfl, h'⟩ := Tree.node.inj h
      rw [ih h']

/-- An injective encoding of a type into trees. -/
class Coded (β : Type) : Type where
  enc : β → Tree
  enc_injective : Function.Injective enc

export Coded (enc enc_injective)

section Instances
variable {β γ : Type} [Coded β] [Coded γ]

/-- The code obtained by composing an injection with the code of its target. -/
@[reducible] def Coded.comap {δ : Type} (φ : δ → β) (h : Function.Injective φ) : Coded δ :=
  ⟨fun x => enc (φ x), enc_injective.comp h⟩

instance : Coded Tree := ⟨id, Function.injective_id⟩
instance : Coded Unit := ⟨fun _ => .nil, fun _ _ _ => rfl⟩
instance : Coded Empty := ⟨fun x => x.elim, fun x => x.elim⟩
instance : Coded Bool := ⟨Tree.ofBool, Tree.ofBool_injective⟩
instance : Coded (List β) :=
  ⟨fun l => .ofList (l.map enc), Tree.ofList_injective.comp (List.map_injective_iff.2 enc_injective)⟩
instance : Coded ℕ :=
  ⟨fun n => .ofList (List.replicate n .nil), Tree.ofList_injective.comp (List.replicate_left_injective _)⟩
instance {n : ℕ} : Coded (Fin n) := .comap Fin.val Fin.val_injective
instance {n : ℕ} [NeZero n] : Coded (ZMod n) := .comap ZMod.val (ZMod.val_injective n)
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
instance : Coded ℤ := .comap (fun z : ℤ => (z.toNat, (-z).toNat)) fun _ _ h => by
  simp only [Prod.mk.injEq] at h
  omega

/-- The linear order that compares elements by their codes. -/
@[reducible] def codeOrder (β : Type) [Coded β] : LinearOrder β := LinearOrder.lift' enc enc_injective

/-- The list of members of a finite set, sorted by code. -/
def sorted (s : Finset β) : List β := letI := codeOrder β; s.sort (· ≤ ·)

/-- The list of all elements of a finite type, sorted by code. -/
noncomputable def allOf (β : Type) [Finite β] [Coded β] : List β := sorted (@Finset.univ β (Fintype.ofFinite β))

@[simp] theorem mem_sorted {s : Finset β} {b : β} : b ∈ sorted s ↔ b ∈ s := by simp [sorted]
theorem nodup_sorted (s : Finset β) : (sorted s).Nodup := by simp [sorted]
@[simp] theorem length_sorted (s : Finset β) : (sorted s).length = s.card := by simp [sorted]
@[simp] theorem toFinset_sorted [DecidableEq β] (s : Finset β) : (sorted s).toFinset = s := by ext; simp
@[simp] theorem mem_allOf [Finite β] (b : β) : b ∈ allOf β := by simp [allOf]
theorem allOf_eq [Fintype β] : allOf β = sorted Finset.univ := by
  unfold allOf
  congr!
theorem nodup_allOf [Finite β] : (allOf β).Nodup := nodup_sorted _
@[simp] theorem length_allOf [Finite β] : (allOf β).length = Nat.card β := by
  have := Fintype.ofFinite β
  rw [allOf_eq, length_sorted, Finset.card_univ, Nat.card_eq_fintype_card]
@[to_additive] theorem prod_map_sorted {M : Type} [CommMonoid M] (s : Finset β) (f : β → M) :
    ((sorted s).map f).prod = ∏ x ∈ s, f x := by
  classical
  rw [← List.prod_toFinset f (nodup_sorted s), toFinset_sorted]
/-- The codes increase along the sorted list. -/
theorem pairwise_sorted (s : Finset β) : (sorted s).Pairwise fun x y => enc x ≤ enc y :=
  letI := codeOrder β
  s.pairwise_sort (· ≤ ·)

/-- A code for an arbitrary finite type. -/
@[reducible] noncomputable def Coded.ofFinite (β : Type) [Finite β] : Coded β :=
  .comap (Finite.equivFin β) (Finite.equivFin β).injective

instance : Coded (Finset β) := .comap sorted fun s t h => Finset.ext fun b => by
  rw [← mem_sorted, h, mem_sorted]
noncomputable instance {ι : Type} [Finite ι] [Coded ι] {δ : ι → Type} [∀ i, Coded (δ i)] : Coded (∀ i, δ i) :=
  .comap (fun f => (allOf ι).map fun i => (⟨i, f i⟩ : Σ i, δ i)) fun _ _ h => funext fun i =>
    eq_of_heq (Sigma.mk.inj (List.map_inj_left.1 h i (mem_allOf i))).2
noncomputable instance {ι κ : Type} [Finite ι] [Coded ι] [Finite κ] [Coded κ] : Coded (Matrix ι κ β) :=
  inferInstanceAs (Coded (ι → κ → β))
end Instances

variable {α : Type u}

/-- Given the code `e a`, the value `f a` is computable in polynomial time. -/
def PTime (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, β a) : Prop := PTree e fun a => enc (f a)

open Classical in
/-- Polynomial-time decidability of a predicate. -/
def PDec (e : α → Tree) (p : α → Prop) : Prop := PTime e fun a => decide (p a)

/-- The list of all elements of each finite type is computable in polynomial time. -/
def Listed (e : α → Tree) (ι : α → Type) [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] : Prop := PTime e fun a => allOf (ι a)

/-- The codes of the values are polynomial in size; the code of the parameters is not required to determine
the values. -/
abbrev PSize (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, β a) : Prop :=
  PBound e fun a => (enc (f a)).size

/-- A polynomial bound holds for the code size of every element of the types. -/
def Bounded (e : α → Tree) (β : α → Type) [∀ a, Coded (β a)] : Prop :=
  ∃ b, PBound e b ∧ ∀ a (x : β a), (enc x).size ≤ b a

/-- The code of the parameters with one more variable adjoined. -/
def ext (e : α → Tree) (ι : α → Type) [∀ a, Coded (ι a)] : (Σ a, ι a) → Tree := fun p => .node (e p.1) (enc p.2)

/-- The code on those parameters that satisfy a condition. -/
def sub (e : α → Tree) (c : α → Prop) : {a // c a} → Tree := fun p => e p.1

end Pke.Unif
