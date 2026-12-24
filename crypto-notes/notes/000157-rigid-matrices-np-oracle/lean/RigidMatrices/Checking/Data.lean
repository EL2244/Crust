import Mathlib

/-!
# Data as tables of words

The verifier reads its input one word at a time, at an address of its choice. Addresses are arbitrary numbers, so an
array of arrays needs no layout: the address of an entry is the pair of its index and an address within the entry.
-/

noncomputable section

namespace RigidMatrices

/-! ## Pairs of numbers as numbers -/

namespace Pairing

export Nat (pair)

/-- The first member of a pair. -/
def left (n : ℕ) : ℕ := n.unpair.1

/-- The second member of a pair. -/
def right (n : ℕ) : ℕ := n.unpair.2

@[simp] theorem left_pair (a b : ℕ) : left (pair a b) = a := congrArg Prod.fst (Nat.unpair_pair a b)

@[simp] theorem right_pair (a b : ℕ) : right (pair a b) = b := congrArg Prod.snd (Nat.unpair_pair a b)

theorem pair_le {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) : pair a b ≤ B * B + B + B := by
  have : pair a b < (B + 1) ^ 2 := (Nat.pair_lt_max_add_one_sq a b).trans_le (by grw [max_le ha hb])
  linarith

end Pairing

open Pairing

/-! ## Tables -/

/-- A type whose elements are stored as tables. `Data.read x k` is the word at the address `k`. -/
class Data (α : Type) : Type where
  read : α → ℕ → ℕ

/-- A table that stands for itself. -/
structure Table where
  get : ℕ → ℕ

variable {α β ι : Type} [Data α] [Data β] [Data ι]

/-- Storing `x` as `φ x` is stored. This gives a structure the table of the tuple of its fields. -/
@[reducible] def Data.comap {δ : Type} (φ : δ → α) : Data δ := ⟨fun x => Data.read (φ x)⟩

/-- The first word of the table. -/
def Data.key (x : α) : ℕ := Data.read x 0

/-- All words in the table of `x` are at most `B`. -/
def Data.Below (B : ℕ) (x : α) : Prop := ∀ k, Data.read x k ≤ B

open Data

/-- A type whose elements fit in one word. These can be compared, and used as indices. -/
class Word (α : Type) [Data α] : Prop where
  read_eq : ∀ (x : α) k, Data.read x k = key x
  key_injective : Function.Injective (key : α → ℕ)

/-- A fixed finite type, whose elements are numbered in some way. -/
class Alphabet (α : Type) : Prop where
  finite : Finite α

instance (priority := low) {K : Type} [Field K] [Finite K] : Alphabet K := ⟨inferInstance⟩

theorem Alphabet.exists_numbering (δ : Type) [Alphabet δ] : ∃ number : δ → ℕ, Function.Injective number :=
  have := Alphabet.finite (α := δ)
  exists_injective_nat δ

instance (priority := low) Alphabet.data {δ : Type} [Alphabet δ] : Data δ :=
  ⟨fun x _ => (Alphabet.exists_numbering δ).choose x⟩

instance : Data Table := ⟨Table.get⟩
instance : Data ℕ := ⟨fun n _ => n⟩
instance : Data (α × β) := ⟨fun x k => pair (Data.read x.1 k) (Data.read x.2 k)⟩
instance {δ : α → Type} [∀ a, Data (δ a)] : Data (Σ a, δ a) := ⟨fun x k => pair (Data.read x.1 k) (Data.read x.2 k)⟩
instance : Data (α ⊕ β) := ⟨fun x k => x.elim (fun a => pair 0 (Data.read a k)) fun b => pair 1 (Data.read b k)⟩
instance {p : α → Prop} : Data (Subtype p) := .comap Subtype.val
instance : Data Bool := .comap Bool.toNat
instance {n : ℕ} : Data (Fin n) := .comap Fin.val
instance {n : ℕ} : Data (BitVec n) := .comap BitVec.toNat
instance : Data ℤ := .comap fun z : ℤ => (z.toNat, (-z).toNat)

open Classical in
instance Data.pi {δ : ι → Type} [∀ i, Data (δ i)] : Data (∀ i, δ i) :=
  ⟨fun f k => if h : ∃ i : ι, key i = left k then Data.read (f h.choose) (right k) else 0⟩

instance : Data (Matrix ι α β) := Data.pi (δ := fun _ : ι => α → β)

@[simp] theorem read_table (t : Table) : Data.read t = t.get := rfl
@[simp] theorem read_nat (n k : ℕ) : Data.read n k = n := rfl
theorem read_prod (x : α × β) : Data.read x = fun k => pair (Data.read x.1 k) (Data.read x.2 k) := rfl

theorem read_pi [Word ι] {δ : ι → Type} [∀ i, Data (δ i)] (f : ∀ i, δ i) {i : ι} {k : ℕ} (h : key i = left k) :
    Data.read f k = Data.read (f i) (right k) := by
  have valid : ∃ i : ι, key i = left k := ⟨i, h⟩
  have same : valid.choose = i := Word.key_injective (valid.choose_spec.trans h.symm)
  exact (dite_eq_left valid).trans (by rw [same])

theorem read_pi_of_invalid {δ : ι → Type} [∀ i, Data (δ i)] (f : ∀ i, δ i) {k : ℕ} (h : ¬ ∃ i : ι, key i = left k) :
    Data.read f k = 0 := dite_eq_right h

theorem Word.comap [Word α] {δ : Type} {φ : δ → α} (h : Function.Injective φ) : @Word δ (.comap φ) :=
  @Word.mk δ (.comap φ) (fun x => Word.read_eq (φ x)) fun _ _ same => h (Word.key_injective (α := α) same)

instance (priority := low) {δ : Type} [Alphabet δ] : Word δ :=
  ⟨fun _ _ => rfl, (Alphabet.exists_numbering δ).choose_spec⟩
instance : Word ℕ := ⟨fun _ _ => rfl, fun _ _ h => h⟩

instance [Word α] [Word β] : Word (α × β) where
  read_eq x k := congrArg₂ pair (Word.read_eq x.1 k) (Word.read_eq x.2 k)
  key_injective _ _ h :=
    Prod.ext (Word.key_injective (Nat.pair_eq_pair.1 h).1) (Word.key_injective (Nat.pair_eq_pair.1 h).2)

instance [Word α] [Word β] : Word (α ⊕ β) where
  read_eq
    | .inl a, k => congrArg (pair 0) (Word.read_eq a k)
    | .inr b, k => congrArg (pair 1) (Word.read_eq b k)
  key_injective
    | .inl _, .inl _, h => congrArg _ (Word.key_injective (Nat.pair_eq_pair.1 h).2)
    | .inr _, .inr _, h => congrArg _ (Word.key_injective (Nat.pair_eq_pair.1 h).2)
    | .inl _, .inr _, h | .inr _, .inl _, h => absurd (Nat.pair_eq_pair.1 h).1 (by decide)

instance : Word Bool := .comap fun a b => by cases a <;> cases b <;> simp
instance {n : ℕ} : Word (Fin n) := .comap Fin.val_injective
instance {n : ℕ} : Word (BitVec n) := .comap fun _ _ => BitVec.eq_of_toNat_eq
instance : Word ℤ := .comap fun a b h => by simp only [Prod.mk.injEq] at h; omega

/-! ## Contexts -/

/-- A type of inputs. Each input says how large the matrices are: their order is `N = 2 ^ logOrder γ`. The smallest
context is `ℕ`, which holds only that number. Further data are added by `Σ`, and promises by subtypes. -/
class Context (Γ : Type) : Type extends Data Γ where
  logOrder : Γ → ℕ

export Context (logOrder)

attribute [instance 200] Context.toData

variable {Γ : Type} [Context Γ]

instance Context.nat : Context ℕ where logOrder ν := ν
instance Context.sigma {D : Γ → Type} [∀ γ, Data (D γ)] : Context (Σ γ, D γ) where logOrder x := logOrder x.1
instance Context.prod : Context (Γ × α) where logOrder x := logOrder x.1
instance Context.subtype {p : Γ → Prop} : Context (Subtype p) where logOrder x := logOrder x.1

/-- A structure is a context if the tuple `φ x` of its fields is one. -/
@[reducible] def Context.comap {Δ : Type} (φ : Δ → Γ) : Context Δ where
  toData := .comap φ
  logOrder x := logOrder (φ x)

@[simp] theorem logOrder_nat (ν : ℕ) : logOrder ν = ν := rfl
@[simp] theorem logOrder_sigma {D : Γ → Type} [∀ γ, Data (D γ)] (x : Σ γ, D γ) : logOrder x = logOrder x.1 := rfl
@[simp] theorem logOrder_prod (x : Γ × α) : logOrder x = logOrder x.1 := rfl
@[simp] theorem logOrder_subtype {p : Γ → Prop} (x : Subtype p) : logOrder x = logOrder x.1 := rfl

end RigidMatrices
