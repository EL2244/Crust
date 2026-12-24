import Toolkit.Background.Programs.Rules
import Toolkit.ModelTests.WordRAM.StraightLine
/-!
# Where a value is stored

Each cell of a value has a fixed address, known when the code is written. That is why pairing and reading at a fixed index
are free. To allow reading at a computed index, an array whose entries are single cells lies at consecutive addresses.
-/
namespace Toolkit.RAM
noncomputable section
open Classical
variable (q : ℕ) {w : ℕ}

/-! ## The word in a cell -/

/-- The number that stands for the content of a cell. A residue modulo `q` stands for itself, and so does a position. -/
def number {X : Type} (x : X) : ℕ :=
  if h : X = ZMod q then (cast h x).val
  else if h : X = Fin (Nat.card X) then (cast h x).val
  else if _ : Finite X then (@Fintype.equivFin X (Fintype.ofFinite X) x).val else 0

@[simp] theorem number_residue (x : ZMod q) : number q x = x.val := dite_eq_left rfl

@[simp] theorem number_position [NeZero q] {n : ℕ} (x : Fin n) : number q x = x.val := by
  have same {m : ℕ} (h : Fin n = Fin m) : (cast h x).val = x.val := by obtain rfl := fin_injective h; rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  unfold number
  split_ifs with residue position
  exacts [same residue, same position, absurd (by simp) position]

theorem number_lt [NeZero q] {X : Type} [h : Finite X] (x : X) : number q x < Nat.card X := by
  by_cases residue : X = ZMod q
  · subst residue
    simpa using ZMod.val_lt x
  · rw [number, dite_eq_right residue]
    split_ifs
    · exact Fin.isLt _
    · rw [@Nat.card_eq_fintype_card X (Fintype.ofFinite X)]
      exact Fin.isLt _

theorem number_injective [NeZero q] {X : Type} [h : Finite X] : Function.Injective (number q (X := X)) := fun x y same => by
  by_cases residue : X = ZMod q
  · subst residue
    exact ZMod.val_injective q (by simpa using same)
  · simp only [number, dite_eq_right residue, dite_eq_left h] at same
    split_ifs at same with position
    exacts [(Equiv.cast position).injective (Fin.ext same), Equiv.injective _ (Fin.ext same)]

/-- A type of two values is numbered by `0` and `1`, in one of the two orders. -/
theorem number_bit [NeZero q] {X : Type} [Finite X] (two : Nat.card X = 2) {bit : X → ℕ} (small : ∀ x, bit x < 2)
    (distinct : Function.Injective bit) (x₀ : X) : ∃ flip, ∀ x, number q x = bit x ^^^ flip := by
  refine ⟨bit x₀ ^^^ number q x₀, fun x => ?_⟩
  have table : ∀ a < 2, ∀ b < 2, ∀ a₀ < 2, ∀ b₀ < 2, (a = a₀ ↔ b = b₀) → a = b ^^^ (b₀ ^^^ a₀) := by decide
  exact table _ (two ▸ number_lt q x) _ (small x) _ (two ▸ number_lt q x₀) _ (small x₀)
    ((number_injective q).eq_iff.trans distinct.eq_iff.symm)

theorem number_bool [NeZero q] : ∃ flip, ∀ x : Bool, number q x = x.toNat ^^^ flip :=
  number_bit q (by simp) Bool.toNat_lt (fun a b => by cases a <;> cases b <;> simp) true

theorem number_zmod_two [NeZero q] : ∃ flip, ∀ x : ZMod 2, number q x = x.val ^^^ flip :=
  number_bit q (by simp) ZMod.val_lt (ZMod.val_injective 2) 0

/-! ## The cells of a value -/

/-- The names of the cells. -/
@[reducible] def Cell : (X : Type) → [Layout X] → Type
  | _, .atom _ => Unit
  | _, @Layout.prod X Y _ _ => Cell X ⊕ Cell Y
  | _, @Layout.array ι X _ _ => ι × Cell X

instance finiteCell (X : Type) [layout : Layout X] : Finite (Cell X) := by
  induction layout with
  | atom X => exact inferInstanceAs (Finite Unit)
  | prod X Y => exact inferInstanceAs (Finite (Cell X ⊕ Cell Y))
  | array ι X => exact inferInstanceAs (Finite (ι × Cell X))

instance (priority := low) (X : Type) [Layout X] : Fintype (Cell X) := Fintype.ofFinite _

theorem card_cell (X : Type) [layout : Layout X] {_ : Fintype (Cell X)} : Fintype.card (Cell X) = cells X := by
  rw [← Nat.card_eq_fintype_card]
  clear ‹Fintype (Cell X)›
  induction layout with
  | atom X => exact Nat.card_unique (α := Unit)
  | prod X Y hX hY => exact (Nat.card_sum (α := Cell X) (β := Cell Y)).trans (congrArg₂ _ hX hY)
  | array ι X hX => exact (Nat.card_prod ι (Cell X)).trans (congrArg _ hX)

/-- The word in each cell of a value. -/
def word : {X : Type} → [Layout X] → X → Cell X → ℕ
  | _, .atom _, x, _ => number q x
  | _, @Layout.prod _ _ _ _, x, j => j.elim (word x.1) (word x.2)
  | _, @Layout.array _ _ _ _, x, j => word (x j.1) j.2

/-- The position of each cell, when the whole value is stored in one block. -/
def offset : {X : Type} → [Layout X] → Cell X → ℕ
  | _, .atom _, _ => 0
  | _, @Layout.prod X Y _ _, j => j.elim (offset (X := X)) fun k => cells X + offset (X := Y) k
  | _, @Layout.array _ X _ _, j => offset (X := X) j.2 + cells X * number q j.1

theorem offset_lt [NeZero q] {X : Type} [layout : Layout X] (j : Cell X) : offset q j < cells X := by
  induction layout with
  | atom X => exact Nat.one_pos
  | prod X Y hX hY =>
    rcases j with j | j
    exacts [(hX j).trans_le (Nat.le_add_right _ _), Nat.add_lt_add_left (hY j) _]
  | array ι X hX =>
    calc offset q j.2 + cells X * number q j.1 < (number q j.1 + 1) * cells X := by linarith [hX j.2]
      _ ≤ Nat.card ι * cells X := Nat.mul_le_mul_right _ (number_lt q j.1)

theorem offset_injective [NeZero q] {X : Type} [layout : Layout X] : Function.Injective (offset q (X := X)) := by
  induction layout with
  | atom X => exact fun _ _ _ => rfl
  | prod X Y hX hY =>
    rintro (j | j) (k | k) same
    · exact congrArg _ (hX same)
    · exact absurd (same ▸ Nat.le_add_right _ _ : cells X ≤ offset q (X := X × Y) (.inl j)) (offset_lt q j).not_ge
    · exact absurd (same ▸ Nat.le_add_right _ _ : cells X ≤ offset q (X := X × Y) (.inl k)) (offset_lt q k).not_ge
    · exact congrArg _ (hY (Nat.add_left_cancel same))
  | array ι X hX =>
    rintro ⟨i, j⟩ ⟨i', j'⟩ (same : offset q j + cells X * number q i = offset q j' + cells X * number q i')
    obtain rfl : j = j' := hX (by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (offset_lt q _)] using congrArg (· % cells X) same)
    rw [number_injective q (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (offset_lt q j)) (Nat.add_left_cancel same))]

/-! ## Addresses -/

/-- The addresses of the cells lie below `top`, and every array of single cells lies at consecutive addresses. -/
def Placed (top : ℕ) : {X : Type} → [Layout X] → (Cell X → ℕ) → Prop
  | _, .atom _, place => place () < top
  | _, @Layout.prod X Y _ _, place => Placed top (X := X) (place ∘ .inl) ∧ Placed top (X := Y) (place ∘ .inr)
  | _, @Layout.array _ X _ _, place => (∀ i, Placed top (X := X) fun j => place (i, j)) ∧
      (cells X = 1 → ∃ base, ∀ i j, place (i, j) = base + number q i)

variable {q} {X : Type} [layout : Layout X] {top top' : ℕ} {place : Cell X → ℕ}

theorem Placed.lt (h : Placed q top place) (j : Cell X) : place j < top := by
  induction layout with
  | atom X => exact h
  | prod X Y hX hY => rcases j with j | j; exacts [hX h.1 j, hY h.2 j]
  | array ι X hX => exact hX (h.1 j.1) j.2

theorem Placed.mono (h : Placed q top place) (le : top ≤ top') : Placed q top' place := by
  induction layout with
  | atom X => exact lt_of_lt_of_le h le
  | prod X Y hX hY => exact ⟨hX h.1, hY h.2⟩
  | array ι X hX => exact ⟨fun i => hX (h.1 i), h.2⟩

/-- A value that is stored in one block is well placed. -/
theorem Placed.block [NeZero q] (base : ℕ) (inBlock : ∀ j, place j = base + offset q j) (below : ∀ j, place j < top) :
    Placed q top place := by
  induction layout generalizing base with
  | atom X => exact below ()
  | prod X Y hX hY =>
    exact ⟨hX base (fun j => inBlock (.inl j)) fun j => below _,
      hY (base + cells X) (fun j => (inBlock (.inr j)).trans (Nat.add_assoc ..).symm) fun j => below _⟩
  | array ι X hX =>
    have at' (i : ι) (j : Cell X) : place (i, j) = base + (offset q j + cells X * number q i) := inBlock (i, j)
    refine ⟨fun i => hX (base + cells X * number q i) (fun j => by rw [at']; omega) fun j => below _,
      fun single => ⟨base, fun i j => ?_⟩⟩
    have := offset_lt q j
    rw [at', single]; omega

variable (q) in
/-- The memory holds the value `x` at the addresses `place`. -/
def Holds (M : Memory w) (place : Cell X → ℕ) (x : X) : Prop := ∀ j, M (.ofNat w (place j)) = .ofNat w (word q x j)

theorem Holds.keep {M M' : Memory w} {x : X} (h : Holds q M place x) (placed : Placed q top place) (agree : Agree top M M') :
    Holds q M' place x := fun j => (agree _ (placed.lt j)).trans (h j)

end
end Toolkit.RAM
