import PlantedXor.Lookup.ByShifts
import PlantedXor.Lookup.Field

/-! # The coefficients of a lookup can be computed in polynomial time -/

noncomputable section
namespace PlantedXor.Lookup
open Complexity Cryptography Filter

set_option synthInstance.maxSize 2048

section
variable {α : Type} {e : α → Tree} {A B G Z ι : α → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)]
  [∀ a, Fintype (B a)] [∀ a, Coded (G a)] [∀ a, Fintype (G a)] [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)] [∀ a, Coded (ι a)]
  [∀ a, Fintype (ι a)] [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)] [∀ a, DecidableEq (G a)] [∀ a, DecidableEq (ι a)]

@[ptime] theorem ptime_onAddress {X : ∀ a, Matrix (G a) (G a) F2} (hA : Listed e A) (hG : Listed e G) (hX : PTime e X) :
    PTime e fun a => onAddress (A a) (X a) := by
  unfold onAddress
  polytime

@[ptime] theorem ptime_extendedTable {extension : ∀ a, G a → G a × G a → F2} {f : ∀ a, G a → Matrix (A a) (B a) F2}
    (hA : Listed e A) (hB : Listed e B) (hext : PTime e extension) (hf : PTime e f) :
    PTime e fun a => extendedTable (extension a) (f a) := by
  have hG := hf.listed
  unfold extendedTable
  polytime

@[ptime] theorem ptime_lookupWith {scale : ∀ a, Z a → G a × G a → G a × G a} {extension : ∀ a, G a → G a × G a → F2}
    {f : ∀ a, G a → Matrix (A a) (B a) F2} {X Y : ∀ a, Matrix (G a) (G a) F2} (hA : Listed e A) (hB : Listed e B)
    (hscale : PTime e scale) (hext : PTime e extension) (hf : PTime e f) (hX : PTime e X) (hY : PTime e Y) :
    PTime e fun a => lookupWith (scale a) (extension a) (f a) (X a) (Y a) := by
  have hG := hf.listed
  have hZ := hscale.listed
  unfold lookupWith
  polytime

@[ptime] theorem ptime_derivative {J : ∀ a, Finset (ι a)} (hι : Listed e ι) (all : Listed e fun a => ι a → F2)
    (hJ : PTime e J) : PTime e fun a => derivative (J a) := by
  unfold derivative bitwise
  polytime

@[ptime] theorem ptime_monomials {k : α → ℕ} (hι : Listed e ι) (all : Listed e fun a => ι a → F2) (hk : PTime e k) :
    PTime e fun a => monomials (ι a) (k a) := by
  have sets : Listed e fun a => Finset (ι a) := hι.finset (all.pbound_card.of_le (by simp))
  unfold monomials
  polytime

@[ptime] theorem ptime_coefficient {scale : ∀ a, Z a → (ι a → F2) × (ι a → F2) → (ι a → F2) × (ι a → F2)}
    {extension : ∀ a, (ι a → F2) → (ι a → F2) × (ι a → F2) → F2} {f : ∀ a, (ι a → F2) → Matrix (A a) (B a) F2} {k : α → ℕ}
    {J : ∀ a, Finset (ι a)} (hA : Listed e A) (hB : Listed e B) (hι : Listed e ι) (hscale : PTime e scale)
    (hext : PTime e extension) (hf : PTime e f) (hk : PTime e k) (hJ : PTime e J) :
    PTime e fun a => coefficient (scale a) (extension a) (f a) (k a) (J a) := by
  have all := hf.listed
  unfold coefficient
  polytime

end

variable {D : ℕ} {α : Type} [Setting D α]

/-- The positions of the bits of an address with `h` digits. -/
abbrev Position (h : ℕ) (a : α) : Type := Fin h × Fin (u a)

theorem card_position (h : ℕ) (a : α) : Nat.card (Position h a) = h * u a := by simp

theorem sized_bits (h : ℕ) : Sized (fun a : α => Position h a → F2) h :=
  .bits ((Listed.const (Fin h)).prod (.fin ptime_u)) (card_position h)

/-- The tables of `exists_selfCorrects`, with an address written as a plain string of bits. -/
theorem exists_selfCorrects_bits (α : Type) [Setting D α] (h : ℕ) :
    ∃ (scale : ∀ a : α, Scalar a → (Position h a → F2) × (Position h a → F2) → (Position h a → F2) × (Position h a → F2))
      (extension : ∀ a : α, (Position h a → F2) → (Position h a → F2) × (Position h a → F2) → F2),
      PTime code scale ∧ PTime code extension ∧ ∀ᶠ a in large α, SelfCorrects (scale a) (extension a) := by
  obtain ⟨scale, extension, hscale, hext, corrects⟩ := exists_selfCorrects α h
  have scalars := (Sized.scalar (α := α)).listed
  have addresses := (sized_bits (α := α) h).listed
  exact ⟨fun a ζ v => (fun k => (scale a ζ (fun i j => v.1 (i, j), fun i j => v.2 (i, j))).1 k.1 k.2,
      fun k => (scale a ζ (fun i j => v.1 (i, j), fun i j => v.2 (i, j))).2 k.1 k.2),
    fun a k v => extension a (fun i j => k (i, j)) (fun i j => v.1 (i, j), fun i j => v.2 (i, j)), by fast, by fast,
    corrects.mono fun _ corrects => corrects.rename (LinearEquiv.curry F2 F2 _ _).toAddEquiv⟩

end PlantedXor.Lookup
