import NoisyXor.Pads.Summands

/-! # Reading a point as an entry of a matrix

One half of the large set is the address. The parts of the middle set are the blocks. All other coordinates, those of the
small set among them, select the slab. -/

noncomputable section
namespace NoisyXor.Pads.Layout
open Complexity Cryptography Finset

variable {n T : ℕ} (X : Layout n T) {x x' : Str n} {i : Fin n}

theorem middle_of_part {l} (h : i ∈ X.part l x) : i ∈ X.middle := X.part_rule.subset l x h

theorem large_of_half {b} (h : i ∈ X.half b x) : i ∈ X.large := X.half_rule.subset b x h

theorem part_unique {l l'} (h : i ∈ X.part l x) (h' : i ∈ X.part l' x) : l = l' :=
  by_contra fun ne => disjoint_left.1 (X.part_rule.disjoint x l l' ne) h h'

theorem half_unique {b b'} (h : i ∈ X.half b x) (h' : i ∈ X.half b' x) : b = b' :=
  by_contra fun ne => disjoint_left.1 (X.half_rule.disjoint x b b' ne) h h'

theorem not_half_of_part {l b} (h : i ∈ X.part l x) : i ∉ X.half b x :=
  fun h' => disjoint_left.1 X.disjoint (X.middle_of_part h) (X.large_of_half h')

/-- The two points divide the middle and the large set in the same way. -/
def SameDivision (x x' : Str n) : Prop := (∀ l, X.part l x' = X.part l x) ∧ ∀ b, X.half b x' = X.half b x

theorem sameDivision (same : ∀ i ∉ X.middle, i ∉ X.large → x i = x' i) : X.SameDivision x x' :=
  have outside : ∀ i ∈ (X.middle ∪ X.large)ᶜ, x i = x' i := by simpa using same
  ⟨fun l => (X.part_rule.reads l x x' outside).symm, fun b => (X.half_rule.reads b x x' outside).symm⟩

theorem sameDivision_of_part {l} (same : ∀ i ∉ X.part l x, x i = x' i) : X.SameDivision x x' :=
  X.sameDivision fun i h _ => same i fun inside => h (X.middle_of_part inside)

theorem sameDivision_of_half {b} (same : ∀ i ∉ X.half b x, x i = x' i) : X.SameDivision x x' :=
  X.sameDivision fun i _ h => same i fun inside => h (X.large_of_half inside)

theorem indicator_eq_iff {W : Set (Fin n)} : W.indicator x = W.indicator x' ↔ ∀ i ∈ W, x i = x' i :=
  ⟨fun same i hi => by simpa [hi] using congrFun same i, Set.indicator_congr⟩

variable {P : Type} {f : ℕ} (name : P ↪ Fin T) (write : (X.middle → F2) ↪ Str f)

def address (x : Str n) : Str n := Set.indicator (X.half 1 x) x

def block (x : Str n) (p : P) : Str f := write fun i => Set.indicator (X.part (name p) x) x i

def slab (x : Str n) : Str n := Set.indicator {i | i ∉ X.half 1 x ∧ ∀ p, i ∉ X.part (name p) x} x

variable {X}

theorem SameDivision.address_eq (h : X.SameDivision x x') : X.address x = X.address x' ↔ ∀ i ∈ X.half 1 x, x i = x' i := by
  rw [address, address, h.2]
  exact indicator_eq_iff

theorem SameDivision.slab_eq (h : X.SameDivision x x') :
    X.slab name x = X.slab name x' ↔ ∀ i, i ∉ X.half 1 x → (∀ p, i ∉ X.part (name p) x) → x i = x' i := by
  simp [slab, h.1, h.2, indicator_eq_iff]

theorem SameDivision.block_eq (h : X.SameDivision x x') {p : P} :
    X.block name write x p = X.block name write x' p ↔ ∀ i ∈ X.part (name p) x, x i = x' i := by
  rw [block, block, h.1, write.injective.eq_iff]
  refine ⟨fun same i hi => ?_, fun same => funext fun i => ?_⟩
  · simpa [hi] using congrFun same ⟨i, X.middle_of_part hi⟩
  · simp +contextual [Set.indicator_apply, same]

/-- The slab of a point shows its coordinates outside the middle and the large set. -/
theorem slab_apply (middle : i ∉ X.middle) (large : i ∉ X.large) : X.slab name x i = x i :=
  Set.indicator_apply_eq_self.2 fun outside => (outside ⟨mt X.large_of_half large, fun _ => mt X.middle_of_part middle⟩).elim

/-- Different points are different entries. -/
theorem eq_of_same_entry (slabs : X.slab name x = X.slab name x') (blocks : X.block name write x = X.block name write x')
    (addresses : X.address x = X.address x') : x = x' := by
  have h : X.SameDivision x x' := X.sameDivision fun i middle large => by
    rw [← slab_apply name (x := x) middle large, slabs, slab_apply name middle large]
  funext i
  by_contra ne
  exact ne ((h.slab_eq name).1 slabs i (fun hi => ne (h.address_eq.1 addresses i hi))
    fun p hi => ne ((h.block_eq name write).1 (congrFun blocks p) i hi))

/-- A change within one part of the middle set changes only its block. -/
theorem change_part {p : P} (same : ∀ i ∉ X.part (name p) x, x i = x' i) : X.slab name x = X.slab name x' ∧
    X.address x = X.address x' ∧ ∀ p', p' ≠ p → X.block name write x p' = X.block name write x' p' :=
  have h := X.sameDivision_of_part same
  ⟨(h.slab_eq name).2 fun i _ outside => same i (outside p),
    h.address_eq.2 fun i hi => same i fun inside => X.not_half_of_part inside hi,
    fun _ ne => (h.block_eq name write).2 fun i hi => same i fun inside => ne (name.injective (X.part_unique hi inside))⟩

/-- A change within the large set leaves the blocks alone. One half changes only the slab, and the other only the address. -/
theorem change_half {b : Fin 2} (same : ∀ i ∉ X.half b x, x i = x' i) : X.block name write x = X.block name write x' ∧
    (b = 0 → X.address x = X.address x') ∧ (b = 1 → X.slab name x = X.slab name x') :=
  have h := X.sameDivision_of_half same
  ⟨funext fun _ => (h.block_eq name write).2 fun i hi => same i (X.not_half_of_part hi),
    fun zero => h.address_eq.2 fun i hi => same i fun inside => absurd ((X.half_unique hi inside).trans zero) (by decide),
    fun one => (h.slab_eq name).2 fun i outside _ => same i (one ▸ outside)⟩

end NoisyXor.Pads.Layout
