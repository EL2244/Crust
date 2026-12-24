import QuantumEvenMansour.Basic.Compression

/-! # The blocks at a point

Fix a point `x`. A database in which `x` is unrecorded forms a *block* together with its extensions by an entry at `x`.
The blocks partition the databases, and compression at `x` acts on each block separately. -/

noncomputable section
namespace QuantumEvenMansour.Blocks
open Finset
open Fintype (card)
variable {ρ X : Type}

/-! ## One round -/

section OneRound
variable {x : Bool × X} {I J : Table X} {y : X}

theorem side_entry (x : Bool × X) (y : X) : side x.1 (entry x y) = x.2 := by
  obtain ⟨_ | _, x⟩ := x <;> rfl

theorem entry_injective (x : Bool × X) : Function.Injective (entry x) := by
  obtain ⟨_ | _, x⟩ := x <;> intro y y' h <;> simpa [entry] using h

/-- Disjoint entries are determined by either of their points. -/
theorem eq_of_side (h : IsMatching I) (b : Bool) {e e' : X × X} (he : e ∈ I) (he' : e' ∈ I)
    (same : side b e = side b e') : e = e' := by
  cases b
  · exact Prod.ext same ((h e he e' he').1 same)
  · exact Prod.ext ((h e he e' he').2 same) same

variable [DecidableEq X]

theorem forget_eq_self (fresh : ¬Recorded J x) : forget x J = J :=
  filter_true_of_mem fun e he h => fresh (recorded_iff.2 ⟨e, he, h⟩)

theorem forget_insert (fresh : ¬Recorded J x) : forget x (insert (entry x y) J) = J := by
  rw [forget, filter_insert, ite_eq_right (by simp [side_entry])]
  exact forget_eq_self fresh

theorem not_recorded_forget : ¬Recorded (forget x I) x :=
  fun ⟨y, hy⟩ => (mem_filter.1 hy).2 (side_entry x y)

theorem insert_forget (h : IsMatching I) (hy : entry x y ∈ I) : insert (entry x y) (forget x I) = I := by
  refine Subset.antisymm (insert_subset hy (filter_subset _ _)) fun e he => ?_
  by_cases at_x : side x.1 e = x.2
  · exact mem_insert.2 (.inl (eq_of_side h x.1 he hy (at_x.trans (side_entry x y).symm)))
  · exact mem_insert_of_mem (mem_filter.2 ⟨he, at_x⟩)

theorem insert_injective (fresh : ¬Recorded J x) : Function.Injective fun y => insert (entry x y) J := by
  intro y y' (h : insert (entry x y) J = insert (entry x y') J)
  have : entry x y ∈ insert (entry x y') J := h ▸ mem_insert_self _ _
  exact entry_injective x ((mem_insert.1 this).resolve_right fun h => fresh ⟨y, h⟩)

variable [Fintype X]

/-- The possible answers at `x`: the unrecorded points of the other side. -/
def free (x : Bool × X) (J : Table X) : Finset X := (J.image (side (!x.1)))ᶜ

theorem mem_free : y ∈ free x J ↔ ¬Recorded J (!x.1, y) := by
  rw [free, mem_compl, mem_image, recorded_iff]

theorem card_free (x : Bool × X) (h : IsMatching J) : (#(free x J) : ℝ) = card X - #J := by
  rw [free, card_compl, Nat.cast_sub (card_le_univ _), card_image_of_injOn fun e he e' he' => eq_of_side h _ he he']

theorem card_free_pos (h : IsMatching J) (fresh : ¬Recorded J x) : (0 : ℝ) < #(free x J) := by
  rw [card_free x h, ← card_free (!x.1, x.2) h]
  exact Nat.cast_pos.2 (card_pos.2 ⟨x.2, mem_free.2 (by simpa using fresh)⟩)

theorem isMatching_insert (h : IsMatching J) (fresh : ¬Recorded J x) :
    IsMatching (insert (entry x y) J) ↔ y ∈ free x J := by
  rw [mem_free]
  simp only [recorded_iff, not_exists, not_and, IsMatching, forall_mem_insert] at *
  obtain ⟨_ | _, x⟩ := x <;> simp only [entry, side, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at * <;>
    grind

theorem mem_free_forget (h : IsMatching I) (hy : entry x y ∈ I) : y ∈ free x (forget x I) :=
  (isMatching_insert (J := forget x I) (h.mono (filter_subset _ _)) not_recorded_forget).1 (by rwa [insert_forget h hy])

theorem mirror_base (h : IsMatching J) (fresh : ¬Recorded J x) : mirror x J = 1 := by
  rw [mirror, ite_eq_left h, ite_eq_right fresh]

theorem mirror_insert (h : IsMatching J) (fresh : ¬Recorded J x) (hy : y ∈ free x J) :
    mirror x (insert (entry x y) J) = -1 / √(#(free x J)) := by
  rw [mirror, ite_eq_left ((isMatching_insert h fresh).2 hy), ite_eq_left ⟨y, mem_insert_self _ _⟩, forget_insert fresh,
    card_free x h]

theorem sum_mirror (h : IsMatching J) (fresh : ¬Recorded J x) (g : Table X → ℝ) :
    ∑ I with forget x I = J, mirror x I * g I = g J - (∑ y ∈ free x J, g (insert (entry x y) J)) / √(#(free x J)) := by
  have base : J ∉ (free x J).image fun y => insert (entry x y) J := fun mem => by
    obtain ⟨y, -, hy⟩ := mem_image.1 mem
    exact fresh ⟨y, insert_eq_self.1 hy⟩
  rw [← sum_subset (s₁ := insert J ((free x J).image fun y => insert (entry x y) J))]
  · rw [sum_insert base, sum_image (insert_injective fresh).injOn, mirror_base h fresh,
      sum_congr rfl fun y hy => by rw [mirror_insert h fresh hy], ← mul_sum]
    ring
  · refine insert_subset (by simp [forget_eq_self fresh]) fun I mem => ?_
    obtain ⟨y, -, rfl⟩ := mem_image.1 mem
    simp [forget_insert fresh]
  · intro I mem outside
    obtain rfl := (mem_filter.1 mem).2
    rw [mirror, ite_eq_right, zero_mul]
    refine fun matching => outside ?_
    by_cases recorded : Recorded I x
    · obtain ⟨y, hy⟩ := recorded
      exact mem_insert_of_mem (mem_image.2 ⟨y, mem_free_forget matching hy, insert_forget matching hy⟩)
    · exact mem_insert.2 (.inl (forget_eq_self recorded).symm)

end OneRound

/-! ## All the rounds -/

/-- `J` is the smallest database of a block at `x`. -/
abbrev IsBase (x : Point ρ X) (J : Database ρ X) : Prop := IsMatching (J x.1) ∧ ¬Recorded (J x.1) x.2

variable [DecidableEq X] [DecidableEq ρ] {x : Point ρ X} {I J : Database ρ X} {y : X}

/-- The database J + xy. -/
def extend (x : Point ρ X) (J : Database ρ X) (y : X) : Database ρ X :=
  Function.update J x.1 (insert (entry x.2 y) (J x.1))

theorem extend_self : extend x J y x.1 = insert (entry x.2 y) (J x.1) := Function.update_self ..

theorem le_extend (x : Point ρ X) (J : Database ρ X) (y : X) : J ≤ extend x J y := fun c => by
  by_cases h : c = x.1
  · rw [h, extend_self]; exact subset_insert _ _
  · rw [extend, Function.update_of_ne h]

variable [Fintype X]

/-- A database in which `x` is recorded is an extension in some block. -/
theorem exists_base (h : IsMatching (I x.1)) (recorded : Recorded (I x.1) x.2) :
    ∃ J, IsBase x J ∧ ∃ y ∈ free x.2 (J x.1), extend x J y = I := by
  obtain ⟨y, hy⟩ := recorded
  refine ⟨Function.update I x.1 (forget x.2 (I x.1)), ?_, y, ?_, ?_⟩
  · rw [IsBase, Function.update_self]
    exact ⟨h.mono (filter_subset _ _), not_recorded_forget⟩
  · rw [Function.update_self]
    exact mem_free_forget h hy
  · simp [extend, insert_forget h hy]

/-- The inner product of `g` with |J⟩ − |+⟩. -/
def overlap (x : Point ρ X) (g : Database ρ X → ℝ) (J : Database ρ X) : ℝ :=
  g J - (∑ y ∈ free x.2 (J x.1), g (extend x J y)) / √(#(free x.2 (J x.1)))

theorem compress_of_not_matching (h : ¬IsMatching (I x.1)) (g : Database ρ X → ℝ) : compress x g I = g I := by
  rw [compress, compressTable, mirror, ite_eq_right h, zero_mul, sub_zero, Function.update_eq_self]

theorem compress_base (h : IsBase x J) (g : Database ρ X → ℝ) : compress x g J = g J - overlap x g J := by
  rw [compress, compressTable, mirror_base h.1 h.2, forget_eq_self h.2, sum_mirror h.1 h.2, Function.update_eq_self,
    one_mul]
  rfl

theorem compress_extend (h : IsBase x J) (hy : y ∈ free x.2 (J x.1)) (g : Database ρ X → ℝ) :
    compress x g (extend x J y) = g (extend x J y) + overlap x g J / √(#(free x.2 (J x.1))) := by
  rw [compress, extend_self, compressTable, mirror_insert h.1 h.2 hy, forget_insert h.2, sum_mirror h.1 h.2]
  simp only [overlap, extend, Function.update_idem, Function.update_eq_self]
  ring

/-- The sum over the block of `J`. -/
def blockSum (x : Point ρ X) (F : Database ρ X → ℝ) (J : Database ρ X) : ℝ :=
  F J + ∑ y ∈ free x.2 (J x.1), F (extend x J y)

/-- The blocks partition the databases. -/
theorem sum_eq_sum_blocks [Fintype ρ] (x : Point ρ X) (F : Database ρ X → ℝ) :
    ∑ I, F I = ∑ I : Database ρ X with ¬IsMatching (I x.1), F I + ∑ J with IsBase x J, blockSum x F J := by
  have extensions : ∑ J with IsBase x J, ∑ y ∈ free x.2 (J x.1), F (extend x J y) =
      ∑ I : Database ρ X with IsMatching (I x.1) ∧ Recorded (I x.1) x.2, F I := by
    rw [sum_sigma']
    refine sum_bij (fun p _ => extend x p.1 p.2) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨J, y⟩ mem
      simp only [mem_sigma, mem_filter, mem_univ, true_and, extend_self] at mem ⊢
      exact ⟨(isMatching_insert mem.1.1 mem.1.2).2 mem.2, y, mem_insert_self _ _⟩
    · rintro ⟨J, y⟩ mem ⟨J', y'⟩ mem' (same : extend x J y = extend x J' y')
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at mem mem'
      obtain rfl : J = J' := by
        simpa [extend, forget_insert mem.1.2, forget_insert mem'.1.2] using
          congrArg (fun I => Function.update I x.1 (forget x.2 (I x.1))) same
      rw [insert_injective mem.1.2 (extend_self.symm.trans ((congrFun same x.1).trans extend_self))]
    · intro I mem
      obtain ⟨J, base, y, hy, same⟩ := exists_base (mem_filter.1 mem).2.1 (mem_filter.1 mem).2.2
      exact ⟨⟨J, y⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, base⟩, hy⟩, same⟩
  simp only [blockSum, sum_add_distrib]
  rw [extensions, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  by_cases h : IsMatching (I x.1) <;> by_cases h' : Recorded (I x.1) x.2 <;> simp [IsBase, h, h']

end QuantumEvenMansour.Blocks
