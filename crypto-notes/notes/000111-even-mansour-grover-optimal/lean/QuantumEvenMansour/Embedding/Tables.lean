import QuantumEvenMansour.Basic.Blocks

/-! # Tables, one entry at a time -/

namespace QuantumEvenMansour.Waves
open Equiv Finset
open Fintype (card)
open Shared.Quantum (bothWays)
export Blocks (side_entry entry_injective eq_of_side forget_eq_self forget_insert not_recorded_forget insert_forget)
variable {X : Type} {I I' J : Table X} {x : Bool × X} {y : X} {e e' : X × X} {b : Bool} {t : ℕ}

theorem has_entry_iff (P : Perm X) (x : Bool × X) (y : X) : P (entry x y).1 = (entry x y).2 ↔ bothWays P x = y := by
  obtain ⟨_ | _, x⟩ := x
  · exact Iff.rfl
  · exact ⟨fun h => P.symm_apply_eq.2 h.symm, fun h => (P.symm_apply_eq.1 h).symm⟩

theorem isMatching_of_extends {P : Perm X} (h : Extends P I) : IsMatching I := fun e he e' he' => by
  rw [← h e he, ← h e' he', P.injective.eq_iff]

theorem recorded_mono (sub : J ⊆ I) (h : Recorded J x) : Recorded I x := h.imp fun _ mem => sub mem

theorem entry_notMem (hx : ¬Recorded J x) (y : X) : entry x y ∉ J := fun h => hx ⟨y, h⟩

theorem side_ne (hx : ¬Recorded J x) : ∀ e ∈ J, side x.1 e ≠ x.2 := fun e he h => hx (recorded_iff.2 ⟨e, he, h⟩)

variable [DecidableEq X]

theorem recorded_insert (J : Table X) (x : Bool × X) (y : X) : Recorded (insert (entry x y) J) x := ⟨y, mem_insert_self _ _⟩

/-- The recorded points of one side. -/
def ends (b : Bool) (I : Table X) : Finset X := I.image (side b)

theorem mem_ends : y ∈ ends b I ↔ ∃ e ∈ I, side b e = y := mem_image

theorem side_mem_ends (b : Bool) (he : e ∈ I) : side b e ∈ ends b I := mem_image_of_mem _ he

theorem card_ends (hI : IsMatching I) (b : Bool) : #(ends b I) = #I :=
  card_image_of_injOn fun _ he _ he' h => eq_of_side hI b he he' h

theorem isMatching_union (hI : IsMatching I) (hI' : IsMatching I') :
    IsMatching (I ∪ I') ↔ ∀ e ∈ I' \ I, ∀ b, side b e ∉ ends b I := by
  constructor
  · intro h e he b mem
    obtain ⟨e', he', same⟩ := mem_ends.1 mem
    exact (mem_sdiff.1 he).2 (eq_of_side h b (mem_union_left _ he') (mem_union_right _ (mem_sdiff.1 he).1) same ▸ he')
  · intro h
    have mixed (e) (he : e ∈ I) (e') (he' : e' ∈ I') : e.1 = e'.1 ↔ e.2 = e'.2 := by
      by_cases mem : e' ∈ I
      · exact hI e he e' mem
      · have apart (b : Bool) : side b e ≠ side b e' := fun same =>
          h e' (mem_sdiff.2 ⟨he', mem⟩) b (same ▸ side_mem_ends b he)
        exact iff_of_false (apart false) (apart true)
    intro e he e' he'
    rcases mem_union.1 he with he | he <;> rcases mem_union.1 he' with he' | he'
    · exact hI e he e' he'
    · exact mixed e he e' he'
    · rw [eq_comm, mixed e' he' e he, eq_comm]
    · exact hI' e he e' he'

variable [Fintype X]

theorem isMatching_insert (hx : ¬Recorded J x) : IsMatching (insert (entry x y) J) ↔ IsMatching J ∧ y ∉ ends (!x.1) J := by
  by_cases hJ : IsMatching J
  · exact ((Blocks.isMatching_insert hJ hx).trans mem_compl).trans (and_iff_right hJ).symm
  · exact iff_of_false (fun h => hJ (h.mono (subset_insert _ _))) fun h => hJ h.1

/-- A table that records `x` is a table that does not, together with an entry at `x`. -/
theorem sum_recorded (x : Bool × X) {F : Table X → ℝ} (hF : ∀ I, F I ≠ 0 → IsMatching I ∧ Recorded I x) :
    ∑ I, F I = ∑ J with ¬Recorded J x, ∑ y, F (insert (entry x y) J) := by
  rw [← sum_product']
  refine (sum_of_injOn (fun p : Table X × X => insert (entry x p.2) p.1) ?_ (by simp) ?_ fun _ _ => rfl).symm
  · rintro ⟨J, y⟩ hJ ⟨J', y'⟩ hJ' (same : insert _ J = insert _ J')
    have hJ : ¬Recorded J x := by simpa using hJ
    obtain rfl : J = J' := by rw [← forget_insert (y := y) hJ, same, forget_insert (by simpa using hJ')]
    rw [entry_injective x ((insert_inj (entry_notMem hJ y)).1 same)]
  · intro I _ missed
    by_contra ne
    obtain ⟨hI, y, mem⟩ := hF I ne
    exact missed ⟨(forget x I, y), by simpa using not_recorded_forget (x := x) (I := I), insert_forget hI mem⟩

/-! ## Levels

Every estimate is needed twice: for all tables (`o = none`), and for those that record a given point (`o = some x`). -/

/-- The table records the point `o`, if there is one. -/
def Pinned (o : Option (Bool × X)) (I : Table X) : Prop := ∀ x, o = some x → Recorded I x

instance (o : Option (Bool × X)) (I : Table X) : Decidable (Pinned o I) := by unfold Pinned; infer_instance

variable {o : Option (Bool × X)}

omit [Fintype X] [DecidableEq X] in
@[simp] theorem pinned_none (I : Table X) : Pinned none I := fun _ h => nomatch h

omit [Fintype X] [DecidableEq X] in
@[simp] theorem pinned_some : Pinned (some x) I ↔ Recorded I x := ⟨fun h => h x rfl, fun h _ e => Option.some.inj e ▸ h⟩

omit [Fintype X] [DecidableEq X] in
theorem Pinned.mono (h : Pinned o J) (sub : J ⊆ I) : Pinned o I := fun x hx => recorded_mono sub (h x hx)

/-- The pinned tables of `t` disjoint entries. -/
def level (o : Option (Bool × X)) (t : ℕ) : Finset (Table X) := {I | IsMatching I ∧ #I = t ∧ Pinned o I}

theorem mem_level : I ∈ level o t ↔ IsMatching I ∧ #I = t ∧ Pinned o I := by simp [level]

theorem level_some (x : Bool × X) (t : ℕ) : level (some x) t = (level none t).filter (Recorded · x) := by
  ext I; simp [mem_level, and_assoc]

theorem insert_mem_level (hx : ¬Recorded J x) :
    insert (entry x y) J ∈ level (some x) (t + 1) ↔ J ∈ level none t ∧ y ∈ (ends (!x.1) J)ᶜ := by
  simp only [mem_level, isMatching_insert hx, card_insert_of_notMem (entry_notMem hx y), pinned_some, recorded_insert,
    pinned_none, mem_compl, Nat.add_right_cancel_iff, and_true]
  exact and_right_comm

theorem sum_level_succ (x : Bool × X) (t : ℕ) (F : Table X → ℝ) :
    ∑ I ∈ level (some x) (t + 1), F I =
      ∑ J ∈ level none t with ¬Recorded J x, ∑ y ∈ (ends (!x.1) J)ᶜ, F (insert (entry x y) J) := by
  rw [← Fintype.sum_ite_mem, sum_recorded x, sum_filter, sum_filter, ← Fintype.sum_ite_mem (level none t)]
  · refine sum_congr rfl fun J _ => ?_
    by_cases hx : Recorded J x
    · simp [hx]
    · by_cases hJ : J ∈ level none t <;>
        simp only [hx, insert_mem_level hx, hJ, not_false_eq_true, true_and, false_and, ite_true, ite_false,
          Fintype.sum_ite_mem, sum_const_zero]
  · intro I ne
    have := mem_level.1 (ite_ne_right_iff.1 ne).1
    exact ⟨this.1, pinned_some.1 this.2.2⟩

theorem sum_levels (o : Option (Bool × X)) {F : Table X → ℝ} (hF : ∀ I, #I ≤ t → F I ≠ 0 → IsMatching I ∧ Pinned o I) :
    ∑ I : Table X with #I ≤ t, F I = ∑ s ∈ range (t + 1), ∑ I ∈ level o s, F I := by
  rw [← sum_fiberwise_of_maps_to (g := fun I : Table X => #I) (t := range (t + 1)) (by simp [Nat.lt_succ_iff])]
  refine sum_congr rfl fun s hs => (sum_subset (fun I hI => ?_) fun I hI out => ?_).symm
  · simpa [(mem_level.1 hI).2.1, Nat.lt_succ_iff] using hs
  · obtain ⟨le, size⟩ : #I ≤ t ∧ #I = s := by simpa using hI
    by_contra ne
    exact out (mem_level.2 ⟨(hF I le ne).1, size, (hF I le ne).2⟩)

/-- Tables of size `t` are well below the birthday bound. -/
def Small (X : Type) [Fintype X] (t : ℕ) : Prop := 4 * (t + 2) ^ 2 ≤ card X

omit [DecidableEq X]

theorem Small.mono {s : ℕ} (h : Small X t) (le : s ≤ t) : Small X s := le_trans (by gcongr) h

theorem Small.linear (h : Small X t) : 4 * t + 16 ≤ card X := le_trans (by nlinarith) h

theorem Small.real (h : Small X t) : 4 * ((t : ℝ) + 2) ^ 2 ≤ card X := by exact_mod_cast (id h : _ ≤ card X)

theorem Small.card_pos (h : Small X t) : (0 : ℝ) < card X := lt_of_lt_of_le (by positivity) h.real

end QuantumEvenMansour.Waves
