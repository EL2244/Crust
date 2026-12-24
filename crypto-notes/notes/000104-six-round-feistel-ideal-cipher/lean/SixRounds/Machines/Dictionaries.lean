import SixRounds.Machines.Calculus

/-!
# Dictionaries

Finite sets of records and finite maps between records are stored as dictionaries, and their operations take constant time.
-/

noncomputable section
namespace SixRounds
open Finset

/-! ## Finite sets of pairs -/

section
variable {X Y : Type} {x : X} {y : Y}

/-- The second components of the pairs that begin with `x`. -/
def filedUnder (S : Finset (X × Y)) (x : X) : Finset Y := S.preimage (x, ·) (Prod.mk_right_injective x).injOn

@[simp] theorem mem_filedUnder {S : Finset (X × Y)} : y ∈ filedUnder S x ↔ (x, y) ∈ S := mem_preimage

theorem filedUnder_map {X' Y' : Type} [DecidableEq X'] [DecidableEq Y'] (f : X ↪ X') (g : Y ↪ Y') (S : Finset (X × Y)) (x : X) :
    {z ∈ S.map (f.prodMap g) | z.1 = f x}.image Prod.snd = (filedUnder S x).map g := by aesop

/-- The graph of a finite map. -/
def graph (c : Finmap fun _ : X => Y) : Finset (X × Y) := map (Equiv.sigmaEquivProd X Y).toEmbedding ⟨c.entries, c.nodup_entries⟩

@[simp] theorem mem_graph [DecidableEq X] {c : Finmap fun _ : X => Y} : (x, y) ∈ graph c ↔ c.lookup x = some y :=
  mem_map_equiv.trans Finmap.lookup_eq_some_iff.symm

theorem min_eq_coe_iff [LinearOrder X] {S : Finset X} : S.min = x ↔ x ∈ S ∧ ∀ z ∈ S, ¬z < x :=
  ⟨fun h => ⟨mem_of_min h, fun _ hz => (min_le_of_eq hz h).not_gt⟩,
    fun ⟨mem, le⟩ => (min_le mem).antisymm (Finset.le_min (by simpa using le))⟩

end

/-! ## Types that are stored as records -/

variable {ι : Type 1} (A : ι → Alphabet) {α β γ : ι → Type} [Rep A α] [Rep A β] [Rep A γ]

/-- Different values are stored as different records. -/
class Record (β : ι → Type) [Rep A β] : Prop where
  isRecord : (Rep.shape A β).IsRecord
  injective : ∀ i, Function.Injective (Rep.code (A := A) (α := β) i)

instance : Record A fun _ => Bool := ⟨trivial, fun _ _ _ => id⟩
instance : Record A fun _ => ℕ := ⟨trivial, fun _ _ _ => id⟩
instance {n : ℕ} : Record A fun _ => Fin n := ⟨trivial, fun _ _ _ => Fin.ext⟩
instance : Record A fun i => (A i).Key := ⟨trivial, fun _ _ _ => id⟩
instance : Record A fun i => (A i).Word := ⟨trivial, fun _ _ _ => id⟩

instance [b : Record A β] [c : Record A γ] : Record A fun i => β i × γ i :=
  ⟨⟨b.isRecord, c.isRecord⟩, fun i => (b.injective i).prodMap (c.injective i)⟩

variable [Record A β] [Record A γ]

instance Rep.finset : Rep A fun i => Finset (β i) := ⟨.dictionary (shape A β), fun i S => S.map ⟨code i, Record.injective i⟩⟩
instance Rep.finmap : Rep A fun i => Finmap fun _ : β i => γ i := .comap A fun _ => graph

namespace Record

variable (β) in
/-- The order of the values, as records. -/
@[instance_reducible] def order (i : ι) : LinearOrder (β i) :=
  letI := (Rep.shape A β).order (A i) isRecord
  .lift' (Rep.code (A := A) i) (injective i)

/-- The least member of a set in that order. -/
def least (i : ι) (S : Finset (β i)) : Option (β i) := letI := order A β i; S.min

variable {A} {i : ι} {S : Finset (β i)}

theorem least_eq_none : least A i S = none ↔ S = ∅ := letI := order A β i; min_eq_top

theorem least_eq_some {x : β i} : least A i S = some x ↔ x ∈ S ∧ ∀ y ∈ S, ¬(order A β i).lt y x :=
  letI := order A β i; min_eq_coe_iff

theorem least_code : (isRecord (A := A) (β := β)).least (Rep.code (A := A) (α := fun i => Finset (β i)) i S) =
    (least A i S).map (Rep.code (A := A) i) := by
  cases e : least A i S with
  | none => obtain rfl := least_eq_none.1 e; rfl
  | some x =>
    let _ := (Rep.shape A β).order (A i) isRecord
    obtain ⟨mem, le⟩ := least_eq_some.1 e
    exact min_eq_coe_iff.2 ⟨mem_map_of_mem _ mem, forall_mem_map.2 le⟩

end Record

/-! ## The rules -/

namespace ConstTime
variable {A} {S : ∀ i, α i → Finset (β i)} {R : ∀ i, α i → Finset (β i × γ i)} {y : ∀ i, α i → β i} {z : ∀ i, α i → γ i}
  {dec : ∀ i, DecidableEq (β i)} {c : ∀ i, α i → Finmap fun _ : β i => γ i}

@[const_time] theorem empty : ConstTime A fun i (_ : α i) => (∅ : Finset (β i)) := ⟨_, .empty Record.isRecord, fun _ _ => rfl⟩

open Classical in
@[const_time] theorem store (hS : ConstTime A S) (hy : ConstTime A y) : ConstTime A fun i x => insert (y i x) (S i x) :=
  comp (g := fun i (x : Finset (β i) × β i) => insert x.2 x.1) ⟨_, .store Record.isRecord, fun _ _ => (map_insert ..).symm⟩
    (hS.pair hy)

open Classical in
@[const_time] theorem delete (hS : ConstTime A S) (hy : ConstTime A y) : ConstTime A fun i x => (S i x).erase (y i x) :=
  comp (g := fun i (x : Finset (β i) × β i) => x.1.erase x.2) ⟨_, .delete Record.isRecord, fun _ _ => (map_erase ..).symm⟩
    (hS.pair hy)

/-- Inserting a fixed number of records. -/
@[const_time] theorem union {κ : Type} (I : Finset κ) {y : κ → ∀ i, α i → β i} (hS : ConstTime A S)
    (hy : ∀ k, ConstTime A (y k)) : ConstTime A fun i x => S i x ∪ I.image (y · i x) := by
  induction I using Finset.cons_induction with
  | empty => exact hS.congr (by simp)
  | cons k I _ ih => exact (store (dec := dec) ih (hy k)).congr fun i x => by classical simp

@[const_time] theorem search (hR : ConstTime A R) (hy : ConstTime A y) :
    ConstTime A fun i x => Record.least A i (filedUnder (R i x) (y i x)) := by
  classical
  refine comp (g := fun i (x : Finset (β i × γ i) × β i) => Record.least A i (filedUnder x.1 x.2))
    (f := fun i x => (R i x, y i x)) ⟨_, .search ⟨Record.isRecord, Record.isRecord⟩, fun i (R, y) => ?_⟩ (hR.pair hy)
  have same := filedUnder_map ⟨_, Record.injective (A := A) i⟩ ⟨_, Record.injective (A := A) i⟩ R y
  exact (congrArg (Record.isRecord (A := A) (β := γ)).least same).trans Record.least_code

@[const_time] theorem minimum (hS : ConstTime A S) : ConstTime A fun i x => Record.least A i (S i x) :=
  comp (g := Record.least A) ⟨_, .minimum Record.isRecord, fun _ _ => Record.least_code⟩ hS

/-- A search where there is at most one record to find. -/
theorem search_unique {o : ∀ i, α i → Option (γ i)} (hR : ConstTime A R) (hy : ConstTime A y)
    (h : ∀ i x z, (y i x, z) ∈ R i x ↔ o i x = some z) : ConstTime A o :=
  (hR.search hy).congr fun i x => by
    rw [show filedUnder (R i x) (y i x) = (o i x).toFinset by ext; simp [h]]
    let _ := Record.order A γ i
    cases o i x
    exacts [min_empty, min_singleton]

@[const_time] theorem undefined : ConstTime A fun i (_ : α i) => (∅ : Finmap fun _ : β i => γ i) :=
  empty (β := fun i => β i × γ i)

@[const_time] theorem lookup (hc : ConstTime A c) (hy : ConstTime A y) : ConstTime A fun i x => (c i x).lookup (y i x) :=
  search_unique (R := fun i x => graph (c i x)) hc hy fun _ _ _ => mem_graph

@[const_time] theorem update (hc : ConstTime A c) (hy : ConstTime A y) (hz : ConstTime A z) :
    ConstTime A fun i x => (c i x).insert (y i x) (z i x) := by
  classical
  have old := hy.pair ((lookup (dec := dec) hc hy).getD hz)
  refine (store (dec := inferInstance) (delete (S := fun i x => graph (c i x)) (dec := inferInstance) hc old) (hy.pair hz)).congr
    (f' := fun i x => graph ((c i x).insert (y i x) (z i x))) fun i x => ?_
  ext ⟨u, v⟩
  by_cases e : u = y i x <;> simp [e]
  grind

end ConstTime
end SixRounds
