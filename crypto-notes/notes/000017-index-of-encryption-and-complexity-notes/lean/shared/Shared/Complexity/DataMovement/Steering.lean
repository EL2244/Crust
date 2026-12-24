import Shared.Complexity.DataMovement.Comparison
import Shared.Complexity.DataMovement.Peeling
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Concentrators

A concentrator looks at which places of a list are marked, and gives each marked place its own place in a shorter list. Its
circuit has two parts: the control, which reads only the marks, and the switches, which then move items of any length in either
direction.
-/

noncomputable section
namespace Complexity
open Finset
set_option synthInstance.maxSize 1024

/-- Given the marks on `I`, each place of `I` has a target in `J`, and each place of `J` has a source in `I`. -/
structure Concentrator (I J : Type) : Type where
  target : (I → Bool) → I → J
  source : (I → Bool) → J → I

namespace Concentrator
variable {I J : Type} (C : Concentrator I J)

/-- Every marked place is the source of its target. -/
def Works (m : I → Bool) : Prop := ∀ i, m i → C.source m (C.target m i) = i

variable [DecidableEq J]

/-- The targets of the marked places. -/
def occupied (m : I → Bool) (j : J) : Bool := m (C.source m j) && decide (C.target m (C.source m j) = j)

variable {C} {m : I → Bool}

theorem Works.occupied_target (works : C.Works m) {i : I} (h : m i) : C.occupied m (C.target m i) := by
  simp [occupied, works i h, h]

theorem Works.marks_occupied [Fintype I] [Fintype J] (works : C.Works m) : marks (C.occupied m) = marks m :=
  le_antisymm (marks_le_of_leftInverse (C.source m) (C.target m) fun j => by simp [occupied])
    (marks_le_of_leftInverse (C.target m) (C.source m) fun i h => ⟨works.occupied_target h, works i h⟩)

end Concentrator

variable {α : Type} {e : α → Tree} {M I J : α → Type} [∀ a, Bits (M a)] [∀ a, Coded (Idx (M a))] [∀ a, Fintype (I a)]
  [∀ a, Coded (I a)] [∀ a, Fintype (J a)] [∀ a, Coded (J a)]

/-- Given `m`, the item at `φ m j` is moved to `j` by `O(n)` switches, whose control has `O(n r)` gates. -/
def Steers (e : α → Tree) (φ : ∀ a, M a → J a → I a) (n r : α → ℕ) : Prop :=
  ∀ (Y : α → Type) [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))], (Listed e fun a => Idx (Y a)) →
    UCircO e (fun a (x : M a × (I a → Y a)) j => x.2 (φ a x.1 j)) fun a => n a * (r a + 1 + len (Y a))

/-- Maps in both directions between two listed types. They embed the first in the second whenever it fits. -/
theorem Listed.exists_leftInverse_of_le [∀ a, Nonempty (I a)] [∀ a, Nonempty (J a)] (hI : Listed e I) (hJ : Listed e J) :
    ∃ (f : ∀ a, I a → J a) (g : ∀ a, J a → I a), PTime e f ∧ PTime e g ∧
      ∀ a, Fintype.card (I a) ≤ Fintype.card (J a) → ∀ i, g a (f a i) = i := by
  obtain ⟨φ, hφ, hφ'⟩ := hI.exists_equivFin
  obtain ⟨ψ, hψ, hψ'⟩ := hJ.exists_equivFin
  refine ⟨fun a i => (ψ a).symm ⟨φ a i % Fintype.card (J a), Nat.mod_lt _ Fintype.card_pos⟩,
    fun a j => (φ a).symm ⟨ψ a j % Fintype.card (I a), Nat.mod_lt _ Fintype.card_pos⟩, by ptime, by ptime, fun a le i => ?_⟩
  simp [Nat.mod_eq_of_lt ((φ a i).2.trans_le le), Nat.mod_eq_of_lt (φ a i).2]

/-- To see which places are occupied, send their numbers back and then forth, together with the marks. -/
theorem UCircO.occupied {n r : α → ℕ} {C : ∀ a, Concentrator (I a) (Fin (n a))} (hn : PTime e n) (hr : PTime e r)
    (short : ∀ a, n a ≤ 2 ^ r a) (target : Steers e (fun a => (C a).target) n r) (source : Steers e (fun a => (C a).source) n r) :
    UCircO e (fun a => (C a).occupied) fun a => n a * (r a + 1) := by
  have back := ((target (fun a => Fin (r a) → F2) (by ptime)).of_le_mul (t := fun a => n a * (r a + 1)) 2
    fun a => by simp; grind).inputs (fun a (m : I a → Bool) => (m, fun j : Fin (n a) => bin (r a) j)) (by ptime)
  have forth := ((source (fun a => Bool × (Fin (r a) → F2)) (by ptime)).of_le_mul (t := fun a => n a * (r a + 1)) 2
    fun a => by simp; grind).inputs (fun a (z : (I a → Bool) × (I a → Fin (r a) → F2)) => (z.1, fun i => (z.1 i, z.2 i)))
    (by ptime)
  have compare : UCircO e (fun a (y : Fin (n a) → Bool × (Fin (r a) → F2)) j => (y j).1 && decide ((y j).2 = bin (r a) j)) _ :=
    .pi (.fin hn) r <| (UCircO.fixed fun y : Bool × Bool => y.1 && y.2).comp <|
      .prodMk (f := fun (p : Σ a, Fin (n a)) (y : Fin (n p.1) → Bool × (Fin (r p.1) → F2)) => (y p.2).1)
        (UProj.bigO (by ptime)) <|
        (UCircO.word_eq hr.weaken).inputs
          (fun (p : Σ a, Fin (n a)) (y : Fin (n p.1) → Bool × (Fin (r p.1) → F2)) => ((y p.2).2, bin (r p.1) p.2)) (by ptime)
  refine ((compare.mono (by simp)).comp (back.share forth)).congr fun a m => funext fun j => ?_
  have numbers (i j : Fin (n a)) : bin (r a) i = bin (r a) j ↔ i = j :=
    ⟨fun h => Fin.ext (bin_injOn (i.2.trans_le (short a)) (j.2.trans_le (short a)) h), fun h => h ▸ rfl⟩
  simp only [Concentrator.occupied, numbers]

end Complexity
