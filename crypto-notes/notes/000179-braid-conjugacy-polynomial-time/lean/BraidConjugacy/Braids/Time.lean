import BraidConjugacy.Braids.Tubes
import BraidConjugacy.Braids.ExponentSum
import Shared.Complexity.PolyTime

/-!
# The operations on braid words take polynomial time

These are the operations that work letter by letter: powers, the permutation, deleting and shifting strands, and cables.
The word problem needs more, and is solved in the folder `Counting`.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_one
open Finset Complexity

/-- Words of polynomial length on polynomially many strands have short codes. -/
theorem smallIf_word {α : Type} {e : α → Complexity.Tree} {n ℓ : α → ℕ} (hn : PBound e n) (hℓ : PBound e ℓ) :
    SmallIf e fun a (w : Word) => w.length ≤ ℓ a ∧ OnStrands 0 (n a) w :=
  (SmallIf.list hℓ ((SmallIf.le hn).prod (.of_bounded (P := fun _ _ => True) (.const Bool)))).mono fun _ _ h =>
    ⟨h.1, fun l hl => ⟨by have := h.2 l hl; omega, trivial⟩⟩

@[polytime] theorem polyTime_invRev : PolyTime fun w : Word => invRev w := by unfold invRev; polytime

@[polytime] theorem polyTime_powWord : PolyTime fun x : Word × ℕ => powWord x.1 x.2 := by unfold powWord; polytime

@[polytime] theorem polyTime_shiftWord : PolyTime fun x : ℕ × Word => shiftWord x.1 x.2 := by unfold shiftWord; polytime

@[polytime] theorem polyTime_aroundWord : PolyTime fun x : ℕ × ℕ => aroundWord x.1 x.2 := by unfold aroundWord; polytime

@[polytime] theorem polyTime_writhe : PolyTime writhe := by unfold writhe; polytime

@[polytime] theorem polyTime_exponentSum : PolyTime fun w => exponentSum (braid w) := by
  simp only [exponentSum_braid]; exact polyTime_writhe

theorem perm_braid_cons (l : ℕ × Bool) (w : Word) (i : ℕ) : perm (braid (l :: w)) i =
    if perm (braid w) i = l.1 then l.1 + 1 else if perm (braid w) i = l.1 + 1 then l.1 else perm (braid w) i := by
  obtain ⟨j, _ | _⟩ := l <;> simp [braid_cons, Equiv.swap_apply_def]

@[polytime] theorem polyTime_perm : PolyTime fun x : Word × ℕ => perm (braid x.1) x.2 :=
  PTime.polyTime <| .listRecursion (σ := fun (x : Word × ℕ) w => perm (braid w) x.2) (l := fun x => x.1)
    (fun _ l _ j => if j = l.1 then l.1 + 1 else if j = l.1 + 1 then l.1 else j) (fun _ _ _ => perm_braid_cons ..)
    (.le (n := fun x => x.2 + x.1.length) (by polytime))
    (fun x w h => le_trans (b := x.2 + w.length) (by
      clear h
      induction w with
      | nil => simp
      | cons l w ih => rw [perm_braid_cons, List.length_cons]; split_ifs <;> omega) (Nat.add_le_add_left h.length_le _))
    (by polytime) (by simp only [braid_nil, map_one, Equiv.Perm.one_apply]; polytime) (by polytime)

@[polytime] theorem polyTime_smul_strands : PolyTime fun x : Word × Finset ℕ => braid x.1 • x.2 :=
  show PolyTime fun x : Word × Finset ℕ => x.2.image fun i => perm (braid x.1) i by polytime

@[polytime] theorem polyTime_rankIn : PolyTime fun x : Finset ℕ × ℕ => rankIn x.1 x.2 := by
  simp only [rankIn_eq_card]; polytime

/-- A recursion that treats each letter in the light of the letters after it needs no loop. -/
theorem eq_flatMap_of_recursion {f : Word → Word} (g : ℕ × Bool → Word → Word) (nil : f [] = [])
    (cons : ∀ l w, f (l :: w) = g l w ++ f w) (w : Word) :
    f w = (List.range w.length).flatMap fun k => g (w.getD k (0, true)) (w.drop (k + 1)) := by
  induction w with
  | nil => exact nil
  | cons l w ih => simp [cons, ih, List.range_succ_eq_map, List.flatMap_map]

@[polytime] theorem polyTime_deleteWord : PolyTime fun x : Finset ℕ × Word => deleteWord x.1 x.2 := by
  have (S : Finset ℕ) := eq_flatMap_of_recursion (f := deleteWord S)
    (fun l w => if l.1 ∈ braid w • S ∧ l.1 + 1 ∈ braid w • S then [(rankIn (braid w • S) l.1, l.2)] else []) rfl
    fun l w => by rw [deleteWord]; split_ifs <;> rfl
  simp only [this]
  polytime

@[polytime] theorem polyTime_crossWord : PolyTime fun x : ℕ × ℕ × ℕ => crossWord x.1 x.2.1 x.2.2 := by
  unfold crossWord passWord; polytime

@[polytime] theorem polyTime_fullTwistWord : PolyTime fullTwistWord := by unfold fullTwistWord; polytime

@[polytime] theorem polyTime_cableWord : PolyTime fun x : List ℕ × Word => cableWord (fun i => x.1.getD i 0) x.2 := by
  have (width : ℕ → ℕ) := eq_flatMap_of_recursion (f := cableWord width)
    (fun l w => cableLetter (moved (braid w) width) l) rfl fun _ _ => rfl
  simp only [this, cableLetter, offset, moved, ← braid_invRev]
  polytime

@[polytime] theorem polyTime_blocks : PolyTime blocks := by unfold blocks; polytime

@[polytime] theorem Frame.polyTime_tubes : PolyTime Frame.tubes := by unfold Frame.tubes; polytime

@[polytime] theorem Frame.polyTime_implantOne :
    PolyTime fun x : Frame × (ℕ × ℕ) × Word => x.1.implantOne x.2.1 x.2.2 := by unfold Frame.implantOne; polytime

@[polytime] theorem Frame.polyTime_hollow : PolyTime fun x : Frame × Word => x.1.hollow x.2 := by
  unfold Frame.hollow Frame.implant; polytime

@[polytime] theorem Frame.polyDecidable_valid : PolyDecidable {x : ℕ × Frame | x.2.Valid x.1} := by
  have (n : ℕ) (T : Frame) : T.Valid n ↔ OnStrands 0 n T.1 ∧ 0 ∈ T.2 ∧ n ∈ T.2 ∧ ∀ c ∈ T.2, c ≤ n :=
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  simp only [this]
  polytime

end BraidConjugacy
