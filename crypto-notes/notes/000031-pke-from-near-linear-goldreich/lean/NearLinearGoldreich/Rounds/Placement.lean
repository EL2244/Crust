import NearLinearGoldreich.Rounds.Shape
import ThreeXors.Pads.Splitting.MovingWindows
import NearLinearGoldreich.Update

/-! # Reading an entry of the matrix from a point (Section 9.5)

The address and the blocks are read from disjoint sets of coordinates that move with the point. Everything else goes into the
rest of the row. A change of the point inside one of the sets changes only what is read from that set. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Rounds
open Finset Function Pke Pke.BiasedNoise.Node

/-- A rule with one set for each short block, one for each long block, and the paper's two sets Z₀ and Z₁. The address is read
from Z₁. -/
structure Placement (L : Layout) (ι : Type) (N : ℕ) : Type where
  window : (ι × Fin L.T) ⊕ (ι × Fin L.T') ⊕ Fin 2 → V N → Finset (Fin N)
  (read used : Finset (Fin N))
  rule : IsRule read used window
  apart : Disjoint read used
  /-- The coordinates in which the sets of the short blocks lie. -/
  shortAt : Fin L.f → Fin N
  /-- The same for the long blocks. -/
  longAt : Fin L.f' → Fin N
  short_covers : ∀ k x, ∀ c ∈ window (.inl k) x, ∃ j, shortAt j = c
  long_covers : ∀ k x, ∀ c ∈ window (.inr (.inl k)) x, ∃ j, longAt j = c

namespace Placement
variable {L : Layout} {ι E : Type} {N : ℕ} (P : Placement L ι N)

/-- The point x on the set number k, with zeros elsewhere. -/
def piece (k : (ι × Fin L.T) ⊕ (ι × Fin L.T') ⊕ Fin 2) (x : V N) : V N := fun c => if c ∈ P.window k x then x c else 0

open Classical in
/-- The point x with zeros on all the sets. -/
def outside (x : V N) : V N := fun c => if ∃ k, c ∈ P.window k x then 0 else x c

def blocks (x : V N) (i : ι) : L.Row :=
  (fun l j => P.piece (.inl (i, l)) x (P.shortAt j), fun l j => P.piece (.inr (.inl (i, l))) x (P.longAt j))

/-- The address and the row that table number a reads at the point x. -/
def entry (a : E) (x : V N) : V N × FullRow L ι (E × V N × V N) :=
  (P.piece (.inr (.inr 1)) x, P.blocks x, a, P.piece (.inr (.inr 0)) x, P.outside x)

variable {P} {k : (ι × Fin L.T) ⊕ (ι × Fin L.T') ⊕ Fin 2} {x x' : V N} {a a' : E}

/-- The row determines the coordinates that no set can contain. -/
theorem eq_of_row (same : (P.entry a x).2 = (P.entry a' x').2) {c : Fin N} (hc : c ∉ P.used) : x c = x' c := by
  have kept (x : V N) : P.outside x c = x c := ite_eq_right fun ⟨k, mem⟩ => hc (P.rule.subset k x mem)
  rw [← kept x, ← kept x']
  exact congrArg (·.2.2.2 c) same

/-- So the array consists of distinct entries of the matrix. -/
theorem entry_injective : Injective fun p : E × V N => P.entry p.1 p.2 := by
  rintro ⟨a, x⟩ ⟨a', x'⟩ (same : P.entry a x = P.entry a' x')
  have windows (k) : P.window k x' = P.window k x :=
    P.rule.reads k _ _ fun c hc => (eq_of_row (congrArg Prod.snd same) (disjoint_left.1 P.apart hc)).symm
  refine Prod.ext (congrArg (·.2.2.1) same) (funext fun c => ?_)
  by_cases inside : ∃ k, c ∈ P.window k x
  · obtain ⟨k, mem⟩ := inside
    suffices P.piece k x c = P.piece k x' c by simpa only [piece, windows, mem, ite_true] using this
    rcases k with k | k | k
    · obtain ⟨j, rfl⟩ := P.short_covers k x c mem
      exact congrArg (fun u => (u.2.1 k.1).1 k.2 j) same
    · obtain ⟨j, rfl⟩ := P.long_covers k x c mem
      exact congrArg (fun u => (u.2.1 k.1).2 k.2 j) same
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      exacts [congrArg (·.2.2.2.1 c) same, congrArg (·.1 c) same]
  · have : P.outside x c = P.outside x' c := congrArg (·.2.2.2.2 c) same
    simpa only [outside, windows, inside, ite_false] using this

theorem unchanged (near : ∀ c ∉ P.window k x, x c = x' c) : P.outside x = P.outside x' ∧ ∀ k' ≠ k, P.piece k' x = P.piece k' x' := by
  have windows (k') : P.window k' x' = P.window k' x :=
    P.rule.reads k' _ _ fun c hc => (near c fun mem => disjoint_left.1 P.apart hc (P.rule.subset k x mem)).symm
  refine ⟨funext fun c => ?_, fun k' ne => funext fun c => ?_⟩
  · by_cases inside : ∃ k, c ∈ P.window k x
    · simp only [outside, windows, inside, ite_true]
    · simp only [outside, windows, inside, ite_false, near c fun mem => inside ⟨k, mem⟩]
  · by_cases mem : c ∈ P.window k' x
    · simp only [piece, windows, mem, ite_true, near c (disjoint_left.1 (P.rule.disjoint x k' k ne) mem)]
    · simp only [piece, windows, mem, ite_false]

/-- The address and the blocks are blind to Z₀. -/
theorem free_address : Free (P.window (.inr (.inr 0))) fun x => ((P.entry a x).1, P.blocks x) := fun x x' near => by
  obtain ⟨-, pieces⟩ := unchanged near
  unfold entry blocks
  simp [pieces]

/-- The row is blind to Z₁. -/
theorem free_row : Free (P.window (.inr (.inr 1))) fun x => (P.entry a x).2 := fun x x' near => by
  obtain ⟨outside, pieces⟩ := unchanged near
  unfold entry blocks
  simp [pieces, outside]

variable [DecidableEq ι]

theorem free_shortPlayer (i : ι) (l : Fin L.T) : Free (P.window (.inl (i, l))) fun x => shortPlayer i l (P.entry a x) := fun x x' near => by
  obtain ⟨outside, pieces⟩ := unchanged near
  have others : update (P.blocks x) i 0 = update (P.blocks x') i 0 := update_eq_update.2 fun j ne => by simp [blocks, pieces, ne]
  have own : update (P.blocks x i).1 l 0 = update (P.blocks x' i).1 l 0 := update_eq_update.2 fun j ne => by simp [blocks, pieces, ne]
  simp only [shortPlayer, withoutShort, withBlocks, entry, others, own, outside]
  simp [blocks, pieces]

theorem free_longPlayer (i : ι) (l : Fin L.T') : Free (P.window (.inr (.inl (i, l)))) fun x => longPlayer i l (P.entry a x) := fun x x' near => by
  obtain ⟨outside, pieces⟩ := unchanged near
  have others : update (P.blocks x) i 0 = update (P.blocks x') i 0 := update_eq_update.2 fun j ne => by simp [blocks, pieces, ne]
  have own : update (P.blocks x i).2 l 0 = update (P.blocks x' i).2 l 0 := update_eq_update.2 fun j ne => by simp [blocks, pieces, ne]
  simp only [longPlayer, withoutLong, withBlocks, entry, others, own, outside]
  simp [blocks, pieces]

end Placement
end NearLinearGoldreich.Rounds
