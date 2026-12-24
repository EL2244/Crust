import RandomizedEncodings.Stacking.Layout
import RandomizedEncodings.Calls.Kinds

/-!
# Stacking the tables, and getting them back (Figure 2)

Every copy runs an encoder on its own input string. The run has one table for each call in `K` and each list of `b`
symbols. For each call and each list of `4 b²` symbols there is a cube, and each of its cells holds the sum of one entry
from each direction. The decoder gets the input strings of the opened copies, and the useful cells. Both move with the
values `x` of the symbols. It subtracts the opened entries, and is left with the wanted entries of the closed copies.

Everything is done `ν` times, once for each bit of a share.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity Finset

/-- `entry str j c s` is the entry `c` of the table `j` of the run on the input string `str`. It may also depend on the
difference `s` between `c` and the address, which is used to hide the state. -/
abbrev Entries (b : ℕ) (Ω K In : Type) : Type := (In → F2) → K × (Fin b → Ω) → (Fin b → F2) → (Fin b → F2) → F2

variable {b k ν : ℕ} {Ω K In : Type}

/-- The entry at the difference `s` from the address. The wanted entry is the one with `s = 0`. -/
def entryAt (entry : Entries b Ω K In) (x : Ω → F2) (str : In → F2) (j : K × (Fin b → Ω)) (s : Fin b → F2) : F2 :=
  entry str j (s + fun l => x (j.2 l)) s

namespace Layout

variable (L : Layout b k)

/-- A bucket is a direction, with a symbol for each coordinate across it. -/
abbrev Bucket (Ω : Type) : Type := Fin L.dirs × (Fin L.rest → Ω)

/-- The copies in a bucket. -/
abbrev Copy : Type := Fin L.rest → F2

/-- The opened and the closed copies of a bucket, when the symbols have the values `x`. -/
def copy (x : Ω → F2) (β : L.Bucket Ω) (j : Fin L.opened ⊕ Fin L.closed) : L.Copy :=
  L.offset β.1 j + fun l => x (β.2 l)

/-- The cell `c` of a cube, at the difference `s` from the address. -/
def cell (entry : Entries b Ω K In) (strings : L.Bucket Ω → L.Copy → In → F2) (cube : K × (Position b → Ω))
    (c s : Position b → F2) : F2 :=
  ∑ i, entry (strings (i, L.across i cube.2) (L.across i c)) (cube.1, L.along i cube.2) (L.along i c) (L.along i s)

/-- The results: bits of opened input strings, and useful cells. -/
abbrev Result (ν : ℕ) (Ω K In : Type) : Type :=
  (L.Bucket Ω × In) × Fin ν × Fin L.opened ⊕ (K × (Position b → Ω)) × Fin ν × L.Useful

/-- What the decoder gets. -/
def view (entry : Entries b Ω K In) (x : Ω → F2) (strings : Fin ν → L.Bucket Ω → L.Copy → In → F2) :
    L.Result ν Ω K In → F2
  | .inl ((β, pos), l, o) => strings l β (L.copy x β (.inl o)) pos
  | .inr (cube, l, σ) => L.cell entry (strings l) cube (L.spot σ + fun l => x (cube.2 l)) (L.spot σ)

/-- The input string of an opened copy, read from the results. -/
def openedString (w : L.Result ν Ω K In → F2) (l : Fin ν) (β : L.Bucket Ω) (o : Fin L.opened) : In → F2 :=
  fun pos => w (.inl ((β, pos), l, o))

/-- A useful cell, less the entries of the opened copies in it. The decoder computes these by `known`. -/
def clean (known : Entries b Ω K In) (x : Ω → F2) (w : L.Result ν Ω K In → F2) (l : Fin ν)
    (cube : K × (Position b → Ω)) (σ : L.Useful) : F2 :=
  w (.inr (cube, l, σ)) + ∑ i ∈ univ.erase σ.1,
    entryAt known x (L.openedString w l (i, L.across i cube.2) (L.exists_meet σ i).choose) (cube.1, L.along i cube.2)
      (L.along i (L.spot σ))

/-- The results of the run of a closed copy. -/
def unstack (known : Entries b Ω K In) (x : Ω → F2) (w : L.Result ν Ω K In → F2) (l : Fin ν) (β : L.Bucket Ω)
    (u : Fin L.closed) (j : K × (Fin b → Ω)) : F2 :=
  L.clean known x w l (j.1, L.join β.1 j.2 β.2) (β.1, u)

/-- A decoder that can compute the unwanted entries of a run from its input string gets the wanted entries of all
closed copies. -/
theorem unstack_view {entry known : Entries b Ω K In} {x : Ω → F2}
    (hknown : ∀ str j s, s ≠ 0 → entryAt known x str j s = entryAt entry x str j s)
    (strings : Fin ν → L.Bucket Ω → L.Copy → In → F2) (l : Fin ν) (β : L.Bucket Ω) (u : Fin L.closed)
    (j : K × (Fin b → Ω)) :
    L.unstack known x (L.view entry x strings) l β u j = entryAt entry x (strings l β (L.copy x β (.inr u))) j 0 := by
  have cleaned (cube : K × (Position b → Ω)) (σ : L.Useful) : L.clean known x (L.view entry x strings) l cube σ =
      entryAt entry x (strings l (σ.1, L.across σ.1 cube.2)
        (L.across σ.1 (L.spot σ) + fun l => x (L.across σ.1 cube.2 l))) (cube.1, L.along σ.1 cube.2)
        (L.along σ.1 (L.spot σ)) := by
    rw [clean, view, cell, ← add_sum_erase _ _ (mem_univ σ.1), add_assoc, ← sum_add_distrib, sum_eq_zero, add_zero]
    · rfl
    · intro i hi
      rw [hknown _ _ _ (L.along_spot_ne_zero σ (ne_of_mem_erase hi))]
      unfold openedString
      simp only [view, copy]
      rw [(L.exists_meet σ i).choose_spec (ne_of_mem_erase hi)]
      exact CharTwo.add_self_eq_zero _
  simp only [unstack, cleaned, spot, along_join, across_join, copy]

/-! ## Depth

Below, `p` bounds the dimension of the cube. -/

variable {X : Type} {S : Set (X → F2)} {e p : ℕ} {x : X → Ω → F2} {entry : X → Entries b Ω K In}

theorem dirs_le (hp : 4 * b ^ 2 ≤ p) : L.dirs ≤ 2 ^ p :=
  calc L.dirs ≤ 2 ^ k * (2 * L.dirs) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
    _ ≤ 2 ^ p := L.dirs_eq ▸ Nat.pow_le_pow_right two_pos (by have := L.add_rest; omega)

theorem view_depth (hp : 4 * b ^ 2 ≤ p) {strings : X → Fin ν → L.Bucket Ω → L.Copy → In → F2}
    (hx : ∀ ω, HasDepth S e fun z => x z ω) (hstr : ∀ l β ζ pos, HasDepth S e fun z => strings z l β ζ pos)
    (hentry : ∀ l β ζ j c s, HasDepth S e fun z => entry z (strings z l β ζ) j c s) (j : L.Result ν Ω K In) :
    HasDepth S (e + 3 * p) fun z => L.view (entry z) (x z) (strings z) j := by
  have := L.add_rest
  obtain ⟨⟨β, pos⟩, l, o⟩ | ⟨cube, l, σ⟩ := j
  · exact (HasDepth.select (p := p) (address := fun z l => x z (β.2 l))
      (f := fun t z => strings z l β (L.offset β.1 (.inl o) + t) pos) (by rw [Nat.card_fin]; omega)
      (fun _ => hx _) fun _ => hstr _ _ _ _).mono (by omega)
  · exact (HasDepth.select (p := p) (d := e + p) (address := fun z l => x z (cube.2 l))
      (f := fun t z => L.cell (entry z) (strings z l) cube (L.spot σ + t) (L.spot σ)) ((card_position b).trans_le hp)
      (fun _ => (hx _).mono (by omega))
      fun _ => .sum_univ (by simpa using L.dirs_le hp) fun _ => hentry _ _ _ _ _ _).mono (by omega)

theorem unstack_depth (hp : 4 * b ^ 2 ≤ p) {w : X → L.Result ν Ω K In → F2}
    (hx : ∀ ω, HasDepth S e fun z => x z ω) (hw : ∀ j, HasDepth S e fun z => w z j)
    (hentry : ∀ l β o j c s, HasDepth S e fun z => entry z (L.openedString (w z) l β o) j c s)
    (l : Fin ν) (β : L.Bucket Ω) (u : Fin L.closed) (j : K × (Fin b → Ω)) :
    HasDepth S (e + 3 * p + 1) fun z => L.unstack (entry z) (x z) (w z) l β u j := by
  have := L.add_rest
  have term (β o j s) : HasDepth S (e + 2 * p) fun z => entryAt (entry z) (x z) (L.openedString (w z) l β o) j s :=
    HasDepth.select (address := fun z l => x z (j.2 l))
      (f := fun t z => entry z (L.openedString (w z) l β o) j (s + t) s) (by rw [Nat.card_fin]; omega)
      (fun _ => hx _) fun _ => hentry _ _ _ _ _ _
  exact ((hw _).mono (by omega)).add ((HasDepth.sum (k := p) ((card_le_univ _).trans (by simpa using L.dirs_le hp))
    fun _ _ => term _ _ _ _).mono (by omega))

end Layout

/-! ## The view consists of shift calls -/

variable {Y W : Type} [Fintype W]

/-- Two functionalities side by side. -/
def both {ι κ : Type} (A : Functionality Y ι) (A' : Functionality Y κ) : Functionality Y (ι ⊕ κ) :=
  {a | (fun y i => a y (.inl i)) ∈ A ∧ (fun y j => a y (.inr j)) ∈ A'}

/-- For each `α`, a batch of `ν` shift calls whose address consists of the symbols `ω α`. -/
def batches {A P S : Type} (q : Ω → Y → F2) (ν : ℕ) (ω : A → P → Ω) (s : A → S → P → F2) (γ : S → W → F2) :
    Functionality Y (A × Fin ν × S) :=
  {a | ∀ α, (fun y j => a y (α, j)) ∈ shifts (Fin ν) (fun y l => q (ω α l) y) (s α) γ}

/-- The shift calls that deliver the opened input strings, and those that deliver the useful cells. -/
def Layout.shiftCalls (L : Layout b k) (q : Ω → Y → F2) (ν : ℕ) (K In : Type) (γ : L.Useful → W → F2) :
    Functionality Y (L.Result ν Ω K In) :=
  both (batches q ν (fun α => α.1.2) (fun α o => L.offset α.1.1 (.inl o)) fun _ (_ : Unit) => 1)
    (batches q ν (fun cube => cube.2) (fun _ => L.spot) γ)

theorem Layout.view_mem (L : Layout b k) (q : Ω → Y → F2) (μ : Ω → F2) {entry : Entries b Ω K In}
    {γ : L.Useful → W → F2}
    (hγ : ∀ strings cube c, ∃ z : W → F2, ∀ σ, L.cell entry strings cube c (L.spot σ) = ∑ l, γ σ l * z l)
    (strings : Fin ν → L.Bucket Ω → L.Copy → In → F2) :
    (fun y => L.view entry (fun ω => q ω y + μ ω) strings) ∈ L.shiftCalls q ν K In γ := by
  choose z hz using hγ
  refine ⟨fun α => ⟨fun l _ c => strings l α.1 (c + fun l => μ (α.1.2 l)) α.2, fun y l o => ?_⟩,
    fun cube => ⟨fun l w c => z (strings l) cube (c + fun l => μ (cube.2 l)) w, fun y l σ => ?_⟩⟩
  · simp only [Fintype.sum_unique, one_mul, add_assoc]
    rfl
  · simp only [← hz, add_assoc]
    rfl

end RandomizedEncodings.Stacking
