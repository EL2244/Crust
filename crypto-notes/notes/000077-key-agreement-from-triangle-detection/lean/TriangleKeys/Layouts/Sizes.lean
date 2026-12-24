import TriangleKeys.Definitions.Layouts
import TriangleKeys.Protocol.Field

/-!
# The sizes of a layout's tables

If there are `Q = Õ(n ^ q)` tuples of blocks and an instance has `B = Õ(n ^ ν)` entries, then there are at most `B` indices,
and an input has at most `QB` entries (Definition 8.2).
-/

namespace TriangleKeys
open Complexity Finset Function

variable {P : Pattern} {Λ : ℕ → Layout P} {m : Model} {q ν γ a b : ℝ}

/-- The part of `HasExponents` that concerns only the dimensions. -/
class Dimensions (Λ : ℕ → Layout P) (q ν : outParam ℝ) : Prop where
  computable : PolyTime fun n : Binary ℕ =>
    ((Λ n.val).blockBits, (Λ n.val).positionBits, (Λ n.val).indexBits, (Λ n.val).selected)
  blocks : SoftO q fun n => Nat.card (∀ p, (Λ n).Block p)
  entries : ∀ f, SoftO ν fun n => Nat.card (∀ p : P.A f, (Λ n).Position p)

theorem HasExponents.dimensions (h : HasExponents m Λ q ν γ) : Dimensions Λ q ν := ⟨h.computable, h.blocks, h.entries⟩

theorem HasExponents.large (h : HasExponents m Λ q ν γ) : Large fun n => 2 ^ (Λ n).indexBits := by
  simpa [Large] using h.indices

theorem card_strings {ι : Type} [Fintype ι] (ℓ : ι → ℕ) : Nat.card (∀ p, Str (ℓ p)) = 2 ^ ∑ p, ℓ p := by
  simp [Nat.card_pi, prod_pow_eq_pow_sum]

/-- The selected bits are among those of the first table. -/
theorem Layout.indexBits_le (Λ : Layout P) : Λ.indexBits ≤ ∑ p : P.A 0, Λ.positionBits p := by
  have le := Fintype.card_le_of_injective (β := Σ p : P.A 0, Fin (Λ.positionBits p))
    (fun j => ⟨⟨_, Λ.selected_mem j⟩, (Λ.selected j).2⟩)
    fun _ _ eq => Λ.selected_injective (congrArg (fun t => (⟨t.1.1, t.2⟩ : Σ p, Fin (Λ.positionBits p))) eq)
  simpa using le

namespace Dimensions

/-- It suffices to know the number of blocks and of positions in each class. -/
theorem of_widths {β α : Fin P.k → ℝ} (block : ∀ p, Width (fun n => (Λ n).blockBits p) (β p))
    (position : ∀ p, Width (fun n => (Λ n).positionBits p) (α p))
    (selected : PolyTime fun n : Binary ℕ => ((Λ n.val).indexBits, (Λ n.val).selected))
    (blocks : ∑ p, β p ≤ q) (entries : ∀ f, ∑ p ∈ P.A f, α p ≤ ν) : Dimensions Λ q ν := by
  have total {ℓ : ℕ → Fin P.k → ℕ} {c : Fin P.k → ℝ} (h : ∀ p, Width (ℓ · p) (c p)) (s : Finset (Fin P.k)) :
      Width (fun n => ∑ p ∈ s, ℓ n p) (∑ p ∈ s, c p) := by
    induction s using Finset.induction_on with
    | empty => exact .const 0
    | insert p s new ih => simpa only [sum_insert new] using Width.add (h := h p) (h' := ih)
  have all {ℓ : ℕ → Fin P.k → ℕ} {c : Fin P.k → ℝ} (h : ∀ p, Width (ℓ · p) (c p)) : PolyTime fun n : Binary ℕ => ℓ n.val :=
    (PTime.pi_const fun p => (h p).polyTime.ptime).polyTime
  refine ⟨((all block).ptime.pair ((all position).ptime.pair selected.ptime)).polyTime, ?_, fun f => ?_⟩
  · simpa only [card_strings] using (total block univ).count.growth.mono blocks
  · simpa only [card_strings, sum_coe_sort] using (total position (P.A f)).count.growth.mono (entries f)

variable [h : Dimensions Λ q ν]
include h

private theorem time_blockBits : PTime enc fun n : Binary ℕ => (Λ n.val).blockBits := h.computable.ptime.fst

private theorem time_positionBits : PTime enc fun n : Binary ℕ => (Λ n.val).positionBits := h.computable.ptime.snd.fst

omit h in
private theorem smaller {ℓ ℓ' : ℕ → ℕ} (h : Width ℓ' a) (time : PTime enc fun n : Binary ℕ => ℓ n.val) (le : ∀ n, ℓ n ≤ ℓ' n) :
    Width ℓ a :=
  .of_polyTime time.polyTime (h.count.growth.of_le fun n => Nat.cast_le.2 (Nat.pow_le_pow_right two_pos (le n)))

theorem allBlockBits : Width (fun n => ∑ p, (Λ n).blockBits p) q :=
  have := time_blockBits (Λ := Λ)
  .of_polyTime (by polytime) (by simpa only [card_strings] using h.blocks)

theorem allPositionBits (f : Fin (P.h + 1)) : Width (fun n => ∑ p : P.A f, (Λ n).positionBits p) ν :=
  have := time_positionBits (Λ := Λ)
  .of_polyTime (by polytime) (by simpa only [card_strings] using h.entries f)

instance blockBits (p : Fin P.k) : Width (fun n => (Λ n).blockBits p) q :=
  have := time_blockBits (Λ := Λ)
  smaller (allBlockBits (Λ := Λ)) (by ptime) fun _ => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p)

instance positionBits (p : Fin P.k) : Width (fun n => (Λ n).positionBits p) ν :=
  have := time_positionBits (Λ := Λ)
  let ⟨f, mem⟩ := P.covers p
  smaller (allPositionBits (Λ := Λ) f) (by ptime) fun n =>
    single_le_sum (f := fun p : P.A f => (Λ n).positionBits p) (fun _ _ => Nat.zero_le _) (mem_univ ⟨p, mem⟩)

instance indexBits : Width (fun n => (Λ n).indexBits) ν :=
  smaller (allPositionBits (Λ := Λ) 0) h.computable.ptime.snd.snd.fst fun n => (Λ n).indexBits_le

/-- The tuples of blocks. -/
instance tuples : Index (fun n => ∀ p, (Λ n).Block p) q := .of_full (by simpa [length_tuple] using allBlockBits (Λ := Λ))

/-- The entries of a table of an instance. -/
instance positions (f : Fin (P.h + 1)) : Index (fun n => ∀ p : P.A f, (Λ n).Position p) ν :=
  .of_full (by simpa [length_tuple] using allPositionBits (Λ := Λ) f)

/-- The entries of a table of an input. -/
instance vertices (f : Fin (P.h + 1)) : Index (fun n => ∀ p : P.A f, (Λ n).Vertex p) (q + ν) := by
  have := time_blockBits (Λ := Λ)
  have some : Width (fun n => ∑ p : P.A f, (Λ n).blockBits p) q :=
    smaller (allBlockBits (Λ := Λ)) (by ptime) fun _ => (sum_coe_sort ..).trans_le (sum_le_sum_of_subset (subset_univ _))
  exact .of_full (by
    simpa [length_tuple, length_pair, sum_add_distrib] using Width.add (h := some) (h' := allPositionBits (Λ := Λ) f))

end Dimensions

/-! ## Reading the selected bits -/

variable {X : ℕ → Type} [∀ n, Written (X n)]

@[locality] theorem Local.selected_eq [h : Dimensions Λ q ν] {p : Fin P.k} {j : ∀ n, X n → Fin (Λ n).indexBits}
    {t : ∀ n, X n → Fin ((Λ n).positionBits p)} (hj : Local b j) (ht : Local b t) :
    Local b fun n x => (Λ n).selected (j n x) = ⟨p, t n x⟩ := by
  have easy : Easy fun n y => if ∃ j, ((Λ n).selected j).1 = p ∧ j.val.pair ((Λ n).selected j).2.val = y then 1 else 0 := by
    refine ⟨?_, 0, fun _ _ => by split_ifs <;> simp⟩
    have all := h.computable.call (e := enc) (x := fun z : Binary ℕ × Binary ℕ => z.1) (by ptime)
    have := all.snd.fst
    have := all.snd.snd.fst
    have := all.snd.snd.snd
    simp only [← Binary.mk.injEq (α := ℕ)]
    ptime
    exact PTime.btime (by unfold Nat.pair; ptime)
  have address := Known.op .pair (LocalNat.finVal hj).known (LocalNat.finVal ht).known
  have known := Known.op easy (.param .size) address
  refine .of_pos (LocalNat.mk known :) fun n x => ?_
  simp [Nat.pos_iff_ne_zero]
  constructor
  · exact fun eq => ⟨j n x, by rw [eq], rfl, by rw [eq]⟩
  · rintro ⟨i, rfl, same, place⟩
    obtain rfl := Fin.ext same
    exact congrArg (Sigma.mk _) (Fin.ext place)

@[locality] theorem Local.index [Dimensions Λ q ν] {y : ∀ n, X n → ∀ p, (Λ n).Position p} (h : Local b y) :
    Local b fun n x => (Λ n).index (y n x) := by
  refine Local.comp (g := fun n => (Λ n).index)
    (.congr (f := fun n x j => ∑ p, ∑ t, if (Λ n).selected j = ⟨p, t⟩ then x p t else 0) (by locality)
      fun n x => funext fun j => ?_) h
  rw [← Fintype.sum_sigma' fun p t => if (Λ n).selected j = ⟨p, t⟩ then x p t else 0]
  simp [Layout.index]

end TriangleKeys
