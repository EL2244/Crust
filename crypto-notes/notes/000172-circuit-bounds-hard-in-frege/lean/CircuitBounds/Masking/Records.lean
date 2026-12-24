import CircuitBounds.Masking.Values
import CircuitBounds.Switching.Cells
import CircuitBounds.Switching.Queries
/-!
# One index is enough to make the restriction random

Fix the strings of all indices but `i`, and those of the earlier sites. The share of index `i` then amounts to the pointer.
Given the pointer, each bit in the record of a cell amounts to one bit of the noise or the pads of index `i`. So the string
and the record of a block determine each other, and one cell can be read with few queries.
-/
noncomputable section
namespace CircuitBounds.Masking
open Switching
variable {n q m : ℕ} {U : SeededCircuit n}

/-- The tag of a cell lists the tags of its two edges. -/
abbrev Tag (q : ℕ) := Fin 2 → Lane q → Bool

/-- A string has as many bits as a record. -/
def stringEquivBlock (q m : ℕ) : (Bit q m → Bool) ≃ Block (Pos m) (Tag q) where
  toFun s := (fun b => s (.inl b), fun σ => (fun e lane => s (.inr (e, some lane, σ)), fun e => s (.inr (e, none, σ))))
  invFun z
    | .inl b => z.1 b
    | .inr (e, some lane, σ) => (z.2 σ).1 e lane
    | .inr (e, none, σ) => (z.2 σ).2 e
  left_inv s := funext fun | .inl _ | .inr (_, some _, _) | .inr (_, none, _) => rfl
  right_inv _ := rfl

namespace Strings
variable (R : Strings U q m) (i : Fin q) (α : Input n) (g : Site U)

/-- The decoys that arrive at the position `σ` along the two edges. -/
def content (σ : Pos m) : Content := fun e => (R.edge α g e).newDecoys (σ - (R.edge α g e).pointer)

/-- **Definition 11.3.** The records of all blocks, as a term that misses the index `i` sees them. -/
def records : Table (Input n × Site U) (Pos m) (Tag q) := fun b =>
  (R.pointer b.1 b.2, fun σ => (fun e => (R.edge b.1 b.2 e).tag i σ, R.content b.1 b.2 σ))

/-- The record of the cell `σ` is made from the entries `σ + offset` of the noise and the pads of index `i`. -/
def offset (e : Fin 2) : Option (Lane q) → Pos m
  | none => -(R.edge α g e).pointer
  | some lane => shiftAfter ((R.edge α g e).shift lane) i

variable {R i α g} {R' : Strings U q m}

theorem pointer_eq_iff (others : ∀ l ≠ i, R' l = R l) : R'.pointer α g = R.pointer α g ↔ R'.share α g i = R.share α g i :=
  Finset.sum_eq_sum_iff_single (Finset.mem_univ i) fun l _ ne => by unfold share; rw [others l ne]

theorem edge_sameBut (others : ∀ l ≠ i, R' l = R l) (earlier : ∀ g' < g, R' i g' = R i g')
    (share : R'.share α g i = R.share α g i) (e : Fin 2) : (R.edge α g e).SameBut (R'.edge α g e) i := by
  have before (l) : ∀ g' < g, R' l g' = R l g' := by
    by_cases own : l = i
    exacts [own ▸ earlier, fun _ _ => by rw [others l own]]
  have shares (l) : R'.share α g l = R.share α g l := by
    by_cases own : l = i
    exacts [own ▸ share, by unfold Strings.share; rw [others l own]]
  exact ⟨(source_congr before α e).1, by simp only [edge, shares], (source_congr before α e).2,
    fun l ne => funext fun δ => congrFun (congrFun (others l ne) g) _, fun l ne => by simp only [edge, others l ne]⟩

theorem offset_congr {e : Fin 2} (same : (R.edge α g e).SameBut (R'.edge α g e) i) (row : Option (Lane q)) :
    R'.offset i α g e row = R.offset i α g e row := by
  unfold offset Edge.pointer Edge.shift
  rw [same.sourceShare, same.targetShare]

/-- Given the pointer, the record of a cell and one bit of each row of the string determine each other. -/
theorem cell_eq_iff (same : ∀ e, (R.edge α g e).SameBut (R'.edge α g e) i) (σ : Pos m) :
    (R'.records i (α, g)).2 σ = (R.records i (α, g)).2 σ ↔ ∀ e row,
      R' i g (α, .inr (e, row, σ + R.offset i α g e row)) = R i g (α, .inr (e, row, σ + R.offset i α g e row)) := by
  have pointers (e) : (R'.edge α g e).pointer = (R.edge α g e).pointer := by
    rw [Edge.pointer, (same e).targetShare, Edge.pointer]
  have noise (e) : σ + R.offset i α g e none = σ - (R.edge α g e).pointer := (sub_eq_add_neg _ _).symm
  have contents (e) : R'.content α g σ e = (R'.edge α g e).newDecoys (σ - (R.edge α g e).pointer) := by
    rw [content, pointers]
  constructor
  · intro equal e row
    have decoy := (contents e).symm.trans (congrFun (congrArg Prod.snd equal) e)
    cases row with
    | none => rw [noise]; exact ((same e).newDecoys_eq_iff _).1 decoy
    | some lane => exact ((same e).tag_eq_iff decoy lane).1 (congrFun (congrFun (congrArg Prod.fst equal) e) lane)
  · intro bits
    have decoy (e) := ((same e).newDecoys_eq_iff (σ - (R.edge α g e).pointer)).2 (by rw [← noise]; exact bits e none)
    exact Prod.ext (funext fun e => funext fun lane => ((same e).tag_eq_iff (decoy e) lane).2 (bits e (some lane)))
      (funext fun e => (contents e).trans (decoy e))

/-- **Lemma 11.5.** Whatever the strings of the other indices are, each string of the index `i` makes the record of its
block uniform, and the record of one cell is found with `m + 4q + 6` queries to that string. -/
theorem records_are_fresh (R : Strings U q m) (i : Fin q) {queries : ℕ} (enough : m + (4 * q + 6) ≤ queries) :
    FreshRecords (fun r => records (Function.update R i r) i) queries := by
  intro r α g
  -- `T s` gives the site `g` the string `s`.
  obtain ⟨T, others, earlier, own⟩ : ∃ T : (Bit q m → Bool) → Strings U q m,
      (∀ s, ∀ l ≠ i, T s l = R l) ∧ (∀ s, ∀ g' < g, T s i g' = r g') ∧ ∀ s p, T s i g p = s p.2 :=
    ⟨fun s => Function.update R i (Function.update r g fun p => s p.2), fun _ _ ne => by simp [ne],
      fun _ _ lt => by simp [lt.ne], by simp⟩
  have shares (s) : (T s).share α g i = fun b => s (.inl b) := funext fun _ => own s _
  have pointer (s s') : (T s').pointer α g = (T s).pointer α g ↔ (fun b => s' (.inl b)) = fun b => s (.inl b) := by
    rw [pointer_eq_iff fun l ne => (others s' l ne).trans (others s l ne).symm, shares, shares]
  have same (s s' : Bit q m → Bool) (equal : (fun b => s' (.inl b)) = fun b => s (.inl b)) :
      ∀ e, ((T s).edge α g e).SameBut ((T s').edge α g e) i :=
    edge_sameBut (fun l ne => (others s' l ne).trans (others s l ne).symm)
      (fun g' lt => (earlier s' g' lt).trans (earlier s g' lt).symm) (by rwa [shares, shares])
  refine ⟨fun s => (T s).records i (α, g), fun r' before => ?_, law_bijective ?_, fun σ => ?_⟩
  · -- The record depends on no other string.
    have rest (l) (ne : l ≠ i) : Function.update R i r' l = T (fun j => r' g (α, j)) l := by simp [ne, others _ l ne]
    have share : share (Function.update R i r') α g i = (T fun j => r' g (α, j)).share α g i := by
      rw [shares]; unfold share; rw [Function.update_self]
    have same := edge_sameBut rest (fun g' lt => by rw [Function.update_self, before g' lt, earlier _ g' lt]) share
    exact Prod.ext ((pointer_eq_iff rest).2 share)
      (funext fun σ => (cell_eq_iff same σ).2 fun _ _ => by rw [Function.update_self, own])
  · -- It determines the string.
    suffices injective : Function.Injective fun s => (T s).records i (α, g) from
      ⟨injective, (Finite.injective_iff_surjective_of_equiv (stringEquivBlock q m)).1 injective⟩
    intro s' s equal
    have share := (pointer s s').1 (congrArg Prod.fst equal)
    funext j
    rcases j with b | ⟨e, row, τ⟩
    · exact congrFun share b
    · have bit := (cell_eq_iff (same s s' share) (τ - (T s).offset i α g e row)).1
        (congrFun (congrArg Prod.snd equal) _) e row
      rwa [sub_add_cancel, own, own] at bit
  · -- Query the share, and then one bit of each row.
    have : DecidableEq (Bit q m) := Classical.decEq _
    let padded (p : Pos m) : Bit q m → Bool := Sum.elim p fun _ => false
    let bit (p : Pos m) (c : Fin 2 × Option (Lane q)) : Bit q m := .inr (c.1, c.2, σ + (T (padded p)).offset i α g c.1 c.2)
    refine Complexity.HasDecisionTree.mono
      (queries_two_stages (b := 4 * q + 6) (fun s b => s (.inl b)) (Finset.univ.image .inl)
      (fun p => Finset.univ.image (bit p)) (fun _ => Finset.card_image_le.trans (by simp; omega))
      (fun s s' agree => funext fun b => agree _ (by simp)) fun s s' share agree => ?_)
      (le_trans (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _) enough)
    refine Eq.symm (Prod.ext ((pointer s s').2 share.symm) ((cell_eq_iff (same s s' share.symm) σ).2 fun e row => ?_))
    rw [own, own, ← offset_congr (same s (padded fun b => s (.inl b)) rfl e)]
    exact (agree _ (Finset.mem_image_of_mem (bit _) (Finset.mem_univ (e, row)))).symm

end Strings
end CircuitBounds.Masking
