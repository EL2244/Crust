import UnconditionalEncryption.Construction
import UnconditionalEncryption.Lookups
import UnconditionalEncryption.Size.Cheap

/-!
# A party computes its cells with a constant number of gates for each bit of the public key

A party needs one cell out of each block of `H` cells. Multiplexers pick out the look-ups of these cells. This leaves a
fraction `1 / H` of the look-ups of each database, which is few enough for multiselection.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Fintype Matrix
set_option synthInstance.maxSize 2048

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {k H N ν : α → ℕ} {Block Cell Coins Q : α → Type}
  [∀ a, Coded (Block a)] [∀ a, Fintype (Block a)] [∀ a, Coded (Cell a)] [∀ a, Fintype (Cell a)]
  [∀ a, Bits (Coins a)] [∀ a, Coded (Idx (Coins a))] [∀ a, Coded (Q a)] [∀ a, Fintype (Q a)]
  {cell : ∀ a, Block a → Fin (H a) → Cell a} {choice : ∀ a, Coins a → Block a → Fin (H a)}

/-! ## Selecting one cell of each block -/

/-- The `N` cells are arranged in blocks of `H`. From a party's coins, `O(N ν)` gates mark one cell in each block. -/
structure OnePerBlock (e : α → Tree) (cell : ∀ a, Block a → Fin (H a) → Cell a)
    (choice : ∀ a, Coins a → Block a → Fin (H a)) (N ν : α → ℕ) : Prop where
  blocks : Listed e Block
  H_ptime : PTime e H
  cell_ptime : PTime e cell
  card_eq : ∀ a, card (Block a) * H a = N a
  marks : Cheap e (fun a c β => (Pi.single (choice a c β) 1 : Str (H a))) fun a => N a * ν a

omit [∀ a, Fintype (Cell a)] in
theorem OnePerBlock.pull (h : OnePerBlock e cell choice N ν) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    OnePerBlock e' (fun a => cell (φ a)) (fun a => choice (φ a)) (fun a => N (φ a)) fun a => ν (φ a) :=
  ⟨h.blocks.pull φ hφ, h.H_ptime.pull φ hφ, h.cell_ptime.pull φ hφ, fun a => h.card_eq (φ a), h.marks.pull φ hφ⟩

/-- If every cell carries `O(ν)` bits, then `O(N ν)` gates select those of the marked cells. -/
theorem OnePerBlock.cheap (h : OnePerBlock e cell choice N ν) (W : α → Type) [∀ a, Bits (W a)] [∀ a, Coded (Idx (W a))]
    [∀ a, AddCommGroup (W a)] [∀ a, LinearBits (W a)] (hW : Listed e fun a => Idx (W a)) (C : ℕ)
    (le : ∀ a, len (W a) ≤ C * ν a) :
    Cheap e (fun a (x : (Cell a → W a) × Coins a) β => x.1 (cell a β (choice a x.2 β))) fun a => N a * ν a := by
  have cell_ptime := h.cell_ptime
  have multiplexers := ((cheap_select (.fin h.H_ptime) hW).each h.blocks fun _ => le_rfl).mono_const
    (t := fun a => N a * ν a) C fun a => by
      rw [Fintype.card_fin, ← mul_assoc, h.card_eq, mul_left_comm]
      exact Nat.mul_le_mul_left _ (le a)
  have wired := multiplexers.on
    fun a (x : (Block a → Fin (H a) → F2) × (Cell a → W a)) β => (x.1 β, fun i => x.2 (cell a β i))
  have selected := wired.comp ((h.marks.on fun a (x : (Cell a → W a) × Coins a) => x.2).pair (.wires fun a x => x.1))
  exact selected.congr fun a x => funext fun β => (select_single (choice a x.2 β) fun i => x.1 (cell a β i)).symm

/-! ## The look-ups of one word length -/

namespace Layout

/-- Execution number `i` of group `γ`. -/
def member {k : ℕ} (Λ : Layout k) (γ : Fin Λ.groups) (i : Fin Λ.groupSize) : Fin k := (γ.mkDivMod i).cast Λ.split

/-- The number of an execution within its group. -/
def index {k : ℕ} (Λ : Layout k) (i : Fin k) : Fin Λ.groupSize := (i.cast Λ.split.symm).modNat

theorem member_group_index {k : ℕ} (Λ : Layout k) (i : Fin k) : Λ.member (Λ.group i) (Λ.index i) = i := by
  simp [member, group, index]

/-- The numbers of the layout are computed in polynomial time. A cell has `ν` bits of words, a group has as many look-ups as
addresses, and a fraction `1 / H` of them is few enough for multiselection. -/
structure Computed (e : α → Tree) (Λ : ∀ a, Layout (k a)) (H N ν : α → ℕ) : Prop where
  w : PTime e fun a => (Λ a).w
  v : PTime e fun a => (Λ a).v
  perCell : PTime e fun a => (Λ a).perCell
  groups : PTime e fun a => (Λ a).groups
  groupSize : PTime e fun a => (Λ a).groupSize
  addresses : PBound e fun a => 2 ^ (Λ a).v
  v_pos : ∀ a, 1 ≤ (Λ a).v
  v_le : ∀ a, (Λ a).v ≤ 2 * (Λ a).w
  sparse : ∀ a, (Λ a).v ^ 5 ≤ H a
  perCell_eq : ∀ a, (Λ a).perCell * (Λ a).w = ν a
  groupSize_eq : ∀ a, (Λ a).groupSize * (N a * (Λ a).perCell) = 2 ^ (Λ a).v

variable {Λ : ∀ a, Layout (k a)} (h : Computed e Λ H N ν)
include h

/-- Fetching the words at a fraction `1 / H` of the addresses, in all groups. -/
theorem Computed.fetch (hQ : Listed e Q) (few : ∀ a, card (Q a) * H a = N a * (Λ a).perCell) :
    Cheap e (fun a (x : (Fin (Λ a).groups → (Λ a).Database) × (Fin (k a) → Q a → Str (Λ a).v)) i q =>
      x.1 ((Λ a).group i) (x.2 i q)) fun a => k a * (N a * ν a) := by
  obtain ⟨C, multiselect⟩ := multiselection
  have groupSize := h.groupSize
  have oneGroup : Cheap e (fun a (x : (Λ a).Database × (Fin (Λ a).groupSize × Q a → Str (Λ a).v)) i => x.1 (x.2 i))
      fun a => 2 ^ (Λ a).v * (Λ a).w := by
    refine ⟨C, multiselect α e _ _ _ h.v h.w h.addresses ((Listed.fin groupSize).prod hQ) fun a => ⟨h.v_pos a, ?_⟩⟩
    rw [← h.groupSize_eq, ← few, card_prod, Fintype.card_fin, mul_assoc]
    gcongr
    exact h.sparse a
  have allGroups := oneGroup.each (t := fun a => k a * (N a * ν a)) (.fin h.groups) fun a => le_of_eq <|
    calc _ = (Λ a).groups * (Λ a).groupSize * (N a * ((Λ a).perCell * (Λ a).w)) := by
          rw [Fintype.card_fin, ← h.groupSize_eq]; ring
      _ = _ := by rw [(Λ a).split, h.perCell_eq]
  have gathered := allGroups.on (fun a (x : (Fin (Λ a).groups → (Λ a).Database) × (Fin (k a) → Q a → Str (Λ a).v)) γ =>
    (x.1 γ, fun p => x.2 ((Λ a).member γ p.1) p.2)) (by unfold member Fin.mkDivMod; ptime)
  refine ((Cheap.wires (fun a (y : Fin (Λ a).groups → Fin (Λ a).groupSize × Q a → Str (Λ a).w) i q =>
    y ((Λ a).group i) ((Λ a).index i, q)) (by unfold group index Fin.divNat Fin.modNat; ptime)).comp gathered).congr fun a x => ?_
  simp only [member_group_index]

/-- The part of the marked cells that comes from this word length. -/
theorem Computed.cells (hk : PTime e k) (marked : OnePerBlock e cell choice N ν) :
    Cheap e (fun a (x : (Λ a).Data (Cell a) × (Fin (k a) → Coins a)) i β =>
      (Λ a).cell x.1 (i, cell a β (choice a (x.2 i) β))) fun a => k a * (N a * ν a) := by
  have perCell := h.perCell
  have v := h.v
  have w := h.w
  -- Select the look-ups of the marked cells.
  have lookups := ((marked.cheap (fun a => Fin (Λ a).perCell → (Λ a).Lookup) (by ptime) 3 fun a => by
    have := h.v_le a
    simp only [← h.perCell_eq, len_fun, len_prod, len_F2, Fintype.card_fin]
    nlinarith).each (t := fun a => k a * (N a * ν a)) (.fin hk) (by simp)).on
      fun a (x : (Λ a).Data (Cell a) × (Fin (k a) → Coins a)) i => (fun c j => x.1.2 ((i, c), j), x.2 i)
  -- Fetch their words.
  have words := ((h.fetch (marked.blocks.prod (.fin perCell)) fun a => by
    rw [← marked.card_eq, card_prod, Fintype.card_fin]; ring).on
      fun a (x : (Fin (Λ a).groups → (Λ a).Database) × (Fin (k a) → Block a → Fin (Λ a).perCell → (Λ a).Lookup)) =>
        (x.1, fun i q => (x.2 i q.1 q.2).1)).comp
      ((Cheap.wires fun a (x : (Λ a).Data (Cell a) × (Fin (k a) → Coins a)) => x.1.1).pair lookups)
  -- Add up the answers.
  have oneCell := ((cheap_sum (.fin perCell)).mono (t := ν) fun a => by
    have := h.v_pos a
    have := h.v_le a
    rw [← h.perCell_eq, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (by omega)).comp
      ((cheap_dotProduct (.fin w)).each (.fin perCell) fun a => by simp [h.perCell_eq])
  have allCells := (oneCell.each (t := fun a => N a * ν a) marked.blocks fun a => by
    rw [← marked.card_eq]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ((Nat.pow_pos (h.v_pos a)).trans_le (h.sparse a)))).each
      (t := fun a => k a * (N a * ν a)) (.fin hk) (by simp)
  exact (allCells.on fun a (x : (Fin (k a) → Block a × Fin (Λ a).perCell → Str (Λ a).w) ×
    (Fin (k a) → Block a → Fin (Λ a).perCell → (Λ a).Lookup)) i β j => (x.1 i (β, j), (x.2 i β j).2)).comp (words.pair lookups)

end Layout
end UnconditionalEncryption
