import NashFromLpn.Boxes.Ideal
import NashFromLpn.Line.Pebbling
import Shared.Complexity.Bits.Basic
import Shared.Complexity.Bits.Binary

/-!
# Snapshots of the walk (Section 8.3)

A vertex is a step number together with registers for the combinations that are held at that step. Anyone can check it by trying
these combinations on their boxes. If each box opens for one combination only, then there is exactly one valid vertex for each
step number, and the steps of the walk lead from each to the next.
-/

noncomputable section
namespace NashFromLpn.Walk
open Complexity Cryptography

variable {d u : ℕ} {p q : Node}

/-- Each depth has two registers, one for a node that ends in 0 and one for a node that ends in 1. The root uses only one. -/
abbrev Registers (d : ℕ) : Type := Fin (d + 1) × F2 → Str d

/-- A step number in binary, and the registers. -/
abbrev Vertex (d : ℕ) : Type := Str (2 * d + 1) × Registers d

/-- The register that belongs to the node `p`. -/
def slot (d : ℕ) (p : Node) : Fin (d + 1) × F2 := (⟨min p.length d, by omega⟩, p.getLastD 0)

/-- Pebbled nodes never compete for a register. -/
theorem slot_injOn (hp : p ∈ config d u) (hq : q ∈ config d u) (same : slot d p = slot d q) : p = q := by
  obtain ⟨depth, last⟩ : p.length = q.length ∧ p.getLastD 0 = q.getLastD 0 := by
    simpa [slot, length_le_of_mem_config hp, length_le_of_mem_config hq] using same
  rcases p.eq_nil_or_concat with rfl | ⟨p, b, rfl⟩
  · exact (List.length_eq_zero_iff.1 depth.symm).symm
  rcases q.eq_nil_or_concat with rfl | ⟨q, c, rfl⟩
  · exact List.length_eq_zero_iff.1 depth
  simp only [List.concat_eq_append] at hp hq depth last ⊢
  rw [same_parent hp hq (by simpa using depth), show b = c by simpa using last]

/-! ## The three maps (Definition 8.3) -/

section
variable (boxes : Boxes d) (v : Vertex d)

/-- The update at `p` opens the two boxes below `p`, and adds what they return into the register of `p`. -/
def update (p : Node) (W : Registers d) : Registers d :=
  W + Pi.single (slot d p) (combination (fun q => (boxes q (W (slot d q))).2) p)

/-- The register of each pebbled node opens its box, and all other registers are empty. -/
def Valid : Prop :=
  num v.1 ≤ steps d ∧ (∀ p ∈ config d (num v.1), (boxes p (v.2 (slot d p))).1 = 1) ∧
    ∀ r, (∀ p ∈ config d (num v.1), slot d p ≠ r) → v.2 r = 0

instance : Decidable (Valid boxes v) := Classical.dec _

def succ : Vertex d :=
  if Valid boxes v ∧ num v.1 < steps d then (bin _ (num v.1 + 1), update boxes (move d (num v.1)) v.2) else v

def pred : Vertex d :=
  if Valid boxes v ∧ 0 < num v.1 then (bin _ (num v.1 - 1), update boxes (move d (num v.1 - 1)) v.2) else v

def meter : ℕ := if Valid boxes v then num v.1 + 1 else 0

theorem num_bin_step (le : u ≤ steps d) : num (bin (2 * d + 1) u) = u := num_bin (le.trans_lt (steps_lt d))

/-- Whatever the boxes do, a line starts at the vertex 0. -/
theorem starts_at_zero : pred boxes 0 = 0 ∧ succ boxes 0 ≠ 0 ∧ meter boxes 0 = 1 := by
  have zero : num (0 : Str (2 * d + 1)) = 0 := by simp [num]
  have one : bin (2 * d + 1) 1 ≠ 0 := fun h => by simpa [h, zero] using num_bin_step (steps_pos d)
  have valid : Valid boxes 0 := by simp [Valid, zero]
  simp [pred, succ, meter, valid, zero, one, steps_pos]

/-- A vertex that fails the check is left without edges. -/
theorem isolated (invalid : ¬Valid boxes v) : succ boxes v = v ∧ pred boxes v = v ∧ meter boxes v = 0 := by
  simp [succ, pred, meter, invalid]

end

/-! ## The true snapshots -/

section
variable (share : Node → Str d)

/-- The registers after `u` steps hold the combinations of the pebbled nodes. -/
def held (u : ℕ) : Registers d := ∑ p ∈ config d u, Pi.single (slot d p) (combination share p)

/-- The paper's `x_u`. -/
def snapshot (u : ℕ) : Vertex d := (bin _ u, held share u)

theorem snapshot_zero : snapshot share 0 = 0 := Prod.ext (funext fun _ => by simp [snapshot, bin, binDigit]) rfl

theorem held_slot (h : p ∈ config d u) : held share u (slot d p) = combination share p := by
  rw [held, Finset.sum_apply, Finset.sum_eq_single_of_mem p h, Pi.single_eq_same]
  exact fun q hq ne => Pi.single_eq_of_ne (fun same => ne (slot_injOn hq h same.symm)) _

theorem held_unused {r : Fin (d + 1) × F2} (h : ∀ p ∈ config d u, slot d p ≠ r) : held share u r = 0 := by
  rw [held, Finset.sum_apply]
  exact Finset.sum_eq_zero fun p hp => Pi.single_eq_of_ne (h p hp).symm _

/-- Putting a combination down is the same as picking it up. -/
theorem held_succ (lt : u < steps d) :
    held share (u + 1) = held share u + Pi.single (slot d (move d u)) (combination share (move d u)) := by
  have toggles (p : Node) := mem_config_succ (p := p) lt
  by_cases holds : move d u ∈ config d u
  · have removed : config d (u + 1) = (config d u).erase (move d u) := by ext p; grind
    rw [held, held, removed, ← Finset.sum_erase_add _ _ holds, LinearBits.add_add_cancel_right]
  · have placed : config d (u + 1) = insert (move d u) (config d u) := by ext p; grind
    rw [held, held, placed, Finset.sum_insert holds, add_comm]

end

/-! ## If the boxes hold their shares, then the true snapshots form the only line -/

variable {boxes : Boxes d} {share : Node → Str d} (hold : boxes.Hold share)
include hold

theorem valid_snapshot (le : u ≤ steps d) : Valid boxes (snapshot share u) := by
  simp only [Valid, snapshot, num_bin_step le]
  refine ⟨le, fun p hp => ?_, fun _ => held_unused share⟩
  rw [held_slot share hp, hold _ _ (length_le_of_mem_config hp), ite_eq_left rfl]

/-- There are no false snapshots, because each lock accepts only one combination. -/
theorem Valid.eq_snapshot {v : Vertex d} (valid : Valid boxes v) : v = snapshot share (num v.1) := by
  obtain ⟨-, opens, empty⟩ := valid
  refine Prod.ext (bin_num _).symm (funext fun r => show v.2 r = held share _ r from ?_)
  by_cases used : ∃ p ∈ config d (num v.1), slot d p = r
  · obtain ⟨p, hp, rfl⟩ := used
    rw [held_slot share hp]
    by_contra wrong
    simpa [hold _ _ (length_le_of_mem_config hp), wrong] using opens p hp
  · rw [empty r (by simpa using used), held_unused share (by simpa using used)]

/-- With pebbles on both children of `p`, the update adds the combination of `p`. -/
theorem update_held (children : p.length < d → ∀ b, p ++ [b] ∈ config d u) :
    update boxes p (held share u) = held share u + Pi.single (slot d p) (combination share p) := by
  have opened {q : Node} (h : q ∈ config d u) : (boxes q (held share u (slot d q))).2 = share q := by
    rw [held_slot share h, hold _ _ (length_le_of_mem_config h), ite_eq_left rfl]
  by_cases internal : p.length < d
  · simp only [update, combination, opened (children internal _)]
  · simp only [update, combination, ite_eq_right internal]

theorem succ_snapshot (lt : u < steps d) : succ boxes (snapshot share u) = snapshot share (u + 1) := by
  rw [succ, ite_eq_left ⟨valid_snapshot hold lt.le, (num_bin_step lt.le).trans_lt lt⟩]
  simp only [snapshot, num_bin_step lt.le, update_held hold (child_mem_config lt), held_succ share lt]

/-- The children still have their pebbles after the step, so the same update undoes it. -/
theorem pred_snapshot (lt : u < steps d) : pred boxes (snapshot share (u + 1)) = snapshot share u := by
  have children (internal : (move d u).length < d) (b : F2) : move d u ++ [b] ∈ config d (u + 1) := by
    simp [mem_config_succ lt, child_mem_config lt internal]
  rw [pred, ite_eq_left ⟨valid_snapshot hold lt, u.succ_pos.trans_eq (num_bin_step lt).symm⟩]
  simp only [snapshot, num_bin_step (u := u + 1) lt, Nat.add_sub_cancel, update_held hold children]
  rw [held_succ share lt, LinearBits.add_add_cancel_right]

theorem meter_snapshot (le : u ≤ steps d) : meter boxes (snapshot share u) = u + 1 := by
  rw [meter, ite_eq_left (valid_snapshot hold le), snapshot, num_bin_step le]

omit hold in
theorem succ_last : succ boxes (snapshot share (steps d)) = snapshot share (steps d) :=
  ite_eq_right fun h => h.2.ne (num_bin_step le_rfl)

end NashFromLpn.Walk
