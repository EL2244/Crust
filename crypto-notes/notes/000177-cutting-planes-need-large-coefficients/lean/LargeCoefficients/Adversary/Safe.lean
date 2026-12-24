import LargeCoefficients.Game.Instances
import LargeCoefficients.Adversary.Shifting
/-!
# What the adversary maintains (Definition 4.5, Lemma 4.6)

The inspector finds nothing wrong at vertices on which a pair is *safe*. A safe pair is *rooted* if gap 0 occurs only on a
chain from the root, which is too short to reach the last layer. Forgetting vertices can cut a piece off that chain, and
shifting the piece makes the pair rooted again.
-/
noncomputable section
namespace LargeCoefficients.Game
open Finset
variable {G : Game}

/-- The number of a vertex within its layer. -/
def number : G.Vertex → ℕ
  | none => 0
  | some (_, s) => s

section
variable (x : G.Row) (y : G.Column) (I : Finset G.Vertex)

/-- The column's entry at the row's true copy of `u`. -/
def entry (u : G.Vertex) : Fin G.n × Fin (2 * G.M) := y (u, (x u).1)

def gap (u : G.Vertex) : ℤ := (entry x y u).2.val - (x u).2.val

/-- `v` is the successor of the true copy of `u`. -/
def Points (u v : G.Vertex) : Prop := G.layer v = G.layer u + 1 ∧ number v = (entry x y u).1

/-- The pair is safe on `I`: the three conditions on gaps hold, and no two chains merge. -/
structure Safe : Prop where
  gap_mem : ∀ u ∈ I, 0 ≤ gap x y u ∧ gap x y u ≤ G.M
  root : G.root ∈ I → gap x y G.root = 0
  arc : ∀ u ∈ I, ∀ v ∈ I, Points x y u v → gap x y u = gap x y v
  last : ∀ u ∈ I, G.layer u = G.w + 1 → OneAhead (entry x y u).1 (x u).2 (entry x y u).2
  no_merge : ∀ u ∈ I, ∀ u' ∈ I, ∀ v, Points x y u v → Points x y u' v → u = u'

/-- The vertices that a chain within `I` joins to the root. -/
inductive Reached : G.Vertex → Prop
  | root : G.root ∈ I → Reached G.root
  | step {u v} : Reached u → Points x y u v → v ∈ I → Reached v

def Rooted : Prop := ∀ u ∈ I, gap x y u = 0 → Reached x y I u

open Classical in
/-- The vertices of gap 0 that are cut off from the root. -/
def cutOff : Finset G.Vertex := {u ∈ I | gap x y u = 0 ∧ ¬Reached x y I u}

end

variable {x x' : G.Row} {y : G.Column} {I J : Finset G.Vertex} {u v : G.Vertex}

theorem Safe.mono (h : Safe x y I) (sub : J ⊆ I) : Safe x y J :=
  ⟨fun u hu => h.gap_mem u (sub hu), fun ho => h.root (sub ho), fun u hu v hv => h.arc u (sub hu) v (sub hv),
    fun u hu => h.last u (sub hu), fun u hu v hv => h.no_merge u (sub hu) v (sub hv)⟩

theorem safe_empty : Safe x y ∅ := by constructor <;> simp

/-! ## A safe pair shows no differing bit -/

/-- The one or two vertices that a weight involves. -/
def Weight.vertices : G.Weight → Finset G.Vertex
  | .start _ => {G.root}
  | .move u _ s _ => {u.1, G.next u s}
  | .finish s _ => {G.last s}

theorem Weight.card_vertices (e : G.Weight) : #e.vertices ≤ 2 := by
  cases e <;> simp [vertices, card_le_two]

/-- **Lemma 4.6.** -/
theorem Safe.bits_le {bit : G.InputBit} (safe : Safe x y bit.1.vertices) (h : G.bits (G.rowWeights x) bit = true) :
    G.bits (G.columnWeights y) bit = true := by
  -- Away from the true copies, all bits of the row are 0.
  obtain ⟨j | ⟨u, j, s, j'⟩ | ⟨s, j⟩, i⟩ := bit <;>
    simp only [bits, rowWeights, columnWeights, Weight.vertices] at h safe ⊢ <;> split_ifs at h with true_copy
  all_goals try (rw [neg_add_cancel] at h; simp at h)
  · have same := safe.root (by simp)
    simp only [gap, entry, ← true_copy] at same
    rwa [sub_eq_zero.1 same]
  · obtain ⟨rfl, rfl⟩ := true_copy
    split_ifs with successor
    · have same := safe.arc u (by simp) (G.next u s) (by simp) ⟨rfl, congrArg Fin.val successor⟩
      simp only [gap, entry] at same
      rw [← h]; congr 1; omega
    · -- Away from the successors, all bits of the column are 1.
      have : 2 ^ (G.k + 2) = 4 * G.M := by rw [M]; ring
      rw [show (2 * G.M - 1 + 2 * G.M : ℤ).toNat = 2 ^ (G.k + 2) - 1 by omega]
      simp
  · subst true_copy
    have double : 2 ^ (G.k + 1) = 2 * G.M := by rw [M]; ring
    have := (safe.last (G.last s) (by simp) rfl).testBit (k := G.k + 1) (i := i) (by omega) (by omega)
      (by rw [← h]; congr 1; omega)
    have cast (q s : ℕ) : 2 ^ s * (q / 2 ^ s : ℤ) = (2 ^ s * (q / 2 ^ s) : ℕ) := by push_cast; rfl
    rw [← this, cast, entry]; congr 1; omega

/-! ## The chain from the root -/

theorem Reached.mem (h : Reached x y I u) : u ∈ I := by cases h <;> assumption

/-- A chain from the root has a vertex in every layer that it passes. -/
theorem Reached.layer_lt (h : Reached x y I u) : G.layer u < #I := by
  have layers : range (G.layer u + 1) ⊆ I.image G.layer := by
    induction h with
    | root h => exact singleton_subset_iff.2 (mem_image_of_mem G.layer h)
    | step _ points hv ih => rw [range_add_one]; exact insert_subset (mem_image_of_mem _ hv) (points.1 ▸ ih)
  simpa [Nat.succ_le_iff] using (card_le_card layers).trans card_image_le

theorem mem_cutOff : u ∈ cutOff x y I ↔ u ∈ I ∧ gap x y u = 0 ∧ ¬Reached x y I u := by simp [cutOff]

/-- An arc has both ends or no end in the piece that is cut off, because no other arc enters its head. -/
theorem Safe.cutOff_iff (safe : Safe x y I) (hu : u ∈ I) (hv : v ∈ I) (points : Points x y u v) :
    u ∈ cutOff x y I ↔ v ∈ cutOff x y I := by
  have : Reached x y I u ↔ Reached x y I v := by
    refine ⟨(·.step points hv), fun h => ?_⟩
    cases h with
    | root => exact absurd points.1 (by simp)
    | step h points' => exact safe.no_merge _ h.mem u hu v points' points ▸ h
  simp only [mem_cutOff, hu, hv, this, safe.arc u hu v hv points]

/-- **The shift** (Step 4 of the paper's proof). Lowering the potentials of the piece that is cut off gives it a positive
gap, and the pair is then safe and rooted. -/
theorem Safe.shift {t : ℕ} (safe : Safe x y I) (pos : 0 < t) (lowered : Lowered (cutOff x y I) t x x') :
    Safe x' y I ∧ Rooted x' y I := by
  have same_entry (u) : entry x' y u = entry x y u := by rw [entry, entry, (lowered u).1]
  have same_points (u v) : Points x' y u v ↔ Points x y u v := by rw [Points, Points, same_entry]
  have new_gap (u) : gap x' y u = gap x y u + if u ∈ cutOff x y I then t else 0 := by
    have := (lowered u).2
    rw [gap, gap, same_entry]; omega
  refine ⟨⟨fun u hu => ?_, fun ho => ?_, fun u hu v hv points => ?_, fun u hu last => ?_, ?_⟩, fun u hu zero => ?_⟩
  · have := safe.gap_mem u hu
    have := (lowered u).2
    have := (x u).2.isLt
    grind [mem_cutOff]
  · simp [new_gap, safe.root ho, mem_cutOff, Reached.root ho]
  · rw [same_points] at points
    simp only [new_gap, safe.arc u hu v hv points, safe.cutOff_iff hu hv points]
  · -- The last layer has a positive gap, so it is not shifted.
    have ahead := safe.last u hu last
    have : u ∉ cutOff x y I := fun h => by
      have zero := (mem_cutOff.1 h).2.1
      rw [gap, sub_eq_zero, Nat.cast_inj] at zero
      simp [OneAhead, zero] at ahead
    rwa [← (lowered u).2, ite_eq_right this, ← same_entry] at ahead
  · simpa only [same_points] using safe.no_merge
  · have reached : Reached x y I u := by
      have := safe.gap_mem u hu
      grind [mem_cutOff]
    clear zero hu
    induction reached with
    | root h => exact .root h
    | step _ points hv ih => exact ih.step ((same_points _ _).2 points) hv

end LargeCoefficients.Game
