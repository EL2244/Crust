import ShortCollisions.Deletion.Reordering

/-!
# Accepted merge trees

The greedy rule is applied to the merge trees of at most `h` edges, in the order in which the offline transcript completes them.
An edge is *alive* as long as it still fits. A tree of `h` edges has full weight and saturates its edges, so at no time do `h`
living edges hang on one probe.
-/

noncomputable section
namespace ShortCollisions.Deletion

variable {V Block α : Type} {S T : ℕ}

/-- A probe, with a set of edges. -/
abbrev Tree (S T : ℕ) : Type := (Pos S T × Bool) × Finset (Pos S T)

/-- The number of answers after which the edges `E` are known. -/
def finish (E : Finset (Pos S T)) : ℕ := E.sup (rank · + 1)

/-- The number of answers after which a tree is known. -/
def completed (σ : Tree S T) : ℕ := max (appears σ.1) (finish σ.2)

theorem finish_le {E : Finset (Pos S T)} {n : ℕ} : finish E ≤ n ↔ ∀ d ∈ E, rank d < n := Finset.sup_le_iff

theorem lt_finish {E : Finset (Pos S T)} {d : Pos S T} (hd : d ∈ E) : rank d < finish E := finish_le.1 le_rfl d hd

theorem completed_le {σ : Tree S T} {n : ℕ} : completed σ ≤ n ↔ appears σ.1 ≤ n ∧ ∀ d ∈ σ.2, rank d < n := by
  rw [completed, max_le_iff, finish_le]

namespace Setting
variable (s : Setting V Block α S T) (W : Scale) (H : V × Block → V)

/-- The offline graph contains this merge tree, and it has at most `h` edges. -/
def Present (σ : Tree S T) : Prop := IsTree (s.Merges H) σ.1 σ.2 ∧ σ.2.card ≤ W.h

/-- The merge trees that the greedy rule accepts. -/
def Accepted : Tree S T → Prop := W.greedy completed (s.Present W H)

/-- Accepted after at most `n` answers. -/
def AcceptedBy (n : ℕ) (σ : Tree S T) : Prop := s.Accepted W H σ ∧ completed σ ≤ n

/-- After `n` answers the edge `d` is known, and there is still room for another tree that contains it. -/
def Alive (n : ℕ) (d : Pos S T) : Prop := rank d < n ∧ W.Fits (s.AcceptedBy W H n) {d}

/-- The living edges that hang on the tail of `c` after `n` answers. -/
def Carries (n : ℕ) (c d : Pos S T) : Prop := s.Alive W H n d ∧ Hangs (s.Merges H) (s.Alive W H n) (c, false) d

/-- The stems of `c` and of those edges. -/
def Shadow (n : ℕ) (c : Pos S T) : V → Prop := s.Covers H (s.Alive W H n) (c, false)

/-- The run of the probe queries none of the edges. -/
def Clean (σ : Tree S T) : Prop := ∀ d ∈ σ.2, ¬s.Asks H σ.1.1.1 d

variable {s W H} {H' : V × Block → V} {σ : Tree S T} {c d : Pos S T} {n : ℕ}

theorem Accepted.present (h : s.Accepted W H σ) : s.Present W H σ := (Weights.greedy_source h).1

theorem Accepted.fits (h : s.Accepted W H σ) (hc : c ∈ σ.2) : W.Fits (s.AcceptedBy W H (rank c)) σ.2 :=
  Weights.greedy_fits h ((lt_finish hc).trans_le (le_max_right _ _))

theorem Accepted.alive (h : s.Accepted W H σ) (hc : c ∈ σ.2) (hd : d ∈ σ.2) (lt : rank d < rank c) : s.Alive W H (rank c) d :=
  ⟨lt, (h.fits hc).mono (fun _ => id) (Finset.singleton_subset_iff.2 hd)⟩

/-- (Branching) At most `h` living edges hang on a probe. -/
theorem count_alive {b : Pos S T × Bool} (appeared : appears b ≤ n) :
    (count fun d => s.Alive W H n d ∧ Hangs (s.Merges H) (s.Alive W H n) b d) ≤ W.h := by
  by_contra many
  -- Otherwise `h` of them form a tree that fits. It was accepted, so its edges are saturated and not alive.
  obtain ⟨E, size, tree, alive⟩ := exists_tree (not_le.1 many).le
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (size ▸ W.h_pos : 0 < E.card)
  have known : completed (b, E) ≤ n := completed_le.2 ⟨appeared, fun d hd => (alive d hd).1⟩
  have room (d) (hd : d ∈ E) := (alive d hd).2.2 d (Finset.mem_singleton_self d)
  have accepted : s.Accepted W H (b, E) := Weights.greedy_of_fits ⟨tree, size.le⟩ known ⟨(alive d hd).2.1, room⟩
  refine absurd (room d hd) (not_lt.2 ?_)
  calc 1 = W.total (· = (b, E)) := by rw [W.total_single, size, W.full]
    _ ≤ _ := W.total_mono (by rintro _ rfl; exact ⟨⟨accepted, known⟩, hd⟩)

/-- A shadow consists of at most `h + 1` stems. -/
theorem count_shadow [Fintype V] (le : rank c ≤ n) : count (s.Shadow W H n c) ≤ (W.h + 1) * (s.depth + 1) :=
  count_covers (count_alive (b := (c, false)) le)

/-! All this can be followed while the offline runs are under way. -/

namespace Until

theorem present_iff (h : s.Until H H' n) (knows : s.Knows H H' σ.1) (early : ∀ d ∈ σ.2, rank d < n) :
    s.Present W H' σ ↔ s.Present W H σ :=
  and_congr_left fun _ => forall₂_congr fun d hd => h.hangs_iff knows early (early d hd)

theorem acceptedBy_eq (h : s.Until H H' n) : s.AcceptedBy W H' n = s.AcceptedBy W H n :=
  Weights.greedy_congr fun _ le => h.present_iff (h.knows (completed_le.1 le).1) (completed_le.1 le).2

theorem alive_eq (h : s.Until H H' n) : s.Alive W H' n = s.Alive W H n := funext fun _ => by rw [Alive, h.acceptedBy_eq]; rfl

theorem carries_eq (h : s.Until H H' n) (le : rank c ≤ n) : s.Carries W H' n c = s.Carries W H n c := by
  ext d
  rw [Carries, h.alive_eq]
  exact and_congr_right fun alive => h.hangs_iff (h.knows (b := (c, false)) le) (fun _ h => h.1) alive.1

theorem shadow_eq (h : s.Until H H' n) (le : rank c ≤ n) : s.Shadow W H' n c = s.Shadow W H n c := by
  rw [Shadow, h.alive_eq]
  exact h.covers_eq (h.knows (b := (c, false)) le) fun _ h => h.1

end Until
end Setting
end ShortCollisions.Deletion
