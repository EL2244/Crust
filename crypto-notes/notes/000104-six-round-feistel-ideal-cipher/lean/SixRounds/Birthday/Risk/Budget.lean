import SixRounds.Birthday.Risk.Unlucky
import SixRounds.Birthday.Risk.Parallel

/-!
# The costs of all moves add up to `O(t² q²)`

One move may be expensive, since many chains may end at its chosen point. But each of these chains passes that point only once.
So the costs that have been `spent` can be read off the state, and the counting lemmas bound them by a fixed `budget`.
Both are counted twice, to avoid halves.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {d : Bool} {q t : ℕ} {s : State net}
  {C : Finset (Point r Tag W)} {B : List (Entry r Tag W)} {σ : Vertex r K X}

/-- Twice the number of pairs that must not collide in a round with `m` entries, where `a` long chains end from the left and
`b` from the right. The two sides can meet if `c` is 1. -/
def clashes (m c a b : ℕ) : ℕ := 2 * m * (a + b) + a ^ 2 + b ^ 2 + 2 * c * a * b

/-- Each new end of a long chain has to miss the entries and the ends that are already there. -/
theorem clashes_add_le {m c a b a' b' x y : ℕ} (ha : a + x ≤ a') (hb : b + y ≤ b') :
    clashes m c a b + 2 * (x * (m + (a + c * b)) + y * (m + (b + c * a))) ≤ clashes m c a' b' :=
  calc _ ≤ _ + (x ^ 2 + y ^ 2 + 2 * c * x * y) := Nat.le_add_right ..
    _ = clashes m c (a + x) (b + y) := by unfold clashes; ring
    _ ≤ _ := by unfold clashes; gcongr

namespace Network
variable (net) (q t)

/-- Twice the cost of given numbers of ends of long chains, tested chains, random points and cipher queries. -/
def tally (ends : Bool → ℕ → ℕ) (tested : Bool → ℕ) (random links : ℕ) : ℕ :=
  (∑ i : Fin r, clashes (net.size q) (net.w - 1) (ends true (before true i)) (ends false (before false i))) +
    2 * ((∑ d, tested d) * net.size q + random * net.missBound q t + links * net.occupiedBound q t)

/-- A bound on the number of random points in a whole run. -/
def randomBound : ℕ := if net.w = 1 then r * net.size q else 8 * q

/-- Twice the cost of a whole run. -/
def budget : ℕ :=
  net.tally q t (fun _ => net.longBound q t)
    (fun _ => (r - 3) * (net.size q * t) + ((r - 4) * (net.occupiedBound q t * t) + q * t)) (net.randomBound q) q

end Network

namespace State

theorem LongEnd.insert_link (h : s.LongEnd d σ) (c : Link r K X) : (s.link c).LongEnd d σ :=
  h.imp_left fun ⟨c', mem, tip⟩ => ⟨c', by simp [State.link, mem], tip⟩

theorem Tested.mono {P P' : Point r Tag W → Prop} (h : s.Tested P d σ) (sub : ∀ z, P z → P' z) : s.Tested P' d σ :=
  ⟨h.1, sub _ h.2.1, h.2.2⟩

/-- A bound on the number of random points so far: one for each entry of a permutation, and eight for each gap of a Feistel
network that has been filled. -/
def randomPoints (s : State net) : ℕ :=
  if net.w = 1 then s.table.length else 8 * {c | c ∈ s.links ∧ net.Joins s.table c}.ncard

/-- Twice the cost of the moves so far, or more. -/
def spent (s : State net) (q t : ℕ) : ℕ :=
  net.tally q t s.longEnds (fun d => {σ | s.Tested (· ∈ net.points s.table) d σ}.ncard) s.randomPoints s.links.card

/-- The tally after a move covers what had been spent before it, and its cost. -/
theorem spent_add_le_tally {ends : Bool → ℕ → ℕ} {tested : Bool → ℕ} {n k random links : ℕ}
    (h₁ : ∀ d j, s.longEnds d j + s.bigEnds C d j ≤ ends d j)
    (h₂ : ∀ d, {σ | s.Tested (· ∈ net.points s.table) d σ}.ncard + {σ | s.Tested (· ∈ C) d σ}.ncard ≤ tested d)
    (h₃ : s.randomPoints + n ≤ random) (h₄ : s.links.card + k ≤ links) :
    s.spent q t + 2 * (s.cost q t C n + k * net.occupiedBound q t) ≤ net.tally q t ends tested random links := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin r) _ =>
    clashes_add_le (m := net.size q) (c := net.w - 1) (h₁ true (before true i)) (h₁ false (before false i))
  have h₂ := Nat.mul_le_mul_right (net.size q) (Nat.add_le_add (h₂ true) (h₂ false))
  have h₃ := Nat.mul_le_mul_right (net.missBound q t) h₃
  have h₄ := Nat.mul_le_mul_right (net.occupiedBound q t) h₄
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h₁
  simp only [spent, cost, obstacles, tally, Fintype.sum_bool, Bool.not_true, Bool.not_false, Nat.add_mul] at h₂ h₃ h₄ ⊢
  omega

variable [Fintype K] [Fintype X]

/-- Each big chain at a chosen point gives a new end of a long chain. -/
theorem Batch.longEnds_add (hB : s.Batch C B) (hs : s.Sound) (lucky : s.Lucky C B) (d : Bool) (j : ℕ) :
    s.longEnds d j + s.bigEnds C d j ≤ (s.add C B).longEnds d j := by
  have hT := hB.valid hs lucky
  have o {σ} (pos : 0 < ahead d σ) (mem : net.point d σ ∈ C) : net.Open B d σ := ⟨pos, (hB.chosen _ mem).1⟩
  refine le_trans (Nat.add_le_add_left ?_ _) (add_le_ncard (A := {σ | ahead (!d) σ = j ∧ s.LongEnd d σ})
    (fun σ h => ⟨h.1, h.2.add hs hT⟩) le_rfl)
  refine Set.ncard_le_ncard_of_injOn (net.move B d) (fun σ ⟨level, pos, mem, big⟩ => ?_) fun σ h τ h' e => by
    rw [← (valid_of_nodup hB.rounds).move_move (o h.2.1 h.2.2.1), e, (valid_of_nodup hB.rounds).move_move (o h'.2.1 h'.2.2.1)]
  replace o := o pos mem
  have o' : net.Open (s.table ++ B) d σ := open_append.2 (.inr o)
  have levels := o.levels
  have stop : ¬net.Open s.table (!d) (net.move B d σ) := fun h => hB.new lucky _ o.back.2 h.2
  refine ⟨⟨by omega, ?_⟩, fun ⟨_, long⟩ => ?_⟩
  · rw [← hT.move_right o, LongEnd, add_table, hT.reach_back o']
    rcases big with anchored | three | ⟨two, pos, mem⟩
    · obtain ⟨c, hc, tip⟩ := anchored.add (C := C) hs hT
      exact .inl ⟨c, hc, (hT.tip_move o' _).trans tip⟩
    · exact .inr (by have := hT.reach_le_append (!d) σ; omega)
    · have := open_iff.1 (open_append (T := s.table).2 (.inr ⟨pos, (hB.chosen _ mem).1⟩))
      have := hT.tip_append (!d) (!d) σ ▸ net.reach_add (s.table ++ B) (!d) (net.tip s.table (!d) σ)
      have := net.reach_add (s.table ++ B) (!d) σ
      have := net.reach_add s.table (!d) σ
      exact .inr (by omega)
  · rcases long with ⟨c, hc, tip⟩ | four
    · have := hs.link_end hc d
      rw [← tip, tip_of_not_open stop] at this
      omega
    · have := reach_of_not_open stop; omega

/-- A lucky move adds its cost to what has been spent. -/
theorem Batch.spent_add (hB : s.Batch C B) (hs : s.Sound) (lucky : s.Lucky C B) {n : ℕ}
    (random : s.randomPoints + n ≤ (s.add C B).randomPoints) : s.spent q t + 2 * s.cost q t C n ≤ (s.add C B).spent q t := by
  have hT := hB.valid hs lucky
  have new := hB.new lucky
  have tested {d σ} (h : s.Tested (· ∈ net.points (s.table ++ B)) d σ) :
      (s.add C B).Tested (· ∈ net.points (s.table ++ B)) d σ := by
    obtain ⟨two, mem, o, h⟩ := h
    refine ⟨two, mem, o.append, ?_⟩
    rw [add_table, o.move_append]
    exact h.imp (·.add new) fun ⟨z, bad, leads⟩ => ⟨z, bad.imp (·.add hs hT) (·.add hT new), leads.add new⟩
  refine le_trans (by simp) (spent_add_le_tally (s := s) (C := C) (k := 0) (hB.longEnds_add hs lucky) (fun d => ?_) random le_rfl)
  exact add_le_ncard (fun σ h => tested (Tested.mono h fun z h => by simp [h]))
    fun σ h => ⟨tested (Tested.mono h fun z h => by simp [(hB.chosen z h).1]), fun h' => (hB.chosen _ h.2.1).2 h'.2.1⟩

/-- So does a new cipher query. -/
theorem spent_link {c : Link r K X} (new : c ∉ s.links) : s.spent q t + 2 * net.occupiedBound q t ≤ (s.link c).spent q t := by
  refine le_trans (by omega) (spent_add_le_tally (s := s) (C := ∅) (n := 0) (k := 1) (fun d j => ?_) (fun d => ?_) ?_ ?_)
  · exact add_le_ncard (fun σ h => ⟨h.1, h.2.insert_link c⟩) (by simp)
  · refine add_le_ncard (fun σ ⟨two, mem, o, h⟩ => ⟨two, mem, o, h.imp_right fun ⟨z, bad, leads⟩ => ⟨z, bad.imp_left ?_, leads⟩⟩)
      fun σ h => by simpa using h.2.1
    exact Or.imp_right fun ⟨d, σ, pos, long, eq⟩ => ⟨d, σ, pos, long.insert_link c, eq⟩
  · unfold randomPoints
    split_ifs
    exacts [le_rfl, Nat.mul_le_mul_left 8 (Set.ncard_mono fun c' h => ⟨by simp [State.link, h.1], h.2⟩)]
  · simp [State.link, new]

/-- **What has been spent, and the next move, stay within the budget.** -/
theorem Sparse.spent_le [Finite Tag] [Finite W] (hs : s.Sparse q t) (new : ∀ z ∈ C, z ∉ net.points s.table)
    (thin : net.Thin (net.size q) fun z => z ∈ net.points s.table ∨ z ∈ C) {n k : ℕ}
    (random : s.randomPoints + n ≤ net.randomBound q) (links : s.links.card + k ≤ q) :
    s.spent q t + 2 * (s.cost q t C n + k * net.occupiedBound q t) ≤ net.budget q t :=
  spent_add_le_tally (hs.longEnds_add_bigEnds new thin) (fun d => (hs.ncard_tested thin d).trans' (add_le_ncard
    (fun _ ⟨two, mem, h⟩ => ⟨two, .inl mem, h⟩) fun _ ⟨two, mem, h⟩ => ⟨⟨two, .inr mem, h⟩, fun old => new _ mem old.2.1⟩))
    random links

end State
end SixRounds.Birthday
