import SixRounds.Six.Chains

/-!
# The invariant of the real world

Between queries, `T` is the set of points in the simulator's table, and `C` is the set of chains at which the cipher has been
queried, each named from both sides. The real world has used all the points on these chains, but the simulator has not seen
them all. The invariant says of these two sets what the paper says of a configuration whose table is closed (Definitions 11.2
and 13.5).
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] (F : Point K W → W) (T : Set (Point K W)) (C : Set (Side K W))

/-- The word `xⱼ` of the chain cannot be reached from either side through points of the table. -/
def Interior (c : Side K W) (j : ℕ) : Prop :=
  (∃ i, 1 ≤ i ∧ i < j ∧ c.point F i ∉ T) ∧ ∃ i, j < i ∧ i ≤ 6 ∧ c.point F i ∉ T

/-- The points that the real world has used. This is the paper's full completion (Definition 13.1). -/
def used : Set (Point K W) := {p | p ∈ T ∨ ∃ c ∈ C, ∃ j, (1 ≤ j ∧ j ≤ 6) ∧ c.point F j = p}

/-- An interior point of a queried chain is not in the table, and is on no other queried chain. -/
structure Separated : Prop where
  rev_mem : ∀ {c}, c ∈ C → c.rev F ∈ C
  not_mem : ∀ {c j}, c ∈ C → Interior F T c j → c.point F j ∉ T
  own : ∀ {c c' j}, c ∈ C → Interior F T c j → c' ∈ C → c'.point F j = c.point F j → c' = c

/-- Every queried chain that a check would find is complete. -/
structure Checked : Prop where
  first : ∀ {c}, c ∈ C → c.point F 1 ∈ T → c.point F 2 ∈ T → c.point F 3 ∈ T → c.LiesIn F T
  second : ∀ {c x₂ x₆}, c ∈ C → c.point F 1 ∈ T → c.point F 6 ∈ T → (nthRound c.forward 2, c.key, x₂) ∈ T →
    (nthRound c.forward 6, c.key, x₆) ∈ T → c.word F 2 + c.word F 6 = x₂ + x₆ → c.LiesIn F T

/-- The points of `Ω` could have been sampled at the given times: no output is the sum of two inputs, or of two inputs and
another output, that are no later. These are the two cases of Definition 10.8 that the proof needs. -/
structure GoodOrder (Ω : Set (Point K W)) (time : Point K W → ℕ) : Prop where
  two : ∀ {u v w}, u ∈ Ω → v ∈ Ω → w ∈ Ω → time v ≤ time u → time w ≤ time u → F u ≠ v.input + w.input
  three : ∀ {u u' v w}, u ∈ Ω → u' ∈ Ω → v ∈ Ω → w ∈ Ω → time u' ≤ time u → time v ≤ time u → time w ≤ time u →
    F u + F u' = v.input + w.input → u' = u

/-- An interior point is sampled after one of its neighbours, since a cipher query is evaluated from one end. This is the
condition (Interior) of Definition 13.5. -/
def FromAnEnd (time : Point K W → ℕ) : Prop :=
  ∀ c ∈ C, ∀ j, Interior F T c (j + 1) →
    time (c.point F j) < time (c.point F (j + 1)) ∨ time (c.point F (j + 2)) < time (c.point F (j + 1))

/-- The used points have been sampled in a good order, before some time `now`. -/
def Ordered : Prop :=
  ∃ time now, (∀ p ∈ used F T C, time p < now) ∧ GoodOrder F (used F T C) time ∧ FromAnEnd F T C time

/-- **The invariant** that holds between queries. -/
structure Invariant : Prop where
  separated : Separated F T C
  checked : Checked F T C
  closed : Closed F T
  /-- The cipher has been queried at every complete chain. -/
  queried : ∀ {c : Side K W}, c.LiesIn F T → c ∈ C
  ordered : Ordered F T C

theorem Invariant.empty : Invariant F ∅ ∅ := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h => (h 1 (by omega)).elim, fun _ => 0, 1, ?_, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [used, FromAnEnd]

variable {F T C} {T' : Set (Point K W)} {c c' : Side K W} {i j : ℕ}

theorem Interior.bounds (h : Interior F T c j) : 2 ≤ j ∧ j ≤ 5 := by
  obtain ⟨⟨_, _, _, -⟩, _, _, _, -⟩ := h
  omega

theorem Interior.anti (h : Interior F T' c j) (hT : T ⊆ T') : Interior F T c j :=
  ⟨h.1.imp fun _ h => ⟨h.1, h.2.1, fun m => h.2.2 (hT m)⟩, h.2.imp fun _ h => ⟨h.1, h.2.1, fun m => h.2.2 (hT m)⟩⟩

theorem Interior.not_liesIn (h : Interior F T c j) : ¬ c.LiesIn F T := fun l =>
  let ⟨i, _, _, hi⟩ := h.1
  hi (l i (by have := h.bounds; omega))

theorem point_mem_used (hc : c ∈ C) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 6 := by omega) : c.point F j ∈ used F T C :=
  .inr ⟨c, hc, j, hj, rfl⟩

variable [Module F2 W]

theorem Interior.rev (h : Interior F T c j) (i : ℕ) (hi : i + j = 7 := by omega) : Interior F T (c.rev F) i := by
  obtain ⟨⟨a, _, _, ha⟩, b, _, _, hb⟩ := h
  exact ⟨⟨7 - b, by omega, by omega, by rwa [c.point_rev F _ b]⟩, 7 - a, by omega, by omega, by rwa [c.point_rev F _ a]⟩

/-- Two chains with a common point can be named so that it has the same position on both. -/
theorem Side.align (h : c'.point F i = c.point F j) (hi : 1 ≤ i ∧ i ≤ 6 := by omega) (hj : 1 ≤ j ∧ j ≤ 6 := by omega) :
    c'.point F j = c.point F j ∨ (c'.rev F).point F j = c.point F j := by
  rcases Side.position_eq h hi hj with ⟨-, rfl⟩ | ⟨-, _⟩
  · exact .inl h
  · exact .inr (by rwa [c'.point_rev F j i])

namespace Separated
variable (sep : Separated F T C)
include sep

/-- A used point outside the table lies on a queried chain. -/
theorem of_mem_used (h : c.point F j ∈ used F T C) (hT : c.point F j ∉ T) (hj : 1 ≤ j ∧ j ≤ 6 := by omega) :
    ∃ c' ∈ C, c'.point F j = c.point F j := by
  obtain ⟨c', hc', i, hi, h⟩ := h.resolve_left hT
  rcases Side.align h hi hj with h | h
  · exact ⟨_, hc', h⟩
  · exact ⟨_, sep.rev_mem hc', h⟩

omit [Module F2 W] in
/-- Any point that is interior to no queried chain may be added to the table. -/
theorem insert {p : Point K W} (hp : ∀ c ∈ C, ∀ j, Interior F T c j → c.point F j ≠ p) : Separated F (insert p T) C where
  rev_mem := sep.rev_mem
  not_mem hc h m := m.elim (hp _ hc _ (h.anti (Set.subset_insert _ _))) (sep.not_mem hc (h.anti (Set.subset_insert _ _)))
  own hc h := sep.own hc (h.anti (Set.subset_insert _ _))

/-- On a queried chain that is not complete, the missing points form a gap of at least four rounds. -/
theorem gap (chk : Checked F T C) (hc : c ∈ C) (h : ¬ c.LiesIn F T) : ∃ a b, 1 ≤ a ∧ a + 3 ≤ b ∧ b ≤ 6 ∧
    (∀ i, 1 ≤ i ∧ i ≤ 6 → (c.point F i ∈ T ↔ i < a ∨ b < i)) ∧ ∀ j, Interior F T c j ↔ a < j ∧ j < b := by
  classical
  have ne : {i ∈ Finset.Icc 1 6 | c.point F i ∉ T}.Nonempty := by
    simpa [Side.LiesIn, Finset.filter_nonempty_iff, and_assoc] using h
  obtain ⟨a, ha, least⟩ := Finset.exists_min_image _ id ne
  obtain ⟨b, hb, greatest⟩ := Finset.exists_max_image _ id ne
  simp only [Finset.mem_filter, Finset.mem_Icc, id] at ha hb least greatest
  have interior (j) : Interior F T c j ↔ a < j ∧ j < b := by
    refine ⟨?_, fun h => ⟨⟨a, ha.1.1, h.1, ha.2⟩, b, h.2, hb.1.2, hb.2⟩⟩
    rintro ⟨⟨i, _, _, hi⟩, k, _, _, hk⟩
    have := least i ⟨by omega, hi⟩
    have := greatest k ⟨by omega, hk⟩
    omega
  have mem (i) (hi : 1 ≤ i ∧ i ≤ 6) : c.point F i ∈ T ↔ i < a ∨ b < i := by
    have := fun h => sep.not_mem hc ((interior i).2 h)
    have := least i
    have := greatest i
    grind
  refine ⟨a, b, ha.1.1, ?_, hb.1.2, mem, interior⟩
  have h' : ¬ (c.rev F).LiesIn F T := fun l => h (by simpa using l.rev)
  have f := fun h₁ h₂ h₃ => h (chk.first hc h₁ h₂ h₃)
  have f' := fun h₁ h₂ h₃ => h' (chk.first (sep.rev_mem hc) h₁ h₂ h₃)
  have s := fun h₁ h₆ (h₂ : c.point F 2 ∈ T) => h (chk.second hc h₁ h₆ h₂ h₆ rfl)
  have s' := fun h₁ h₆ (h₂ : (c.rev F).point F 2 ∈ T) => h' (chk.second (sep.rev_mem hc) h₁ h₆ h₂ h₆ rfl)
  rw [c.point_rev F 1 6, c.point_rev F 2 5] at f' s'
  rw [c.point_rev F 3 4] at f'
  rw [c.point_rev F 6 1] at s'
  simp (disch := omega) only [mem, imp_false] at f f' s s'
  have := least b hb
  omega

end Separated

end SixRounds.Six
