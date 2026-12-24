import SixRounds.Birthday.Risk.Collisions

/-!
# Where parallel paths come from

Two short paths with the same endpoints are dangerous, since one new entry can make both of them long, with a common endpoint. A
point to which two such paths lead is `Doubled`. This file traces each newly doubled point to a coincidence in a single new
entry (`Batch.doubled_cases`): the entry completes a path that is parallel to an old one, or its random point hits a chain of
length two.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {d : Bool} {l : ℕ} {s : State net}
  {C : Finset (Point r Tag W)} {σ σ' μ ν : Vertex r K X} {z z' : Point r Tag W} {y y' : W} {B : List (Entry r Tag W)}

namespace State

/-- With the answer `y`, the path of `l` entries behind `σ` becomes parallel to the old path whose last entry follows `ν`. -/
def Twin (s : State net) (d : Bool) (l : ℕ) (σ : Vertex r K X) (y : W) (ν : Vertex r K X) : Prop :=
  2 ≤ ahead d σ ∧ ahead d ν = ahead d σ ∧ net.Open s.table d ν ∧
    net.point d (net.next d σ y) = net.point d (net.move s.table d ν) ∧ ∃ z, s.ComesFrom d l σ z ∧ s.ComesFrom d l ν z

/-- An entry of `B` makes this happen. -/
def Twinned (s : State net) (B : List (Entry r Tag W)) (l : ℕ) (d : Bool) (σ : Vertex r K X) : Prop :=
  net.Open B d σ ∧ ∃ ν, s.Twin d l σ (net.answer B (net.point d σ)) ν

/-- The two entries behind `σ` are hit by a random point, or become part of one of two parallel paths. -/
def Suspect (s : State net) (C : Finset (Point r Tag W)) (B : List (Entry r Tag W)) (d : Bool) (σ : Vertex r K X) : Prop :=
  (net.Open B d σ ∧ net.point d σ ∉ C ∧ 2 ≤ net.reach s.table (!d) σ) ∨ s.Twinned B 2 d σ

/-- A path is determined by its first vertex. -/
theorem ComesFrom.eq (h : s.ComesFrom d l σ z) (h' : s.ComesFrom d l σ' z') (hT : net.Valid s.table)
    (e : (net.move s.table !d)^[l] σ = (net.move s.table !d)^[l] σ') : σ = σ' := by
  have a := hT.iterate_move h.1
  have b := hT.iterate_move h'.1
  rw [e] at a
  exact hT.eq_of_tip_eq (a.1.symm.trans b.1) (by omega)

theorem ComesFrom.pos (h : s.ComesFrom d l σ z) (hT : net.Valid s.table) : 0 < ahead (!d) ((net.move s.table !d)^[l] σ) := by
  have := (hT.iterate_move h.1).2
  have := ahead_not d ((net.move s.table !d)^[l] σ)
  have := ahead_not d σ
  have := h.2.1
  omega

/-- For permutations, the old path and the far point of the new entry determine the new path, through its key. -/
theorem Twin.eq (h : s.Twin d l σ y ν) (h' : s.Twin d l σ' y' ν) (hT : net.Valid s.table) (w : net.w = 1)
    (same : net.point (!d) (net.next d σ y) = net.point (!d) (net.next d σ' y')) : σ = σ' ∧ y = y' := by
  obtain ⟨two, level, -, front, z, a, b⟩ := h
  obtain ⟨-, level', -, front', z', a', b'⟩ := h'
  have word := congrArg (·.2.2) (front.trans front'.symm)
  have key := congrArg (·.2.1) (next_eq_next two (by have := ahead_not d σ; have := ahead_not d σ'; omega) same word)
  have k := congrArg (·.2.1) (hT.iterate_move a.1).1
  have k' := congrArg (·.2.1) (hT.iterate_move a'.1).1
  simp only [net.key_next, key_tip] at key k k'
  obtain rfl := a.eq a' hT (net.eq_of_key w (a.pos hT) (a'.pos hT) (by rw [k, k', key]) (by rw [a.2.2, a'.2.2, ← b.2.2, b'.2.2]))
  exact ⟨rfl, net.word_next_injective two word⟩

/-- A pair that leads to `z`, read backwards, comes from `z`. -/
theorem LeadsTo.turn (h : s.LeadsTo d μ z) (hT : net.Valid s.table) : s.ComesFrom (!d) 2 (net.move s.table (!d) μ) z := by
  obtain ⟨⟨⟨o, o', -⟩, -⟩, two, eq⟩ := h
  have := hT.reach_back' o
  have := open_iff.1 o'
  have := o.levels'
  simp only [ComesFrom, Bool.not_not]
  exact ⟨by omega, by omega, by rwa [Function.iterate_succ_apply, hT.move_move' o]⟩

variable [Fintype K] [Fintype X]

theorem ComesFrom.add (h : s.ComesFrom d l σ z) (hT : net.Valid (s.table ++ B)) : (s.add C B).ComesFrom d l σ z :=
  ⟨h.1.trans (hT.reach_le_append ..), h.2.1, by rw [add_table, iterate_move_append h.1, h.2.2]⟩

theorem Doubled.add (h : s.Doubled z) (hT : net.Valid (s.table ++ B)) (new : ∀ z ∈ net.points B, z ∉ net.points s.table) :
    (s.add C B).Doubled z :=
  let ⟨d, μ, ν, ne, a, b, l, z', hl, a', b'⟩ := h
  ⟨d, μ, ν, ne, a.add new, b.add new, l, z', hl, a'.add hT, b'.add hT⟩

/-- A path that leads somewhere is old, or only its last entry is new, or only its first entry is new. In the last case we
turn it round, so that it has two old entries behind `τ`. -/
theorem Batch.path_cases (hB : s.Batch C B) (hs : s.Sound) (lucky : s.Lucky C B) (leads : (s.add C B).LeadsTo d μ z)
    (hl : l = 1 ∨ l = 2) (comes : (s.add C B).ComesFrom d l μ z') :
    (s.LeadsTo d μ z ∧ s.ComesFrom d l μ z') ∨ (net.Open B d μ ∧ net.point d (net.move B d μ) = z ∧ s.ComesFrom d l μ z') ∨
      l = 2 ∧ s.LeadsTo d μ z ∧ ∃ τ, τ = net.move s.table (!d) μ ∧
        net.Open B (!d) τ ∧ net.point (!d) (net.move B (!d) τ) = z' := by
  have hT := hB.valid hs lucky
  obtain ⟨o, front⟩ := leads.of_add hT
  obtain ⟨reach, pos, eq⟩ := comes
  rw [add_table] at reach eq
  by_cases old : l ≤ net.reach s.table (!d) μ
  · have comes : s.ComesFrom d l μ z' := ⟨old, pos, by rwa [iterate_move_append old] at eq⟩
    exact front.imp (⟨·, comes⟩) fun h => .inl ⟨h.1, h.2, comes⟩
  have one := o.reach_move
  obtain rfl : l = 2 := by omega
  have stop : ¬net.Open s.table (!d) (net.move s.table (!d) μ) := fun h => by have := open_iff.1 h; omega
  have o' := (open_of_le (open_of_le reach).2).1
  rw [o.move_append] at o'
  replace o' := (open_append.1 o').resolve_left stop
  refine .inr (.inr ⟨rfl, front.resolve_right fun h => ?_, _, rfl, o', ?_⟩)
  · exact old (hB.isolated hs lucky h.1 o (by rwa [← o.tip_move, tip_of_not_open stop])).2.1.ge
  · rwa [← hT.move_right o', ← o.move_append (B := B)]

/-- **Where a newly doubled point comes from:** it is an endpoint of a path that is twinned or suspect. -/
theorem Batch.doubled_cases (hB : s.Batch C B) (hs : s.Sound) (lucky : s.Lucky C B) (h : (s.add C B).Doubled z) :
    s.Doubled z ∨ (∃ p : Bool × Vertex r K X, (s.Twinned B 1 p.1 p.2 ∨ s.Suspect C B p.1 p.2) ∧
      net.point p.1 (net.move B p.1 p.2) = z) ∨
      ∃ p : Bool × Vertex r K X, s.Suspect C B p.1 p.2 ∧ net.point (!p.1) ((net.move s.table !p.1)^[2] p.2) = z := by
  obtain ⟨d, μ, ν, ne, a, b, l, z', hl, a', b'⟩ := h
  have target {μ} (h : (s.add C B).LeadsTo d μ z) : before d z.1 = ahead (!d) μ + 1 ∧ ahead (!d) μ + ahead d μ = r := by
    have levels := h.1.1.2.1.levels
    exact ⟨(h.2.2 ▸ slot_point (net := net) (by have := h.2.1; omega) levels.2).1, ahead_not d μ⟩
  by_contra no
  -- Otherwise each of the two paths is old.
  have old {μ ν} (ne : μ ≠ ν) (a : (s.add C B).LeadsTo d μ z) (b : (s.add C B).LeadsTo d ν z)
      (a' : (s.add C B).ComesFrom d l μ z') (b' : (s.add C B).ComesFrom d l ν z') : s.LeadsTo d μ z ∧ s.ComesFrom d l μ z' := by
    have := target a
    have := target b
    have := a'.2.1
    -- The last entry of one path and the first of the other are not both new: they would be chosen points two rounds apart.
    have mixed {μ ν} (level : ahead (!d) μ = ahead (!d) ν) (o : net.Open B d μ) (front : net.point d (net.move B d μ) = z)
        (two : 2 ≤ net.reach s.table (!d) μ) (leads : s.LeadsTo d ν z)
        (o' : net.Open B (!d) (net.move s.table (!d) ν)) : False := by
      have c : net.point d μ ∈ C := by_contra fun h => no (.inr (.inl ⟨(d, μ), .inr (.inl ⟨o, h, two⟩), front⟩))
      have turn := leads.turn hs.valid
      have c' : net.point (!d) (net.move s.table (!d) ν) ∈ C := by_contra fun h =>
        no (.inr (.inr ⟨(!d, _), .inl ⟨o', h, turn.1⟩, turn.2.2⟩))
      have := (slot_point (net := net) o.1 rfl).1
      have := net.round_point o'.1
      have := before_not d (net.point (!d) (net.move s.table (!d) ν)).1
      have := leads.1.1.1.levels'
      rcases net.width with w | w
      · have := hB.near w o.2 o'.2 d; omega
      · obtain ⟨j, h⟩ := hB.functions' w d
        have := (h _ o.2).1 c
        have := (h _ o'.2).1 c'
        omega
    rcases hB.path_cases hs lucky a hl a' with h | ⟨o, front, comes⟩ | ⟨rfl, leads, _, rfl, o, back⟩
    · exact h
    · exfalso
      rcases hB.path_cases hs lucky b hl b' with ⟨leads, comes'⟩ | ⟨o', front', -⟩ | ⟨rfl, leads, _, rfl, o', -⟩
      · have twin : s.Twinned B l d μ := ⟨o, ν, a.2.1, by omega, leads.1.1.2.1, front.trans leads.2.2.symm, z', comes, comes'⟩
        exact no (.inr (.inl ⟨(d, μ), by rcases hl with rfl | rfl; exacts [.inl twin, .inr (.inr twin)], front⟩))
      · exact ne (o.eq_of_word o' hB.rounds a.2.1 (by omega) (by rw [front, front']))
      · exact mixed (by omega) o front comes.1 leads o'
    · exfalso
      have := leads.1.1.1.levels'
      rcases hB.path_cases hs lucky b hl b' with ⟨leads', comes'⟩ | ⟨o', front', comes'⟩ | ⟨-, leads', _, rfl, o', back'⟩
      · have := leads'.1.1.1.levels'
        exact no (.inr (.inr ⟨(!d, net.move s.table (!d) μ),
          .inr ⟨o, net.move s.table (!d) ν, by dsimp only; omega, by dsimp only; omega,
          (open_of_le (open_of_le comes'.1).2).1, back.trans comes'.2.2.symm, z, leads.turn hs.valid, leads'.turn hs.valid⟩,
          (leads.turn hs.valid).2.2⟩))
      · exact mixed (by omega) o' front' comes'.1 leads o
      · have := leads'.1.1.1.levels'
        have same := o.eq_of_word o' hB.rounds (by omega) (by rw [Bool.not_not]; omega) (by rw [back, back'])
        exact ne (by rw [← hs.valid.move_move' leads.1.1.1, same, hs.valid.move_move' leads'.1.1.1])
  have h := old ne a b a' b'
  have h' := old ne.symm b a b' a'
  exact no (.inl ⟨d, μ, ν, ne, h.1, h'.1, l, z', hl, h.2, h'.2⟩)

end State
end SixRounds.Birthday
