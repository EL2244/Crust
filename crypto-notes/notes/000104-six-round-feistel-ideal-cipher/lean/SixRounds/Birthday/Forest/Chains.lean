import SixRounds.Birthday.Game

/-!
# Long chains, and regular moves

A long chain passes through a cipher query or has length at least four (Definition 20.1). It is an edge between its two
endpoints. A move is *regular* if each long chain afterwards is an old one, perhaps extended to fresh endpoints, or is new and has
enough fresh endpoints for its length. The paper defines its regular steps differently, and proves this of them (Proposition 20.2).
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type}

/-- A chain, given by its last vertex in each direction. -/
@[ext] structure Chain (r : ℕ) (K X : Type) where
  /-- Whether it passes through a cipher query. -/
  wrap : Bool
  last : Bool → Vertex r K X

instance [Fintype K] [Fintype X] : Fintype (Chain r K X) := derive_fintype% _

namespace Chain
variable (c : Chain r K X)

/-- The number of round entries on the chain. -/
def length : ℕ := (if c.wrap then 2 * r else r) - (ahead true (c.last true) + ahead false (c.last false))

theorem length_eq (d : Bool) : c.length = (if c.wrap then 2 * r else r) - (ahead d (c.last d) + ahead (!d) (c.last !d)) := by
  cases d <;> simp [length, Nat.add_comm]

/-- The chain passes through a cipher query or has length at least five. -/
def VeryLong : Prop := c.wrap ∨ 5 ≤ c.length

end Chain

/-- The number of directions that have the property. -/
def sides (p : Bool → Prop) : ℕ := (if p true then 1 else 0) + if p false then 1 else 0

theorem sides_eq (p : Bool → Prop) (d : Bool) : sides p = (if p d then 1 else 0) + if p (!d) then 1 else 0 := by
  cases d
  exacts [Nat.add_comm .., rfl]

theorem sides_mono {p p' : Bool → Prop} (h : ∀ d, p d → p' d) : sides p ≤ sides p' := by unfold sides; grind

theorem card_sides (p : Bool → Prop) [DecidablePred p] : (Finset.univ.filter p).card = sides p := by
  rw [Finset.card_filter, Fintype.sum_bool, sides]; congr

theorem sides_le_two (p : Bool → Prop) : sides p ≤ 2 := by unfold sides; split_ifs <;> omega

namespace Network
variable (net : Network r K Tag W X)

/-- An endpoint of a chain: the round query, or else the cipher query, that would extend it. -/
def endpoint (c : Chain r K X) (d : Bool) : Point r Tag W ⊕ Bool × Vertex r K X :=
  if 0 < ahead d (c.last d) then .inl (net.point d (c.last d)) else .inr (d, c.last d)

/-- The chain of a table that contains a given chain. -/
def grow (T : List (Entry r Tag W)) (c : Chain r K X) : Chain r K X := ⟨c.wrap, fun d => net.tip T d (c.last d)⟩

/-- The chain of a vertex, without regard to cipher queries. -/
def chainAt (T : List (Entry r Tag W)) (σ : Vertex r K X) : Chain r K X := ⟨false, fun d => net.tip T d σ⟩

/-- In each direction, the chain is either left alone, or is hit in its endpoint and takes one step to a fresh one. -/
def Extended (C : Finset (Point r Tag W)) (fresh : Bool → Prop) (c c' : Chain r K X) : Prop :=
  c'.wrap = c.wrap ∧ ∀ d, net.endpoint c d ∉ C.image .inl ∧ c'.last d = c.last d ∨
    net.endpoint c d ∈ C.image .inl ∧ fresh d ∧ ahead d (c'.last d) + 1 = ahead d (c.last d)

/-- A regular move, in which the points of `C` become defined and the long chains change from `old` to `new`. -/
structure Regular (old new : Finset (Chain r K X)) (C : Finset (Point r Tag W)) where
  /-- What becomes of an old chain. -/
  child : Chain r K X → Chain r K X
  /-- The endpoints that a chain has newly got for itself. -/
  fresh : Chain r K X → Bool → Prop
  /-- The new chains that have one fresh endpoint too few. -/
  exceptional : Finset (Chain r K X)
  origin : ∀ c' ∈ new, (∃ c ∈ old, child c = c' ∧ net.Extended C (fresh c') c c') ∨
    c'.wrap = false ∧ c'.length ≤ 3 + sides (fresh c') + if c' ∈ exceptional then 1 else 0
  /-- A fresh endpoint was not an endpoint before the move. -/
  fresh_new : ∀ c' d, fresh c' d → ∀ c ∈ old, ∀ e, net.endpoint c e ≠ net.endpoint c' d
  /-- It is shared with no other fresh endpoint and with no very long chain. -/
  exclusive : ∀ c ∈ new, ∀ c' ∈ new, ∀ d e, fresh c d → fresh c' e ∨ c'.VeryLong →
    net.endpoint c' e = net.endpoint c d → c' = c ∧ e = d

variable {net} {T : List (Entry r Tag W)}

theorem endpoint_eq_iff {c c' : Chain r K X} {d e : Bool} : net.endpoint c' e = net.endpoint c d ↔
    0 < ahead e (c'.last e) ∧ 0 < ahead d (c.last d) ∧ net.point e (c'.last e) = net.point d (c.last d) ∨
      e = d ∧ c'.last e = c.last d := by
  unfold endpoint; grind

theorem length_chainAt (σ : Vertex r K X) (d : Bool) : (net.chainAt T σ).length = net.reach T d σ + net.reach T (!d) σ := by
  have := net.reach_add T d σ
  have := net.reach_add T (!d) σ
  have := ahead_not d σ
  simp only [Chain.length_eq _ d, chainAt, Bool.false_eq_true, ite_false]
  omega

theorem length_grow_link {c : Link r K X} (h : ∀ d, ahead d (c d) = r) (d : Bool) :
    (net.grow T ⟨true, c⟩).length = net.reach T d (c d) + net.reach T (!d) (c !d) := by
  have := h d ▸ net.reach_add T d (c d)
  have := h (!d) ▸ net.reach_add T (!d) (c !d)
  simp only [Chain.length_eq _ d, grow, ite_true]
  omega

end Network

namespace State
variable {net : Network r K Tag W X} [Fintype K] [Fintype X] {s : State net} {c c' : Chain r K X} {d : Bool}

/-- The long chains. A chain that has been completed stays among them, unless it passes through a cipher query of the
distinguisher. -/
def long (s : State net) : Finset (Chain r K X) := Finset.univ.filter fun c =>
  (∃ l ∈ s.links, ¬net.Joins s.table l ∧ c = net.grow s.table ⟨true, l⟩) ∨
    ∃ σ, (∀ d, ¬s.Anchored d σ) ∧ 4 ≤ (net.chainAt s.table σ).length ∧ c = net.chainAt s.table σ

theorem mem_long : c ∈ s.long ↔ (∃ l ∈ s.links, ¬net.Joins s.table l ∧ c = net.grow s.table ⟨true, l⟩) ∨
    ∃ σ, (∀ d, ¬s.Anchored d σ) ∧ 4 ≤ (net.chainAt s.table σ).length ∧ c = net.chainAt s.table σ := by
  simp only [long, Finset.mem_filter, Finset.mem_univ, true_and]

theorem not_open_last (hc : c ∈ s.long) (d : Bool) : ¬net.Open s.table d (c.last d) := by
  obtain ⟨l, -, -, rfl⟩ | ⟨σ, -, -, rfl⟩ := mem_long.1 hc <;> exact not_open_tip _ _ _

/-- The ends of a long chain are among those that the game's random points avoid. -/
theorem Sound.longEnd (hs : s.Sound) (hc : c ∈ s.long) (d : Bool) : s.LongEnd d (c.last d) := by
  obtain ⟨l, hl, -, rfl⟩ | ⟨σ, -, len, rfl⟩ := mem_long.1 hc
  · exact .inl ⟨l, hl, (hs.valid.tip_tip ..).trans (tip_start (hs.link_start l hl d))⟩
  · rw [length_chainAt σ d] at len
    exact .inr ((hs.valid.reach_tip d σ).ge.trans' (by omega))

/-- A long chain is determined by either of its ends. -/
theorem eq_of_last_eq (hT : net.Valid s.table) (start : ∀ c ∈ s.links, ∀ d, ahead d (c d) = r)
    (unique : ∀ c ∈ s.links, ∀ c' ∈ s.links, ∀ d, c d = c' d → c = c') (hc : c ∈ s.long) (hc' : c' ∈ s.long)
    (h : c.last d = c'.last d) : c = c' := by
  obtain ⟨l, hl, -, rfl⟩ | ⟨σ, free, -, rfl⟩ := mem_long.1 hc <;>
    obtain ⟨l', hl', -, rfl⟩ | ⟨σ', free', -, rfl⟩ := mem_long.1 hc'
  · rw [unique l hl l' hl' d ((tip_start (start l hl d)).symm.trans ((hT.tip_congr h _).trans (tip_start (start l' hl' d))))]
  · exact (free' d ⟨l, hl, (hT.tip_congr h _).symm.trans (tip_start (start l hl d))⟩).elim
  · exact (free d ⟨l', hl', (hT.tip_congr h _).trans (tip_start (start l' hl' d))⟩).elim
  · exact Chain.ext rfl (funext (hT.tip_congr h))

end State
end SixRounds.Birthday
