import SixRounds.Birthday.Forest.Endpoints

/-!
# The cascade of completions

A chain is *ripe*, and will be completed, once its length reaches six. Two instances of Hall's condition control what follows.

* A very long chain demands one endpoint and a ripe chain demands two. So no chain is pushed beyond length six by the
  completion of another. Before each query this condition holds with one endpoint to spare, because of the forest.
* For each round, a long chain demands one more endpoint if it lacks an entry of that round. The shortfall then bounds the
  number of entries that completions can still add, and hence the size of the table.

The first takes the place of the paper's Lemma 20.5, and the second of its Lemma 20.6.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Finset

variable {r : ℕ} {K Tag W X : Type}

namespace Chain

/-- The chain has length at least six and is not complete. -/
def Ripe (c : Chain r K X) : Prop := 6 ≤ c.length ∧ ∃ d, 0 < ahead d (c.last d)

/-- The number of endpoints that a long chain needs for itself. -/
def demand (c : Chain r K X) : ℕ := if c.Ripe then 2 else if c.VeryLong then 1 else 0

/-- One if completing the chain may add an entry of round `i`, and zero otherwise. -/
def lacks (i : Fin r) (c : Chain r K X) : ℕ := if c.wrap ∨ ∃ d, r ≤ before d i + ahead d (c.last d) then 1 else 0

theorem demand_le (c : Chain r K X) : c.demand ≤ 2 := by unfold demand; split_ifs <;> omega
theorem lacks_le (i : Fin r) (c : Chain r K X) : c.lacks i ≤ 1 := by unfold lacks; split_ifs <;> omega

end Chain

namespace Network
variable (net : Network r K Tag W X)

/-- The invariant of the long chains, when round `i` has `n i` entries and may have `b` of them. -/
structure Orderly (chains : Finset (Chain r K X)) (n : Fin r → ℕ) (b : ℕ) : Prop where
  forest : net.Forest chains
  cascade : net.Enough chains Chain.demand 0 ∅
  size : ∀ i, net.Enough chains (fun c => c.demand + c.lacks i) (b - n i) ∅

variable {net} {old new : Finset (Chain r K X)} {C : Finset (Point r Tag W)} {c c' z : Chain r K X} {fresh : Bool → Prop}
  {n n' : Fin r → ℕ} {b b' : ℕ} {i : Fin r}

theorem demand_le_of_not_wrap (wrap : c.wrap = false) : c.demand ≤ c.length - 4 := by
  unfold Chain.demand
  split_ifs with ripe long
  · have := ripe.1; omega
  · have := long.resolve_left (by simp [wrap]); omega
  · omega

/-- A chain's demand grows by at most one for each end at which it is extended. -/
theorem Extended.demand_le (h : net.Extended C fresh c c') : c'.demand ≤ c.demand + net.hits C c := by
  by_cases none : net.hits C c = 0
  · rw [h.eq none]; omega
  have := h.length_le
  have := c'.demand_le
  conv_rhs => rw [Chain.demand]
  split_ifs with _ long
  · omega
  · omega
  · have := demand_le_of_not_wrap (h.1.trans (Bool.eq_false_iff.2 (not_or.1 long).1))
    have := (not_or.1 long).2
    omega

theorem Extended.lacks_le (h : net.Extended C fresh c c') (i : Fin r) : c'.lacks i ≤ c.lacks i := by
  rw [Chain.lacks]
  split_ifs with k
  · exact (ite_eq_left (k.imp (h.1 ▸ ·) fun ⟨d, le⟩ => ⟨d, by have := h.ahead_le d; omega⟩)).ge
  · omega

/-- A chain that keeps the endpoints it demands does not pass length six. -/
theorem Extended.short (h : net.Extended C fresh c c') (keeps : c.demand + net.hits C c ≤ 2) : c'.length ≤ 6 ∨ c' = c := by
  by_cases none : net.hits C c = 0
  · exact .inr (h.eq none)
  have : ∃ d, 0 < ahead d (c.last d) := by
    by_contra n
    exact none (by simp [hits, sides, endpoint, not_exists.1 n _])
  have := h.length_le
  unfold Chain.demand at keeps
  left
  split_ifs at keeps with ripe long
  · omega
  · have : ¬6 ≤ c.length := fun six => ripe ⟨six, ‹_›⟩; omega
  · have := (not_or.1 long).2; omega

/-- A chain that is made of short ones has length at most six. -/
theorem Regular.length_le (R : net.Regular old new C) {c : Chain r K X}
    (len : c.length ≤ 3 + sides (R.fresh c) + if c ∈ R.exceptional then 1 else 0) : c.length ≤ 6 := by
  have := sides_le_two (R.fresh c); split_ifs at len <;> omega

namespace Orderly
variable (h : net.Orderly old n b)
include h

/-- **The table stays small.** This is Hall's condition for the empty set. -/
theorem count_le (i : Fin r) : n i ≤ b := by simpa [endpoints] using h.size i ∅ (empty_subset _)

/-- There is room for the entries that a ripe chain lacks. -/
theorem count_lt (hz : z ∈ old) (ripe : z.Ripe) (lacks : z.lacks i = 1) : n i < b := by
  by_contra
  have := ((h.size i).mono (b' := 0) (by omega)).single hz
  simp only [Chain.demand, ripe, ite_true] at this
  omega

/-- The common part of the two cases below: the chains have given up `C`, and get fresh endpoints in exchange. -/
theorem of_regular (R : net.Regular old new C) (four : ∀ c ∈ new, c.wrap = false → 4 ≤ c.length) {w : Chain r K X → ℕ}
    (cascade : net.Enough old w 0 C)
    (le : ∀ c ∈ old, net.Extended C (R.fresh (R.child c)) c (R.child c) → (R.child c).demand ≤ w c + net.hits C c)
    (size : ∀ i, ∃ w, net.Enough old w (b' - n' i - R.exceptional.card) C ∧ ∀ c ∈ old,
      net.Extended C (R.fresh (R.child c)) c (R.child c) → (R.child c).demand + (R.child c).lacks i ≤ w c + net.hits C c) :
    net.Orderly new n' b' := by
  refine ⟨R.forest h.forest, (R.enough (E := ∅) cascade le fun c _ wrap len => ?_).mono (by simp), fun i => ?_⟩
  · have := demand_le_of_not_wrap wrap; split_ifs at len <;> omega
  · obtain ⟨w, enough, le⟩ := size i
    refine (R.enough (E := R.exceptional) (w' := fun c => c.demand + c.lacks i) enough le fun c hc wrap len => ?_).mono (by omega)
    have := demand_le_of_not_wrap wrap
    have := four c hc wrap
    have := c.lacks_le i
    omega

/-- **A round query,** when no chain is ripe. No chain passes length six. -/
theorem query {p : Point r Tag W} (R : net.Regular old new {p}) (four : ∀ c ∈ new, c.wrap = false → 4 ≤ c.length)
    (rest : ∀ c ∈ old, ¬c.Ripe) (count : ∀ i, n' i ≤ n i + 1) (budget : b + 2 + R.exceptional.card ≤ b') :
    net.Orderly new n' b' ∧ ∀ c ∈ new, c.length ≤ 6 ∨ c ∈ old := by
  have cascade : net.Enough old Chain.demand 0 {p} := by
    intro S hS
    rw [sum_congr rfl fun c hc => (ite_eq_right (rest c (hS hc)) : c.demand = _), ← card_filter]
    rcases (S.filter (·.VeryLong)).eq_empty_or_nonempty with empty | ne
    · rw [empty, card_empty]; omega
    have := h.forest.card_lt (S := S.filter (·.VeryLong)) ((filter_subset ..).trans hS) (fun c hc => (mem_filter.1 hc).2) ne
    have := card_le_card (endpoints_mono (net := net) (filter_subset (·.VeryLong) S))
    have := le_card_sdiff {.inl p} (net.endpoints S)
    rw [card_singleton] at this
    rw [image_singleton]
    omega
  refine ⟨h.of_regular R four cascade (fun _ _ ext => ext.demand_le) fun i =>
    ⟨_, ((h.size i).give_up {p}).mono (by have := count i; rw [card_singleton]; omega), fun c _ ext => ?_⟩, fun c' hc' => ?_⟩
  · have := ext.demand_le; have := ext.lacks_le i; omega
  · obtain ⟨c, hc, -, ext⟩ | ⟨-, len⟩ := R.origin c' hc'
    exacts [(ext.short (cascade.single hc)).imp_right fun e : c' = c => e ▸ hc, .inl (R.length_le len)]

/-- **A step in the completion of the ripe chain `z`.** No other chain passes length six. -/
theorem complete (R : net.Regular old new C) (four : ∀ c ∈ new, c.wrap = false → 4 ≤ c.length) (hz : z ∈ old) (ripe : z.Ripe)
    (own : ∀ p ∈ C, ∃ d, net.endpoint z d = .inl p)
    (count : ∀ i, n' i = n i ∨ n' i = n i + 1 ∧ z.lacks i = 1 ∧
      (net.Extended C (R.fresh (R.child z)) z (R.child z) → (R.child z).lacks i = 0))
    (budget : b + R.exceptional.card ≤ b') :
    net.Orderly new n' b' ∧
      ∀ c ∈ new, c.length ≤ 6 ∨ c ∈ old ∧ c ≠ z ∨ c = R.child z ∧ net.Extended C (R.fresh c) z c := by
  have two : z.demand = 2 := ite_eq_left ripe
  have cascade := h.cascade.give_up_own hz own (k := 0) two.ge
  refine ⟨h.of_regular R four cascade (fun c _ ext => ?_) fun i => ?_, fun c' hc' => ?_⟩
  · have := ext.demand_le
    have := (R.child c).demand_le
    split_ifs with e
    exacts [by subst e; omega, by omega]
  · have count := count i
    refine ⟨_, ((h.size i).give_up_own hz own (k := n' i - n i) (by omega)).mono (by omega), fun c _ ext => ?_⟩
    have := ext.demand_le
    have := ext.lacks_le i
    have := (R.child c).demand_le
    split_ifs with e
    · subst e
      rcases count with _ | ⟨_, _, k⟩
      exacts [by omega, by have := k ext; omega]
    · omega
  · obtain ⟨c, hc, child, ext⟩ | ⟨-, len⟩ := R.origin c' hc'
    · by_cases e : c = z
      · exact .inr (.inr (e ▸ ⟨child.symm, ext⟩))
      have keeps := Enough.single cascade hc
      rw [ite_eq_right e] at keeps
      exact (ext.short keeps).imp_right fun k : c' = c => .inl (k ▸ ⟨hc, e⟩)
    · exact .inl (R.length_le len)

/-- **A cipher query** adds a chain that is not ripe and has a new endpoint. -/
theorem link {d : Bool} (sub : new ⊆ insert c old) (short : ¬c.Ripe)
    (own : ∀ c' ∈ old, ∀ e, net.endpoint c' e ≠ net.endpoint c d) (ne : net.endpoint c (!d) ≠ net.endpoint c d) :
    net.Orderly new n (b + 2) := by
  have : c.demand ≤ 1 := by rw [Chain.demand, ite_eq_right short]; split_ifs <;> omega
  exact ⟨h.forest.insert sub own ne, h.cascade.insert sub own (k := 0) this, fun i =>
    ((h.size i).insert sub own (k := 1) (by have := c.lacks_le i; omega)).mono (by omega)⟩

end Orderly
end Network
end SixRounds.Birthday
