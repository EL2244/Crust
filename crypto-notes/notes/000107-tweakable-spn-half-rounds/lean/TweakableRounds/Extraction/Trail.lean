import TweakableRounds.Extraction.Occurrence

/-!
# What the two sources of error have in common (Proposition 9.1, Step 1)

A colliding walk and a bad query both leave a *trail*: a backward run that collides in every round, until it either falls into a
left entry or reaches the round of its own join.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting History

variable {τ : Setting} {o : Outcome τ} {h : History o} {S' : τ.SBoxes} {j ℓ : τ.ι} {i : ℕ}

/-- Among the rounds from `a` to `r` with some property, there is a largest. -/
theorem exists_largest_round (p : ℕ → Prop) {a r : ℕ} (ha : p a) (le : a ≤ r) :
    ∃ b, a ≤ b ∧ b ≤ r ∧ p b ∧ ∀ i, b < i → i ≤ r → ¬p i := by
  classical
  exact ⟨Nat.findGreatest p r, Nat.le_findGreatest le ha, Nat.findGreatest_le r, Nat.findGreatest_spec le ha,
    fun _ => Nat.findGreatest_is_greatest⟩

/-- The states `v` of a query `j`, from round `r` down to round `b`. -/
structure Trail (h : History o) where
  j : τ.ι
  v : ℕ → τ.State
  b : ℕ
  valid : h.Valid
  m_le_b : o.m j ≤ b
  b_le_r : b ≤ τ.r
  /-- Above round `b` the trail collides in every round, -/
  collides : ∀ i, b < i → i ≤ τ.r → ¬Fresh (τ.used o.T h.S (h.done.erase j) i) (v i)
  /-- but never with a left entry. -/
  avoids_left : ∀ i, b < i → i ≤ τ.r → ¬Hits (h.left i) (v i)
  /-- It ends in a left entry, or in a join that is blocked for another reason. -/
  ends : Hits (h.left b) (v b) ∨ b = o.m j ∧ ¬Fresh (τ.asked b) (v b)
  /-- Fact (3). -/
  distinct : ∀ ℓ ∈ h.done, ℓ ≠ j → ∀ i, b ≤ i → i ≤ τ.r → (τ.t j, v i) ≠ (τ.t ℓ, h.state ℓ i)
  /-- Fact (4). -/
  not_bad : ∀ ℓ κ, b < κ → ¬h.BadAt ℓ κ
  /-- Fact (5): from round `b` on, the left entries belong to other completed queries. -/
  owner : ∀ d, b < o.m d ∨ d ∈ h.done ∧ o.m d = b → d ∈ h.done ∧ d ≠ j

/-- A colliding walk leaves a trail, which ends at its first left entry if there is one. -/
theorem History.CollidingWalk.exists_trail {ω : τ.ι × ℕ → τ.State} {first : τ.State} {v : ℕ → τ.State}
    (walk : h.CollidingWalk j S' ω τ.r first v) (next : h.Next j) (good : ¬h.Bad) : ∃ t : Trail h, t.j = j ∧ t.v = v := by
  obtain ⟨b, m_le_b, b_le_r, hb, above⟩ :=
    exists_largest_round (fun i => i = o.m j ∨ Hits (h.left i) (v i)) (.inl rfl) (o.m_le j)
  have collides (i) (le : b ≤ i) (hi : i ≤ τ.r) := mem_filter.1 (walk.collides i (m_le_b.trans le) hi)
  refine ⟨{
    j, v, b, m_le_b, b_le_r
    valid := next.valid
    collides := fun i lt le => ?_
    avoids_left := fun i lt le hits => above i lt le (.inr hits)
    ends := or_iff_not_imp_left.2 fun misses => ?_
    distinct := fun ℓ hℓ _ i le hi => (mem_filter.1 (collides i le hi).1).2 ℓ hℓ
    not_bad := fun ℓ κ _ bad => good ⟨ℓ, κ, bad⟩
    owner := fun d hd => ?_ }, rfl, rfl⟩
  · rw [erase_eq_of_notMem next.not_done, ← next.known_eq (by omega)]
    exact (collides i lt.le le).2
  · -- The round of the join has no backward entries.
    have e := hb.resolve_right misses
    refine ⟨e, fun fresh => (collides b le_rfl b_le_r).2 ⟨fresh.1, fun a known => ?_⟩⟩
    obtain ⟨ℓ, hℓ, block⟩ := (mem_known.1 known).resolve_left (fresh.2 a)
    have := next.m_le (ℓ := ℓ)
    exact misses ⟨a, mem_left.2 ⟨fresh.2 a, ℓ, by clear * - this hℓ e; grind, block⟩⟩
  · have done : d ∈ h.done := hd.elim (fun lt => next.furthest d (by omega)) (·.1)
    exact ⟨done, fun e => next.not_done (e ▸ done)⟩

/-- Of the bad queries, the one that falls into a left entry in the highest round leaves a trail. -/
theorem History.Bad.exists_trail (bad : h.Bad) (valid : h.Valid) : ∃ t : Trail h, t.j ∈ h.done ∧ t.v = h.state t.j := by
  obtain ⟨ℓ, κ, bad⟩ := bad
  obtain ⟨b, -, b_le_r, ⟨j, bad⟩, above⟩ := exists_largest_round (fun κ => ∃ ℓ, h.BadAt ℓ κ) ⟨ℓ, bad⟩ bad.le_r
  have m_lt := bad.m_lt
  exact ⟨{
    j, b, valid, b_le_r
    v := h.state j
    m_le_b := m_lt.le
    collides := bad.collides
    avoids_left := fun i lt le hits =>
      above i lt le ⟨j, bad.done, m_lt.trans lt, le, hits, fun i' lt' => bad.collides i' (lt.trans lt')⟩
    ends := .inl bad.hits
    distinct := fun ℓ _ ne i _ _ e => ne (output_distinct o.T h.S i e).symm
    not_bad := fun ℓ κ lt bad => above κ lt bad.le_r ⟨ℓ, bad⟩
    owner := fun d hd =>
      have lt : o.m j < o.m d := hd.elim m_lt.trans fun e => e.2 ▸ m_lt
      ⟨valid.furthest_first j bad.done d lt, fun e => lt.ne (e ▸ rfl)⟩ }, bad.done, rfl⟩

/-- A completed query has a left entry in the round of its join. -/
theorem History.Valid.hits_left (valid : h.Valid) (done : ℓ ∈ h.done) : Hits (h.left (o.m ℓ)) (h.state ℓ (o.m ℓ)) :=
  have fresh := (valid.fresh_at_stop ℓ (A := ∅) (by simp)).anti asked_subset_used
  ⟨⟨0, τ.one_le_w⟩, mem_left.2 ⟨fresh.2 _, ℓ, .inr ⟨done, rfl⟩, _, rfl⟩⟩

namespace Trail

variable (t : Trail h)

/-- The states of all queries: those of the trail for `j`, and those of the history for the others. -/
def states : τ.ι → ℕ → τ.State := update h.state t.j t.v

/-- Another completed query `ℓ` shares a block with the trail in round `i`, outside the attacker's entries. -/
structure Meets (ℓ : τ.ι) (i : ℕ) : Prop where
  done : ℓ ∈ h.done
  ne : ℓ ≠ t.j
  b_lt : t.b < i
  le_r : i ≤ τ.r
  shares : ∃ a a', h.state ℓ i a = t.v i a' ∧ t.v i a' ∉ τ.asked i

/-- The query `ℓ` accounts for the collision of the trail in round `i`. -/
def IsPartner (ℓ : τ.ι) (i : ℕ) : Prop := t.Meets ℓ i ∨ ℓ = t.j ∧ ¬Fresh (τ.asked i) (t.v i)

variable {t}

theorem states_j : t.states t.j = t.v := update_self ..
theorem states_of_ne (ne : ℓ ≠ t.j) : t.states ℓ = h.state ℓ := update_of_ne ne ..

/-- Fact (1). -/
theorem exists_partner (lt : t.b < i) (le : i ≤ τ.r) : ∃ ℓ, t.IsPartner ℓ i := by
  by_contra none
  have fresh : Fresh (τ.asked i) (t.v i) := not_not.1 fun h => none ⟨t.j, .inr ⟨rfl, h⟩⟩
  refine t.collides i lt le ⟨fresh.1, fun a used => ?_⟩
  obtain ⟨ℓ, hℓ, a', e⟩ := (mem_used.1 used).resolve_left (fresh.2 a)
  exact none ⟨ℓ, .inl ⟨mem_of_mem_erase hℓ, ne_of_mem_erase hℓ, lt, le, a', a, e, fresh.2 a⟩⟩

/-- Fact (2): the trail meets other queries only on their backward paths. -/
theorem Meets.m_lt (meets : t.Meets ℓ i) : o.m ℓ < i := by
  obtain ⟨a, a', e, new⟩ := meets.shares
  by_contra le
  exact t.avoids_left i meets.b_lt meets.le_r
    ⟨a', mem_left.2 ⟨new, ℓ, (lt_or_ge i (o.m ℓ)).imp_right fun _ => ⟨meets.done, by omega⟩, a, e⟩⟩

/-- By Fact (3), to share a block with another completed query is to collide with it. -/
theorem collide_of_hits {e d : τ.ι} (done : d ∈ h.done) (ne_j : d ≠ t.j) (ne : d ≠ e) (b_le : t.b ≤ i) (le : i ≤ τ.r)
    (hits : Hits (blocks (t.states d i)) (t.states e i)) : τ.Collide t.states i e d := by
  rw [Collide, ite_eq_right ne.symm, and_iff_right hits, states_of_ne ne_j]
  by_cases he : e = t.j
  · rw [he, states_j]
    exact t.distinct d done ne_j i b_le le
  · rw [states_of_ne he]
    exact fun same => ne (output_distinct o.T h.S i same).symm

theorem IsPartner.collide (partner : t.IsPartner ℓ i) : τ.Collide t.states i t.j ℓ := by
  rcases partner with meets | ⟨rfl, stale⟩
  · obtain ⟨a, a', e, -⟩ := meets.shares
    refine collide_of_hits meets.done meets.ne meets.ne meets.b_lt.le meets.le_r ⟨a', mem_blocks.2 ⟨a, ?_⟩⟩
    rwa [states_j, states_of_ne meets.ne]
  · rwa [Collide, ite_eq_left rfl, states_j]

theorem IsPartner.meets (partner : t.IsPartner ℓ i) (ne : ℓ ≠ t.j) : t.Meets ℓ i := partner.resolve_right fun e => ne e.1

end Trail
end TweakableRounds
