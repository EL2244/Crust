import TweakableRounds.Extraction.Cut

/-!
# The type of the pattern (Proposition 9.1, Step 4)

Whatever stopped us in round `c` leads to a query `d` that came as far as that round in the forward phase.
-/

noncomputable section
namespace TweakableRounds.Trail.Cut
open Finset Function Equiv Setting History

variable {τ : Setting} {o : Outcome τ} {h : History o} {t : Trail h} (cut : t.Cut) (I : Finset ℕ) {ℓ d e : τ.ι} {i : ℕ}

open Classical in
/-- The pattern with this round `c` and these partners. Every followed query that satisfies (9.3) starts from a uniform state.
The paper's set Λ is a part of this one. -/
def pattern (type : PatternType) (d e : τ.ι) : Pattern τ :=
  let P : Pattern τ := { j := t.j, c := cut.c, partner := cut.partner, type, d, e, I, Λ := ∅ }
  { P with Λ := (P.J.erase t.j).filter cut.Isolated }

/-- `ℓ` is `j` or one of its partners. -/
def Listed (ℓ : τ.ι) : Prop := ℓ = t.j ∨ ∃ i, cut.c < i ∧ i ≤ τ.r ∧ cut.partner i = ℓ

/-- `ℓ` is `j`, or a completed query whose backward path comes as far as round `c`. -/
def Arrives (ℓ : τ.ι) : Prop := ℓ ≠ t.j → ℓ ∈ h.done ∧ o.m ℓ ≤ cut.c

/-- The type and the queries `d` and `e` describe what happens in round `c`. -/
structure Linked (type : PatternType) (d e : τ.ι) : Prop where
  restriction : (cut.pattern I type d e).Restriction
  link : (cut.pattern I type d e).Link o.T o.S t.states
  c_le_m : cut.c ≤ o.m d
  d_arrives : type.forward = false → cut.Arrives d
  e_arrives : cut.Arrives e

variable {cut I}

theorem mem_Λ {type : PatternType} :
    ℓ ∈ (cut.pattern I type d e).Λ ↔ ℓ ≠ t.j ∧ ℓ ∈ (cut.pattern I type d e).J ∧ cut.Isolated ℓ := by
  classical
  exact mem_filter.trans ((and_congr_left' mem_erase).trans and_assoc)

theorem arrives_of_isPartner (partner : t.IsPartner ℓ i) : cut.Arrives ℓ :=
  fun ne => ⟨(partner.meets ne).done, cut.m_le (partner.meets ne)⟩

theorem Listed.arrives (listed : cut.Listed ℓ) : cut.Arrives ℓ := by
  rcases listed with e | ⟨i, lt, le, rfl⟩
  exacts [absurd e, arrives_of_isPartner (cut.isPartner i lt le)]

/-- A left entry of round `c` is a forward or an adapted entry of another completed query. -/
theorem exists_owner {x : τ.X} (left : x ∈ h.left cut.c) :
    ∃ (d : τ.ι) (forward : Bool), d ∈ h.done ∧ d ≠ t.j ∧ cut.c ≤ o.m d ∧ (forward = false → cut.Arrives d) ∧
      x ∈ if forward then blocks (τ.output o.T o.S d cut.c) \ τ.asked cut.c else blocks (t.states d cut.c) := by
  obtain ⟨new, d, hd, block⟩ := mem_left.1 left
  obtain ⟨done, ne⟩ := t.owner d (by have := cut.b_le; clear * - this hd; grind)
  rcases hd with lt | ⟨-, e⟩
  · exact ⟨d, true, done, ne, lt.le, nofun, mem_sdiff.2 ⟨mem_blocks.2 (t.valid.state_eq_forward lt ▸ block), new⟩⟩
  · exact ⟨d, false, done, ne, e.ge, fun _ _ => ⟨done, e.le⟩, mem_blocks.2 (states_of_ne ne ▸ block)⟩

/-- Type 1: `j` or one of its partners is joined in round `c`. -/
theorem linked_collides (listed : cut.Listed d) (c_le_m : cut.c ≤ o.m d) (partner : t.IsPartner e cut.c) :
    cut.Linked I .collides d e where
  restriction := Pattern.mem_J₀.2 listed
  link := partner.collide
  c_le_m := c_le_m
  d_arrives _ := listed.arrives
  e_arrives := arrives_of_isPartner partner

/-- Types 2a and 2f: `j` or one of its partners falls into the left entry of another query. -/
theorem linked_falls (listed : cut.Listed e) (not_own : e = t.j ∨ o.m e < cut.c)
    (hits : Hits (h.left cut.c) (t.states e cut.c)) : ∃ forward d, cut.Linked I (.falls forward) d e := by
  obtain ⟨a, left⟩ := hits
  obtain ⟨d, forward, done, ne_j, c_le_m, d_arrives, mem⟩ := exists_owner left
  have ne : d ≠ e := by rintro rfl; exact not_own.elim ne_j (not_lt.2 c_le_m)
  refine ⟨forward, d, ⟨Pattern.mem_J₀.2 listed, ne⟩, ?_, c_le_m, d_arrives, listed.arrives⟩
  cases forward
  exacts [collide_of_hits done ne_j ne cut.b_le cut.le_r ⟨a, mem⟩, ⟨a, mem⟩]

/-- Types 3a and 3f: a query meets the trail for the first time in round `c`, and falls into a left entry in the same round. -/
theorem linked_bridges (meets : t.Meets e cut.c) (first : ∀ g, t.Meets e g → g ≤ cut.c)
    (hits : Hits (h.left cut.c) (h.state e cut.c)) : ∃ forward d, cut.Linked I (.bridges forward) d e := by
  have isolated := cut.isolated_of_hits meets.done hits meets.m_lt meets.b_lt le_rfl cut.le_r first
  have new : ¬cut.Listed e := by
    rintro (e | ⟨i, lt, le, rfl⟩)
    exacts [meets.ne e, not_le.2 lt (first i ((cut.isPartner i lt le).meets meets.ne))]
  obtain ⟨a', left⟩ := hits
  obtain ⟨a, a₀, shared, -⟩ := meets.shares
  obtain ⟨d, forward, -, -, c_le_m, d_arrives, mem⟩ := exists_owner left
  have ne : d ≠ e := by rintro rfl; exact not_lt.2 c_le_m meets.m_lt
  have elsewhere : a ≠ a' := by rintro rfl; exact t.avoids_left _ meets.b_lt cut.le_r ⟨a₀, shared ▸ left⟩
  rw [← states_of_ne meets.ne] at shared mem
  rw [← states_j] at shared
  exact ⟨forward, d, {
    c_le_m, d_arrives
    restriction := ⟨mt Pattern.mem_J₀.1 new, ne, mem_Λ.2 ⟨meets.ne, Pattern.mem_J.2 (.inr (.inl rfl)), isolated⟩⟩
    link := ⟨a, a', elsewhere, mem_blocks.2 ⟨a₀, shared.symm⟩, mem⟩
    e_arrives := arrives_of_isPartner (.inl meets) }⟩

/-- The five cases of Step 4. -/
theorem exists_linked (cut : t.Cut) (I : Finset ℕ) : ∃ type d e, cut.Linked I type d e := by
  rcases cut.reason with ends | ⟨b_lt, ℓ, g, meets, hits, ⟨lt, e⟩ | ⟨rfl, first⟩⟩
  · rcases ends ▸ t.ends with hits | ⟨join, blocked⟩
    · obtain ⟨_, _, linked⟩ := linked_falls (cut := cut) (I := I) (.inl rfl) (.inl rfl) (by rwa [states_j])
      exact ⟨_, _, _, linked⟩
    · exact ⟨_, _, _, linked_collides (.inl rfl) join.le (.inr ⟨rfl, blocked⟩)⟩
  · have listed : cut.Listed ℓ := .inr ⟨g, lt, meets.le_r, e⟩
    rcases lt_or_ge (o.m ℓ) cut.c with m_lt | join
    · obtain ⟨_, _, linked⟩ := linked_falls (I := I) listed (.inr m_lt) (by rwa [states_of_ne meets.ne])
      exact ⟨_, _, _, linked⟩
    · obtain ⟨_, partner⟩ := exists_partner b_lt cut.le_r
      exact ⟨_, _, _, linked_collides listed join partner⟩
  · obtain ⟨_, _, linked⟩ := linked_bridges (I := I) meets first hits
    exact ⟨_, _, _, linked⟩

end TweakableRounds.Trail.Cut
