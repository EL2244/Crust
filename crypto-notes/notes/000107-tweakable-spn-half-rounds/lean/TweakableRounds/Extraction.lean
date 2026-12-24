import TweakableRounds.Extraction.Solution

/-!
# From collisions to patterns (Section 9)

There is no probability in this section. A colliding walk and a bad query both leave a trail of collisions (`Trail`). We follow
it, and the queries that it meets, as far as the first left entry or blocked join (`Cut`). The query responsible supplies the
collisions of the remaining rounds (`Link`). No left entry was followed, so the history is consistent with the constraint that
the followed entries form (`Solution`).
-/

noncomputable section
namespace TweakableRounds
open Finset Equiv Setting

variable {τ : Setting} {o : Outcome τ} {h : History o} {j : τ.ι} {S' : τ.SBoxes}

/-- A trail that runs backward through `S'`, apart from restarts, contains a pattern. -/
theorem Trail.exists_pattern (t : Trail h) (allows : h.Allows S') (ω : τ.ι × ℕ → τ.State)
    (runs : ∀ i, o.m t.j ≤ i → i ≤ τ.r → o.Decrypts S' t.j t.v i ∨ t.v i = ω (t.j, i)) :
    ∃ P : Pattern τ, P.Valid ∧ P.j = t.j ∧ P.Occurs h S' (P.pin h ω) := by
  obtain ⟨cut⟩ := t.nonempty_cut
  let I := (Icc cut.c τ.r).filter fun i => t.v i = ω (t.j, i)
  obtain ⟨type, d, e, linked⟩ := cut.exists_linked I
  have fits := linked.fits (filter_subset _ _)
  have same := fits.same (ω := ω) allows fun i c_le le_r => by
    split_ifs with hi
    · exact (mem_filter.1 (show i ∈ I from hi)).2
    · exact (runs i ((t.m_le_b.trans cut.b_le).trans c_le) le_r).resolve_right fun e =>
        hi (show i ∈ I from mem_filter.2 ⟨mem_Icc.2 ⟨c_le, le_r⟩, e⟩)
  exact ⟨_, fits.valid, rfl, fits.solution.of_same fits.valid same, fits.consistent allows same, fits.Λ_subset_done⟩

namespace History

/-- **Proposition 9.1(i).** Every colliding walk for the next query contains a pattern. -/
theorem CollidingWalk.exists_pattern {ω : τ.ι × ℕ → τ.State} {v : ℕ → τ.State}
    (walk : h.CollidingWalk j S' ω τ.r ((o.T τ.r (τ.t j)).symm (τ.y j)) v) (next : h.Next j) (good : ¬h.Bad)
    (allows : h.Allows S') : ∃ P : Pattern τ, P.Valid ∧ P.j = j ∧ P.Occurs h S' (P.pin h ω) := by
  obtain ⟨t, rfl, rfl⟩ := walk.exists_trail next good
  refine t.exists_pattern allows ω fun i m_le le_r => ?_
  rw [Outcome.Decrypts]
  split_ifs with lt
  · exact walk.step i m_le lt
  · obtain rfl : i = τ.r := by omega
    exact walk.start

/-- **Proposition 9.1(ii).** Every history with a bad query contains a pattern. -/
theorem Bad.exists_pattern (bad : h.Bad) (valid : h.Valid) (allows : h.Allows S') (ω : τ.ι × ℕ → τ.State) :
    ∃ P : Pattern τ, P.Valid ∧ P.Occurs h S' (P.pin h ω) := by
  obtain ⟨t, done, states⟩ := bad.exists_trail valid
  obtain ⟨P, hP, -, occurs⟩ := t.exists_pattern allows ω fun i _ le_r => .inl (states ▸ valid.decrypts allows done le_r)
  exact ⟨P, hP, occurs⟩

end History
end TweakableRounds
