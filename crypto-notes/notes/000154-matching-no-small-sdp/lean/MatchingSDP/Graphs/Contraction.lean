import MatchingSDP.Matching.Partners

/-!
# One slack matrix inside another

Let `p` map the vertices of `Γ'` to those of `Γ`, and suppose that every perfect matching of `Γ` comes from one of `Γ'`
by contracting the fibers of `p`. Then the slack matrix of `Γ` is a submatrix of that of `Γ'`: the row of an odd set is
the row of its preimage. This covers the renaming of vertices, their splitting into paths, and padding.
-/

namespace MatchingSDP

open Finset

variable {V V' : Type} {Γ : SimpleGraph V} {Γ' : SimpleGraph V'} {p : V' → V} {m : V → V} {m' : V' → V'} {exit : V → V'}

/-- Contracting the fibers of `p` turns the matching `m'` into `m`. The vertex `exit v` is matched to the fiber of
`m v`, and the other vertices of the fiber of `v` are matched among themselves. -/
structure Contracts (p : V' → V) (m' : V' → V') (m : V → V) (exit : V → V') : Prop where
  map_exit : ∀ v, p (exit v) = v
  partner_exit : ∀ v, m' (exit v) = exit (m v)
  inside : ∀ x, x ≠ exit (p x) → p (m' x) = p x

variable [Fintype V']

/-- The preimage of an odd set is odd, since all its vertices but the exits are paired off. -/
theorem Contracts.odd_preimage [DecidableEq V] (h : Contracts p m' m exit) (pairing : IsPairing Γ' m') {U : Finset V}
    (odd : Odd #U) : Odd #{x | p x ∈ U} := by
  classical
  obtain ⟨map_exit, partner_exit, inside⟩ := h
  have exits : #U = #{x | p x ∈ U ∧ x = exit (p x)} := by
    refine card_bij (fun v _ => exit v) ?_ ?_ fun x _ => ⟨p x, ?_⟩ <;> grind
  have others : Even #{x | p x ∈ U ∧ ¬x = exit (p x)} :=
    pairing.even_card fun x => by have := pairing.involutive x; have := partner_exit (p x); grind
  rw [← card_filter_add_card_filter_not fun x => x = exit (p x), filter_filter, filter_filter, ← exits]
  exact odd.add_even others

/-- As many edges leave the preimage of a set as leave the set. -/
theorem Contracts.card_leaving [DecidableEq V] (h : Contracts p m' m exit) (U : Finset V) :
    #{v ∈ U | m v ∉ U} = #{x | p x ∈ U ∧ p (m' x) ∉ U} := by
  obtain ⟨map_exit, partner_exit, inside⟩ := h
  refine card_bij (fun v _ => exit v) (by grind) (by grind) fun x hx => ⟨p x, ?_⟩
  have eq : x = exit (p x) := by by_contra ne; simp [inside x ne] at hx
  have leaves := (mem_filter.1 hx).2
  rw [eq, partner_exit, map_exit, map_exit] at leaves
  exact ⟨mem_filter.2 leaves, eq.symm⟩

variable [Fintype V] {ε s : ℝ}

theorem PsdRankAtLeast.of_contraction (h : PsdRankAtLeast (slackMatrix Γ ε) s) (p : V' → V)
    (lift : ∀ m, IsPairing Γ m → ∃ m' exit, IsPairing Γ' m' ∧ Contracts p m' m exit) :
    PsdRankAtLeast (slackMatrix Γ' ε) s := by
  classical
  rcases isEmpty_or_nonempty {M // Γ.IsPerfectMatching M} with none | ⟨⟨M₀⟩⟩
  · exact fun r _ => h r ⟨0, 0, fun _ => .zero, fun _ => .zero, fun _ => none.elim⟩
  choose m pairing edges using fun M : {M // Γ.IsPerfectMatching M} => exists_pairing M.2
  choose m' exit pairing' contracts using fun M => lift (m M) (pairing M)
  refine h.of_submatrix (fun U => ⟨_, (contracts M₀).odd_preimage (pairing' M₀) U.2⟩)
    (fun M => ⟨_, (pairing' M).isPerfectMatching⟩) fun U M => ?_
  rw [slackMatrix_apply, slackMatrix_apply, edges M, (pairing M).sum_cut, (pairing' M).sum_cut,
    (contracts M).card_leaving]
  simp [filter_filter]

/-- Renaming the vertices does not change the bound. -/
theorem PsdRankAtLeast.comap (h : PsdRankAtLeast (slackMatrix Γ ε) s) (e : V' ≃ V) :
    PsdRankAtLeast (slackMatrix (Γ.comap e) ε) s :=
  h.of_contraction e fun m pairing => ⟨fun x => e.symm (m (e x)), e.symm,
    ⟨by simp [pairing.adj], by simp [pairing.involutive]⟩, by constructor <;> simp⟩

end MatchingSDP
