import MatchingSDP.Formulations.Basic

/-!
# Perfect matchings as maps

In proofs, a perfect matching is best given by the map that sends each vertex to its partner. The edges that leave a set
`U` are then counted by the vertices of `U` whose partner is outside it.
-/

namespace MatchingSDP

open Finset

variable {V : Type} {Γ Γ' : SimpleGraph V} {m : V → V} {M : Set (Sym2 V)}

/-- `m` sends each vertex to its partner in a perfect matching of `Γ`. -/
structure IsPairing (Γ : SimpleGraph V) (m : V → V) : Prop where
  adj : ∀ v, Γ.Adj v (m v)
  involutive : ∀ v, m (m v) = v

/-- The edges between partners. -/
def pairs (m : V → V) : Set (Sym2 V) := Set.range fun v => s(v, m v)

theorem IsPairing.mem_pairs (h : IsPairing Γ m) {u v : V} : s(u, v) ∈ pairs m ↔ m u = v := by
  have := h.involutive
  simp only [pairs, Set.mem_range, Sym2.eq_iff]
  grind

theorem IsPairing.isPerfectMatching (h : IsPairing Γ m) : Γ.IsPerfectMatching (pairs m) :=
  let H : Γ.Subgraph := ⟨.univ, (m · = ·), fun e => e ▸ h.adj _, fun _ => trivial, ⟨fun v _ e => e ▸ h.involutive v⟩⟩
  ⟨H, H.isPerfectMatching_iff.2 fun _ => existsUnique_eq', Set.ext (Sym2.ind fun _ _ => h.mem_pairs.symm)⟩

theorem exists_pairing (h : Γ.IsPerfectMatching M) : ∃ m, IsPairing Γ m ∧ M = pairs m := by
  obtain ⟨H, perfect, rfl⟩ := h
  choose m adj unique using H.isPerfectMatching_iff.1 perfect
  have pairing : IsPairing Γ m := ⟨fun v => H.adj_sub (adj v), fun v => (unique _ _ (adj v).symm).symm⟩
  refine ⟨m, pairing, Set.ext (Sym2.ind fun v w => Iff.trans ?_ pairing.mem_pairs.symm)⟩
  exact ⟨fun h => (unique v w h).symm, fun e => e ▸ adj v⟩

theorem isPerfectMatching_mono (h : Γ.IsPerfectMatching M) (le : Γ ≤ Γ') : Γ'.IsPerfectMatching M := by
  obtain ⟨m, pairing, rfl⟩ := exists_pairing h
  exact IsPairing.isPerfectMatching ⟨fun v => le (pairing.adj v), pairing.involutive⟩

/-- A set that no edge of the matching leaves has an even number of vertices. -/
theorem IsPairing.even_card (h : IsPairing Γ m) {U : Finset V} (closed : ∀ v ∈ U, m v ∈ U) : Even #U := by
  have : ∑ _v ∈ U, (1 : ZMod 2) = 0 :=
    sum_involution (fun v _ => m v) (fun _ _ => rfl) (fun v _ _ => (h.adj v).ne') closed fun v _ => h.involutive v
  simpa [ZMod.natCast_eq_zero_iff_even] using this

variable [Fintype V]

theorem mem_cut {U : Finset V} {u v : V} : s(u, v) ∈ cut U ↔ (u ∈ U ↔ v ∉ U) := by
  simp only [cut, mem_filter, mem_univ, true_and, Sym2.eq_iff]
  grind

theorem IsPairing.sum_cut [DecidableEq V] (h : IsPairing Γ m) (U : Finset V) :
    ∑ e ∈ cut U, incidence (pairs m) e = #{v ∈ U | m v ∉ U} := by
  rw [sum_incidence]
  refine congrArg _ (card_bij (fun v _ => s(v, m v)) ?_ ?_ (Sym2.ind fun u v => ?_)).symm <;>
    simp only [mem_filter, mem_cut, h.mem_pairs, Sym2.eq_iff] <;> grind [h.involutive]

theorem slackMatrix_apply (ε : ℝ) (U : {U : Finset V // Odd #U}) (M : {M // Γ.IsPerfectMatching M}) :
    slackMatrix Γ ε U M = ∑ e ∈ cut U.1, incidence M.1 e - 1 + ε := by
  rw [sum_incidence]; rfl

/-- **The odd-set inequality.** Some edge of a perfect matching leaves every odd set. -/
theorem one_le_sum_cut (h : Γ.IsPerfectMatching M) {U : Finset V} (odd : Odd #U) : 1 ≤ ∑ e ∈ cut U, incidence M e := by
  classical
  obtain ⟨m, hm, rfl⟩ := exists_pairing h
  rw [hm.sum_cut, Nat.one_le_cast, one_le_card, filter_nonempty_iff]
  by_contra! closed
  exact Nat.not_even_iff_odd.2 odd (hm.even_card closed)

end MatchingSDP
