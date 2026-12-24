import MappingClasses.Cover.Recognition
import MappingClasses.Closed.Periodic.Branched.HalfTwists

/-!
# Finite regular covers

A homomorphism from a deck group onto a finite group defines a cover. We count its edges and its punctures, as far as
the formula of Riemann and Hurwitz requires.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation Branched

namespace Orbifold

variable {Q U : Triangulation} {H : Type} [Group H] [Finite H] {ρ : Q.deck →* H}

/-- `U` is the cover of `Q` that belongs to the kernel of `ρ`. -/
structure IsRegularCover (U : Triangulation) (ρ : Q.deck →* H) : Prop where
  surjective : Function.Surjective ρ
  le : U.deck ≤ Q.deck
  mem_iff : ∀ γ : Q.deck, γ.1 ∈ U.deck ↔ ρ γ = 1

/-- The cover exists, and has at most `|H|` edges over each edge. -/
theorem exists_isRegularCover (onto : Function.Surjective ρ) :
    ∃ U, IsRegularCover U ρ ∧ U.size ≤ Nat.card H * Q.size := by
  choose s back using id onto
  let edge (a : H × Fin Q.size) := ((s a.1).1 (Q.liftEdge a.2).1, (s a.1).1 (Q.liftEdge a.2).2)
  have covers (x y) (farey : Farey x y) : ∃ γ ∈ ρ.ker.map Q.deck.subtype, (γ x, γ y) ∈ Set.range edge := by
    obtain ⟨δ, hδ, hx, hy⟩ := (Q.over_under farey).exists_deck (Q.over_liftEdge _)
    exact ⟨_, ⟨s (ρ ⟨δ, hδ⟩)⁻¹ * ⟨δ, hδ⟩, by simp [back], rfl⟩, ((ρ ⟨δ, hδ⟩)⁻¹, Q.under x y), by simp [edge, hx, hy]⟩
  obtain ⟨U, deck⟩ := exists_deck_eq (G := ρ.ker.map Q.deck.subtype) (fun _ ⟨γ, _, eq⟩ => eq ▸ deck_le_modular γ.2)
    (fun _ ⟨γ, _, eq⟩ => eq ▸ Q.eq_one_of_pow_eq_one γ.2 (by omega)) ⟨_, Set.finite_range edge, covers⟩
  refine ⟨U, ⟨onto, deck ▸ fun _ ⟨γ, _, eq⟩ => eq ▸ γ.2, fun γ => deck ▸
    ⟨fun ⟨δ, one, eq⟩ => Subtype.ext eq ▸ one, fun one => ⟨γ, one, rfl⟩⟩⟩, ?_⟩
  simpa only [Nat.card_prod, Nat.card_fin] using
    Nat.card_le_card_of_surjective (fun a => U.under (edge a).1 (edge a).2) fun e => by
      obtain ⟨γ, hγ, a, eq⟩ := covers _ _ (U.over_liftEdge e).farey
      exact ⟨a, by simpa only [eq] using ((U.over_liftEdge e).map (deck ▸ hγ)).under_eq⟩

/-- Over a puncture whose loop has order dividing `n` there lie at least `|H| / n` punctures. -/
theorem IsRegularCover.sum_le_vertices (h : IsRegularCover U ρ) {s : Finset ℕ} {p : ℕ → Cusp} {n : ℕ → ℕ}
    (distinct : Set.InjOn (fun j => Q.puncture (p j)) s) (orders : ∀ j ∈ s, 0 < n j ∧ ρ (around Q (p j)) ^ n j = 1) :
    ∑ j ∈ s, (Nat.card H : ℚ) / n j ≤ U.vertices := by
  classical
  obtain ⟨above, mem⟩ : ∃ above : ℕ → Finset ℕ, ∀ j w, w ∈ above j ↔ ∃ γ : Q.deck, U.puncture (γ.1 (p j)) = w :=
    ⟨fun j => (Finset.range U.size).filter fun w => ∃ γ : Q.deck, U.puncture (γ.1 (p j)) = w, fun j w =>
      Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨_, eq⟩ => Finset.mem_range.2 (eq ▸ U.puncture_lt _))⟩
  have many (j) (hj : j ∈ s) : Nat.card H ≤ (above j).card * n j := by
    choose γ eq using fun w : above j => (mem j w).1 w.2
    simpa [Nat.card_prod] using Nat.card_le_card_of_surjective
      (fun a : above j × Fin (n j) => ρ (γ a.1) * ρ (around Q (p j)) ^ a.2.val) <| h.surjective.forall.2 fun δ => by
        let w : above j := ⟨_, (mem j _).2 ⟨δ, rfl⟩⟩
        obtain ⟨ν, hν, moves⟩ := puncture_eq_iff.1 (eq w).symm
        obtain ⟨k, power⟩ := exists_eq_zpow_around (γ := (γ w)⁻¹ * (⟨ν, h.le hν⟩ * δ)) (Perm.inv_eq_iff_eq.2 moves)
        obtain ⟨pos, one⟩ := orders j hj
        have lt := Int.emod_lt_of_pos k (Int.natCast_pos.2 pos)
        obtain ⟨i, residue⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (b := n j) (by omega))
        refine ⟨(w, ⟨i, by omega⟩), ?_⟩
        show _ * _ ^ i = _
        rw [← zpow_natCast, ← residue, ← zpow_eq_zpow_emod' k one, ← map_zpow, ← power]
        simp [(h.mem_iff ⟨ν, h.le hν⟩).1 hν]
  have total : ∑ j ∈ s, (above j).card ≤ U.vertices := by
    rw [← Finset.card_biUnion, ← ncard_range_puncture, ← Set.ncard_coe_finset]
    · refine Set.ncard_le_ncard (fun w hw => ?_)
        ((Set.finite_lt_nat U.size).subset (Set.range_subset_iff.2 U.puncture_lt))
      obtain ⟨j, -, hw⟩ := Finset.mem_biUnion.1 hw
      exact ((mem j w).1 hw).elim fun _ eq => ⟨_, eq⟩
    refine fun i hi j hj ne => Finset.disjoint_left.2 fun w wi wj => ne (distinct hi hj ?_)
    obtain ⟨⟨γ, rfl⟩, δ, same⟩ := And.intro ((mem i w).1 wi) ((mem j w).1 wj)
    obtain ⟨ν, hν, eq⟩ := puncture_eq_iff.1 same.symm
    simpa only [puncture_deck_apply (h.le hν), puncture_deck_apply γ.2, puncture_deck_apply δ.2] using
      congrArg Q.puncture eq
  refine le_trans ?_ (Nat.cast_le.2 total)
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun j hj => (div_le_iff₀ (Nat.cast_pos.2 (orders j hj).1)).2 (mod_cast many j hj)

end Orbifold

end MappingClasses
