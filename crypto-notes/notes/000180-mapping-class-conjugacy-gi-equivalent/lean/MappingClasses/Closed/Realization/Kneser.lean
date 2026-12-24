import Shared.Algebra.Groups.Subgroups
import MappingClasses.Closed.Realization.Standard
import MappingClasses.Closed.Realization.Pictures.Drilling

/-!
# Kneser's theorem

Let a map from a hyperbolic orbifold to itself permute the cone points. Then it can be deformed so that nothing else is
mapped to them, and its degree is `0` or `±1`. For a surface with one marked point, this contains Nielsen's theorem that
every automorphism of the fundamental group lifts to the free group.

The proof is in the folder `Pictures`, whose files are to be read in the order `Cancellation`, `Faces`, `Quasimorphism`,
`Degree`, `Drilling`. This file translates the result into the language of standard generators.
-/

noncomputable section

namespace MappingClasses

open Equiv Pictures

namespace Orbifold

/-- **Kneser's theorem.** Let `G` be the group of the hyperbolic orbifold that arises when the punctures of `Q` are
replaced by cone points. The elements `X` describe a map from this orbifold to itself that permutes the cone points by
`τ`. The map is homotopic to one that comes from the punctured surface, and has degree `ε = 0` or `±1` at each
puncture. -/
theorem IsStandard.kneser {Q : Triangulation} {σ : Shape} {S : Letter → Q.deck} {cusp : ℕ → Cusp}
    (std : IsStandard Q σ S cusp) {G : Type} [Group G] {η : Q.deck →* G} (closed : σ.PresentsClosed fun l => η (S l))
    (hyperbolic : σ.IsHyperbolic fun l => η (S l)) {X : Letter → G} (relator : σ.relator X = 1) {τ : ℕ → ℕ}
    (perm : (σ.holes.map τ).Perm σ.holes) (cones : ∀ j ∈ σ.holes, ∃ m : ℕ, IsConj (η (S (.x (τ j))) ^ m) (X (.x j))) :
    ∃ (Y : Letter → Q.deck) (ε : ℤ), (∀ l ∈ σ.letters, η (Y l) = X l) ∧ σ.relator Y = 1 ∧ (ε = 0 ∨ ε = 1 ∨ ε = -1) ∧
      ∀ j ∈ σ.holes, IsConj (S (.x (τ j)) ^ ε) (Y (.x j)) := by
  have mem {j} (hj : j ∈ σ.holes) : τ j ∈ σ.holes := perm.subset (List.mem_map_of_mem hj)
  have loop {j} (hj : j ∈ σ.holes) : loopAt Q (cusp j) = S (.x j) := Subtype.ext (std.loop j hj).symm
  have unique (p : Cusp) : ∃! j, j ∈ σ.holes ∧ Q.puncture (cusp (τ j)) = Q.puncture p := by
    obtain ⟨_, ⟨hi, same⟩, only⟩ := std.existsUnique p
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (perm.symm.subset hi)
    exact ⟨j, ⟨hj, same⟩, fun i h => List.inj_on_of_nodup_map (perm.nodup_iff.2 σ.nodup) h.1 hj (only _ ⟨mem h.1, h.2⟩)⟩
  have size := std.euler_formula.symm
  have negative : (σ.holes.map fun j => 1 / (orderOf (η (loopAt Q (cusp (τ j)))) : ℚ)).sum < (Q.size / 6 : ℕ) := by
    have same := (perm.map fun j => 1 / (orderOf (η (S (.x j))) : ℚ)).sum_eq
    have cast := congrArg (Nat.cast (R := ℚ)) size
    rw [List.map_map, ← List.sum_toFinset (fun j => 1 / (orderOf (η (S (.x j))) : ℚ)) σ.nodup] at same
    rw [Shape.IsHyperbolic, ← List.sum_toFinset _ σ.nodup, Finset.sum_sub_distrib, ← same, Finset.sum_const,
      List.toFinset_card_of_nodup σ.nodup, nsmul_one, Function.comp_def] at hyperbolic
    rw [List.map_congr_left fun j hj => by rw [loop (mem hj)]]
    push_cast at cast
    linarith
  -- Lift the map letter by letter. The relator then holds up to the orders of the cone points.
  have onto := closed.surjective
  have lift (l : Letter) : ∃ (y : Q.deck) (k : ℤ), η y = X l ∧
      ∀ j ∈ σ.holes, l = .x j → IsConj (loopAt Q (cusp (τ j)) ^ k) y := by
    by_cases hole : ∃ j ∈ σ.holes, l = .x j
    · obtain ⟨j, hj, rfl⟩ := hole
      obtain ⟨m, u, eq⟩ := (cones j hj).imp fun _ => isConj_iff.1
      obtain ⟨u, rfl⟩ := onto u
      refine ⟨u * S (.x (τ j)) ^ m * u⁻¹, m, by simpa using eq, ?_⟩
      rintro _ - ⟨⟩
      exact isConj_iff.2 ⟨u, by rw [loop (mem hj), zpow_natCast]⟩
    · exact (onto (X l)).imp fun _ eq => ⟨0, eq, fun j hj eq => (hole ⟨j, hj, eq⟩).elim⟩
  choose Y k lifts conj using lift
  have : (Subgroup.closure (coneRelators η)).Normal := Subgroup.closure_normal fun γ ⟨killed, x, t, conj⟩ u =>
    Subgroup.subset_closure ⟨by simp [killed], x, t, conj.trans (isConj_iff.2 ⟨u, rfl⟩)⟩
  have ker := std.ker_le_of_pow_mem closed.toPresents (fun _ _ => rfl) (.closure (coneRelators η)) fun j hj =>
    Subgroup.subset_closure ⟨by rw [map_pow, pow_orderOf_eq_one], cusp j, orderOf (η (S (.x j))), by
      rw [loop hj, zpow_natCast]⟩
  obtain ⟨Y', ε, agree, small, spans⟩ := exists_spans (k := fun j => k (.x j)) unique size
    (fun j hj => loop (mem hj) ▸ (closed.finite _ (mem hj)).orderOf_pos) negative (fun j hj => conj _ j hj rfl)
    (ker (by simpa only [MonoidHom.mem_ker, Shape.map_relator, lifts] using relator))
  exact ⟨Y', ε, fun l hl => (agree l hl).trans (lifts l), spans.relator, by omega,
    fun j hj => loop (mem hj) ▸ spans.conj j hj⟩

end Orbifold

end MappingClasses
