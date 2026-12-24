import RelationGap.Background.CellularChains

/-!
# Lemma 5.2(a): an almost acyclic 2-complex has no 2-cycle modulo a prime
-/

open Set

namespace RelationGap

/-- If the boundary of a combination of 2-cells is divisible by p, then so is the combination. -/
theorem AlmostAcyclic.independentModPrimes {Y : CWSpace} {S J : Type} {r : J → FreeGroup S} (h : AlmostAcyclic Y)
    (hY : Y.DimLE 2) (P : Y.Spells r) : IndependentModPrimes r := by
  obtain ⟨-, h₂, h₁⟩ := h
  intro p hp m hm
  have cells := hY.below_eq_univ ▸ P.attachment_two
  -- The boundary of the chain m is p • c, up to a boundary in the 1-skeleton.
  obtain ⟨c, hc, y, hy, hm⟩ : ∃ c ∈ chainsIn (Y.below 2) 1, ∃ y ∈ chainsIn (Y.below 2) 2,
      boundary (cellChain (fun j => Y.map (P.twoCell j)) Disc.square m - y) = p • c := by
    obtain ⟨k, hk⟩ : ∃ k : S →₀ ℤ, Finsupp.linearCombination ℤ (fun j => exponentSum (r j)) m = p • k :=
      ⟨.mapRange (· / (p : ℤ)) (by simp) _, Finsupp.ext fun s => (Int.mul_ediv_cancel' (hm s)).symm⟩
    obtain ⟨y, hy, e⟩ := mem_relBoundaries.1 (P.boundary_cellChain (fun j => j) m)
    rw [chainsIn_empty, Submodule.mem_bot, hk, map_nsmul, sub_right_comm, sub_eq_zero, ← map_sub] at e
    exact ⟨_, relCycles_le_chainsIn (P.attachment_one.cellChain_mem isFundamental_interval k), y, hy, e⟩
  -- Since H₁ is torsion-free, c is the boundary of some x.
  obtain ⟨x, rfl⟩ : ∃ x, boundary x = c := by
    have cycle : boundary c = 0 := Finsupp.ext fun σ => by
      simpa [hp.ne_zero] using DFunLike.congr_fun (congrArg boundary hm).symm σ
    obtain ⟨q, -, hq⟩ := exists_homologyClass Y 1
    refine (hq ⟨c, cycle⟩).1 (IsAddTorsionFree.nsmul_right_injective hp.ne_zero ?_)
    show p • q _ = p • 0
    rw [smul_zero, ← map_nsmul]
    exact (hq _).2 ⟨_, hm⟩
  -- Since H₂ is zero, m and p • x are homologous, so they have the same coefficients on the 2-cells.
  obtain ⟨k, hk⟩ := cells.exists_cellChain Disc.square_isFundamental (mem_relCycles_succ.2 ⟨by simp, hc⟩)
  have null : cellChain (fun j => Y.map (P.twoCell j)) Disc.square m - y - p • x ∈ relBoundaries univ (Y.below 2) 2 :=
    relBoundaries_mono subset_rfl (empty_subset _) <| subsingleton_homology_iff.1 h₂ <|
      mem_relCycles_succ.2 ⟨by simp, by rw [map_sub, hm, map_nsmul, sub_self]; exact zero_mem _⟩
  have : m - p • k = 0 := cells.eq_zero_of_cellChain Disc.square_isFundamental <|
    mem_of_rearrange (add_mem (add_mem null (chainsIn_le_relBoundaries hy)) (nsmul_mem hk p))
      (by rw [map_sub, map_nsmul, smul_sub]; abel)
  exact fun j => ⟨k j, by simp [sub_eq_zero.1 this]⟩

end RelationGap
