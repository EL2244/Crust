import RandomShortening.Tower.Difference

/-!
# Differences of differences (Section 2.4, Lemma 9.5)

A *rung* is a fixed linear map on a layer that has small rank, yet a rank much larger than the entropy of its values. We
record only its kernel. Compose a rung with two of the maps that lead into its layer, and subtract: this gives a rung one
layer up, with half the entropy. A rung with very little entropy is incompatible with the small bias.
-/

noncomputable section

namespace RandomShortening

open Module Submodule

variable {F V W T : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The quotient by `U` is a nonzero map of small rank that kills `Θ`, and that is onto already from `G`. Here `G` is the
subspace in which the random map into the layer really varies. -/
structure IsRung (p : Params F) (Θ G U : Submodule F V) : Prop where
  kills : Θ ≤ U
  onto : U ⊔ G = ⊤
  nonzero : 0 < codim U
  small : codim U ≤ p.D ^ 5

/-- Some rung has values of at most `B` bits, and of at most `ϑ` bits per dimension. -/
def HasRung (p : Params F) (π : Law (V × T)) (Θ G : Submodule F V) (ϑ B : ℝ) : Prop :=
  ∃ U, IsRung p Θ G U ∧ topEntropy π U.mkQ ≤ B ∧ topEntropy π U.mkQ ≤ ϑ * codim U

/-- The random map into a layer is stable when composed with any rung. -/
def StableLayer (p : Params F) (μ : Law (V →ₗ[F] W)) (π : Law (V × T)) (Θ G : Submodule F W) : Prop :=
  ∀ U, IsRung p Θ G U → Stable p (μ.map (U.mkQ ∘ₗ ·)) π

variable [Finite W] {p : Params F} {μ : Law (V →ₗ[F] W)} {π : Law (V × T)} {Θ' G' : Submodule F W} {ϑ B : ℝ}

/-- The entropy of a rung of least rank is diffuse, since we could divide by a subspace that held more than its share. -/
theorem HasRung.exists_diffuse (rung : HasRung p (carry μ π) Θ' G' ϑ B) :
    ∃ U, IsRung p Θ' G' U ∧ valueEntropy (μ.map (U.mkQ ∘ₗ ·)) π ≤ B ∧ Diffuse F ϑ (carry (μ.map (U.mkQ ∘ₗ ·)) π) := by
  obtain ⟨U, ⟨hU, bits, ratio⟩, least⟩ := Set.exists_min_image _ codim (Set.toFinite {_U | _}) rung
  refine ⟨U, hU, bits, fun N => ?_⟩
  rw [entropyInside_eq]
  change topEntropy (carry μ π) U.mkQ - topEntropy (carry μ π) (fun y => N.mkQ (U.mkQ y)) ≤ _
  have le : U ≤ N.comap U.mkQ := U.ker_mkQ.ge.trans (LinearMap.ker_le_comap _)
  have dims : finrank F N + codim (N.comap U.mkQ) = codim U := by
    rw [codim_comap U.mkQ_surjective, finrank_add_codim, finrank_quotient_eq_codim]
  have coarser : topEntropy (carry μ π) (N.comap U.mkQ).mkQ ≤ topEntropy (carry μ π) fun y => N.mkQ (U.mkQ y) :=
    topEntropy_mono _ fun x y e => (Submodule.Quotient.eq _).2 (by
      rw [mem_comap, map_sub]
      exact (Submodule.Quotient.eq _).1 e)
  generalize N.comap U.mkQ = U' at le dims coarser
  rcases (finrank F N).eq_zero_or_pos with zero | pos
  · obtain rfl : U = U' := eq_of_le_of_finrank_le le (by have := finrank_add_codim U; have := finrank_add_codim U'; omega)
    rw [zero, Nat.cast_zero]
    linarith
  have enough : ϑ * codim U' ≤ topEntropy (carry μ π) U'.mkQ := by
    rcases (codim U').eq_zero_or_pos with zero | nonzero
    · simpa [zero] using topEntropy_nonneg (carry μ π) U'.mkQ
    by_contra! few
    have := least U' ⟨⟨hU.kills.trans le, top_le_iff.1 (hU.onto ▸ sup_le_sup_right le G'), nonzero,
      (codim_anti le).trans hU.small⟩, le_trans (topEntropy_mono _ fun x y e =>
        (Submodule.Quotient.eq _).2 (le ((Submodule.Quotient.eq _).1 e))) bits, few.le⟩
    omega
  rw [← dims, Nat.cast_add] at ratio
  linarith

variable [Finite V]

/-- Composing with a projection makes a map onto from `G`. -/
theorem exists_onto_from (A : V →ₗ[F] W) (G : Submodule F V) :
    ∃ U, LinearMap.ker A ≤ U ∧ U ⊔ G = ⊤ ∧ codim U = finrank F (G.map A) := by
  obtain ⟨C, hC⟩ := (G.map A).exists_isCompl
  have reach (y : W) : ∃ v ∈ G, y - A v ∈ C := by
    obtain ⟨_, ⟨v, hv, rfl⟩, c, hc, rfl⟩ := mem_sup.1 (hC.sup_eq_top ▸ mem_top : y ∈ G.map A ⊔ C)
    exact ⟨v, hv, by rwa [add_sub_cancel_left]⟩
  refine ⟨C.comap A, LinearMap.ker_le_comap _, eq_top_iff'.2 fun x => ?_, ?_⟩
  · obtain ⟨v, hv, h⟩ := reach (A x)
    exact mem_sup.2 ⟨x - v, by rwa [mem_comap, map_sub], v, hv, sub_add_cancel x v⟩
  · have onto : Function.Surjective (C.mkQ ∘ₗ A) := C.mkQ_surjective.forall.2 fun y =>
      (reach y).imp fun v h => ((Submodule.Quotient.eq _).2 h.2).symm
    have := codim_comap onto ⊥
    rw [comap_comp, comap_bot, ker_mkQ] at this
    rw [this, codim, finrank_bot, finrank_quotient_eq_codim, codim, ← finrank_add_eq_of_isCompl hC]
    omega

variable [Finite F]

/-- **One step up the ladder.** -/
theorem HasRung.climb (rung : HasRung p (carry μ π) Θ' G' ϑ B) (stable : StableLayer p μ π Θ' G') {Θ G : Submodule F V}
    (coherent : ∀ ψ ∈ μ.support, ∀ x ∈ Θ, ψ x ∈ Θ') (hG : 10 * codim G ≤ finrank F V) :
    HasRung p π Θ G (3 * ϑ) (B / 2 + 3 * p.a) := by
  obtain ⟨U', hU', bits, diffuse⟩ := rung.exists_diffuse
  obtain ⟨Z, hZ, Z', hZ', half, ratio⟩ := (stable U' hU').exists_short_difference diffuse G hG
  obtain ⟨U, kernel, onto, rank⟩ := exists_onto_from (Z - Z') G
  have coarser : topEntropy π U.mkQ ≤ topEntropy π ⇑(Z - Z') := topEntropy_mono _ fun x y e =>
    (Submodule.Quotient.eq _).2 (kernel (by rw [LinearMap.mem_ker, map_sub, e, sub_self]))
  have kills {Z} (hZ : Z ∈ (μ.map (U'.mkQ ∘ₗ ·)).support) {x} (hx : x ∈ Θ) : Z x = 0 := by
    obtain ⟨ψ, hψ, rfl⟩ := Law.mem_support_map.1 hZ
    exact (Quotient.mk_eq_zero _).2 (hU'.kills (coherent ψ hψ x hx))
  rw [← rank] at ratio
  refine ⟨U, ⟨fun x hx => kernel ?_, onto, Nat.pos_of_ne_zero fun zero => ?_, ?_⟩, by linarith, by linarith⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, kills hZ hx, kills hZ' hx, sub_self]
  · rw [zero, Nat.cast_zero, mul_zero] at ratio
    exact ratio.not_ge (topEntropy_nonneg _ _)
  · exact rank.trans_le ((finrank_le _).trans (stable U' hU').small)

/-- **The top of the ladder.** A rung whose rank is at least `20 g` times its entropy has at least `g / 3` bits. -/
theorem HasRung.g_le (rung : HasRung p (carry μ π) Θ' G' ϑ B) (stable : StableLayer p μ π Θ' G') (ϑ_nonneg : 0 ≤ ϑ)
    (thin : 20 * ϑ * p.g ≤ 1) : p.g ≤ 3 * B := by
  obtain ⟨U, hU, bits, diffuse⟩ := rung.exists_diffuse
  linarith [(stable U hU).g_le_valueEntropy diffuse ϑ_nonneg thin]

omit [Finite F] in
/-- There is room for a rung of the full rank `D ^ 5`. -/
theorem exists_isRung {Θ G : Submodule F V} (room : finrank F Θ + codim G + p.D ^ 5 ≤ finrank F V) :
    ∃ U, IsRung p Θ G U ∧ codim U = p.D ^ 5 := by
  obtain ⟨C, hC⟩ := G.exists_isCompl
  obtain ⟨U, le, dim⟩ := (Θ ⊔ C).exists_ge_finrank_eq (d := finrank F V - p.D ^ 5) (by
    have := finrank_add_le_finrank_add_finrank Θ C
    have := finrank_add_eq_of_isCompl hC
    have := finrank_add_codim G
    omega) (Nat.sub_le _ _)
  have rank : codim U = p.D ^ 5 := by have := finrank_add_codim U; omega
  exact ⟨U, ⟨le_sup_left.trans le, top_le_iff.1 (hC.symm.sup_eq_top ▸ sup_le_sup_right (le_sup_right.trans le) G),
    rank ▸ pow_pos p.D_pos 5, rank.le⟩, rank⟩

end RandomShortening
