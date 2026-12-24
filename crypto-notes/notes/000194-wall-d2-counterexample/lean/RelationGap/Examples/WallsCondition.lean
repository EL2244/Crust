import RelationGap.Theorems

/-!
# Tests of the definition of D(2)

Theorem 1.1 would be cheap if the condition D(2) were too easy to meet. Here the 3-sphere fails both halves of D(2), and
every connected 2-complex meets it. The last theorem confirms that the coefficients in D(2) are modules over the fundamental
group.
-/

open Set

namespace RelationGap

/-- Every connected 2-complex satisfies D(2). -/
theorem two_complex_satisfiesD2 (Y : CWSpace) [PathConnectedSpace Y] (hY : Y.DimLE 2) : SatisfiesD2 Y :=
  hY.looksLike.satisfiesD2 (Y.attachment 2) hY.nonempty_universalCover

/-- If no multiple of a chain is a boundary, then some rational cocycle does not vanish on it, because ℚ is divisible. -/
theorem exists_cocycle {X : Type} [TopologicalSpace X] {n : ℕ} {z : Chain X n}
    (h : ∀ (k : ℤ) y, k • z = boundary y → k = 0) : ∃ φ : Chain X n →ₗ[ℤ] ℚ, (∀ y, φ (boundary y) = 0) ∧ φ z ≠ 0 := by
  let q := QuotientAddGroup.mk' (boundary (X := X) (n := n)).toAddMonoidHom.range
  have hq {c : Chain X n} : q c = 0 ↔ ∃ y, boundary y = c := QuotientAddGroup.eq_zero_iff c
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom (q.comp (zmultiplesHom _ z))
    ((injective_iff_map_eq_zero _).2 fun k hk => (hq.1 hk).elim fun y hy => h k y hy.symm) (Int.castAddHom ℚ)
  have one : φ (q z) = 1 := by simpa using DFunLike.congr_fun hφ 1
  exact ⟨(φ.comp q).toIntLinearMap, fun y => (congrArg φ (hq.2 ⟨y, rfl⟩)).trans φ.map_zero, one.trans_ne one_ne_zero⟩

/-- The 3-sphere, made of a vertex and a 3-cell, has a universal cover and fails each of the two conditions of D(2). -/
theorem three_sphere_fails : ∃ (S : CWSpace) (U : UniversalCover S), Nat.card (Σ n, S.Cell n) = 2 ∧ S.DimLE 3 ∧
    ¬ Subsingleton (Homology U 3) ∧ ∃ _ : DistribMulAction U.deck ℚ, ¬ U.H3Vanishes ℚ := by
  obtain ⟨P⟩ := nonempty_presentationComplex (Empty.elim : Empty → FreeGroup Empty)
  obtain ⟨Q⟩ := nonempty_filling P (.const _ (P.incl P.base)) fun _ _ => rfl
  have := Q.dimLE.pathConnected
  obtain ⟨U⟩ := Q.dimLE.nonempty_universalCover
  obtain ⟨cube, hcube⟩ := exists_isFundamental 3
  -- A lift τ of the 3-cell becomes a cycle z when a chain y over the vertex is taken away.
  let e : Q.X.Cell 3 := default
  obtain ⟨u, hu⟩ := U.isCoveringMap.surjective (Q.X.map e 0)
  obtain ⟨τ, hτ, -⟩ := U.isCoveringMap.exists_lift (Q.X.map e) 0 u hu
  have hsphere : boundary (Chain.map τ cube) ∈ chainsIn (U.proj ⁻¹' Q.X.below 2) 2 := by
    refine boundary_map τ cube ▸ map_mem_chainsIn (fun x hx => ?_) (mem_relCycles_succ.1 hcube.1).2
    rw [mem_preimage, ← U.proj.comp_apply, hτ]
    obtain hx | ⟨x, rfl⟩ := Disc.sphere_succ ▸ hx
    exacts [Q.map_box e x hx ▸ Q.incl_mem _ _ (P.incl_mem _), Q.map_lid e x ▸ Q.incl_mem _ _ (P.incl_mem _)]
  obtain ⟨y, hy, cycle⟩ := mem_relBoundaries.1 <|
    homologyVanishes_of_attachments (B := fun n => U.proj ⁻¹' Q.X.below n) (by simp)
      (fun n => (Q.X.attachment n).preimage U.isCoveringMap) Nat.one_lt_two (mem_relCycles_succ.2 ⟨hsphere, by simp⟩)
  rw [← map_sub, chainsIn_empty, Submodule.mem_bot] at cycle
  -- No multiple of its image is a boundary, so a cocycle φ on the sphere detects it.
  obtain ⟨φ, cocycle, detects⟩ := exists_cocycle (z := Chain.map U.proj (Chain.map τ cube - y)) fun k w hw =>
    Finsupp.single_eq_zero.1 <| (Q.X.attachment 3).eq_zero_of_cellChain hcube (m := .single e k) <|
      mem_relBoundaries.2 ⟨w, by simp [Q.dimLE.below_eq_univ], by
        simpa [← hw, cellChain, Chain.map_map, hτ, smul_sub] using
          Submodule.smul_mem _ k (map_mem_chainsIn (f := U.proj) (fun _ h => (Q.X.attachment 2).subset h) hy)⟩
  let _ : DistribMulAction U.deck ℚ := .compHom ℚ (1 : U.deck →* ℚ)
  refine ⟨Q.X, U, by simp [Q.card_cells], Q.dimLE, fun h => ?_, inferInstance, fun h => ?_⟩
  · obtain ⟨w, hw⟩ := relBoundaries_univ_empty.le <|
      subsingleton_homology_iff.1 h (relCycles_univ_empty.ge (show _ ∈ cycles U 3 from cycle))
    exact detects (by rw [← hw, ← boundary_map, cocycle])
  · obtain ⟨ψ, -, hψ⟩ := (U.h3Vanishes_iff ℚ).1 h (φ ∘ₗ Chain.map U.proj)
      (fun g c => by
        have : U.proj.comp (U.deckMap g) = U.proj := ContinuousMap.ext g.2
        rw [LinearMap.comp_apply, Chain.map_map, this]
        exact (one_mul _).symm)
      fun w => by simp [← boundary_map, cocycle]
    exact detects ((hψ _).trans (by rw [cycle, map_zero]))

/-- The deck group of any universal cover of a connected CW complex is its fundamental group. -/
theorem deck_eq_fundamentalGroup (Y : CWSpace) [PathConnectedSpace Y] (U : UniversalCover Y) :
    HasFundamentalGroup Y U.deck := U.hasFundamentalGroup_deck

end RelationGap
