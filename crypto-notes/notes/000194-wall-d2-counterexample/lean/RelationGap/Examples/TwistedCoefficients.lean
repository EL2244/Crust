import RelationGap.Theorems

/-!
# A test of the coefficients in D(2)

The 3-sphere fails D(2) for reasons that ordinary homology sees. Here is a complex that fails it only through the action of
the fundamental group on the coefficients. Attach a 3-cell to S¹ ∨ S² along 2 − t ∈ ℤ[t, t⁻¹] = π₂, as in Example 4.35 of
Hatcher's *Algebraic Topology*. Where the action is trivial, t counts as 1 and the 3-cell cancels the 2-cell. In the
universal cover, multiplication by 2 − t is injective, so H₃ is zero. But 2 − t is not a unit, so some H³ is not zero.
-/

noncomputable section

open Set Finsupp

namespace RelationGap

namespace Twisted

/-! ## Two facts about 2 − t -/

theorem exists_max {α : Type} (x : α →₀ ℤ) {P : α → Prop} {a : α} (ha : P a) : ∃ b, P b ∧ ∀ c, P c → |x c| ≤ |x b| := by
  obtain ⟨B, hB⟩ := (x.finite_range.image abs).bddAbove
  obtain ⟨_, ⟨b, hb, rfl⟩, h⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ b, P b ∧ |x b| = z)
    ⟨B, by rintro _ ⟨b, -, rfl⟩; exact hB ⟨_, ⟨b, rfl⟩, rfl⟩⟩ ⟨_, a, ha, rfl⟩
  exact ⟨b, hb, fun c hc => h _ ⟨c, hc, rfl⟩⟩

/-- Multiplication by 2 − t is injective, -/
theorem eq_zero {α : Type} {x : α →₀ ℤ} {f : α → α} {P : α → Prop} (hP : ∀ a, P a → P (f a))
    (h : ∀ a, P a → 2 * x a = x (f a)) (a : α) (ha : P a) : x a = 0 := by
  obtain ⟨b, hb, max⟩ := exists_max x ha
  have := max _ (hP b hb)
  rw [← h b hb, abs_mul, abs_two] at this
  exact abs_nonpos_iff.1 (by linarith [max a ha])

/-- and it misses the generator unless t fixes it. -/
theorem fixed {α : Type} {x : α →₀ ℤ} {f : α → α} {t : α} (h : ∀ a ≠ t, 2 * x a = x (f a))
    (ht : 2 * x t = x (f t) + 1) : f t = t := by
  by_contra ne
  obtain ⟨b, -, max⟩ := exists_max x (P := fun _ => True) (a := t) trivial
  have small (a) (ha : a ≠ t) : 2 * |x a| ≤ |x b| := by
    have := max (f a) trivial
    rwa [← h a ha, abs_mul, abs_two] at this
  have := small _ ne
  obtain rfl | hb := eq_or_ne b t
  · cases abs_cases (x b) <;> cases abs_cases (x (f b)) <;> omega
  · have := small b hb
    have := max t trivial
    cases abs_cases (x t) <;> cases abs_cases (x (f t)) <;> omega

theorem mapDomain_at {α β : Type} {f : α → β} (hf : f.Injective) (x : α →₀ ℤ) (a : α) : mapDomain f x (f a) = x a :=
  mapDomain_apply' univ x (subset_univ _) hf.injOn trivial

/-! ## The sphere -/

open Derivation in
/-- A sphere D, the same again, and then D backward, at the far end of the loop ε. -/
theorem exists_sphere {W K : Type} [TopologicalSpace W] [TopologicalSpace K] {ι : C(W, K)} {w : W} {L : Set K}
    (hL : ∀ x, ι x ∈ L) (ε : Path w w) (D : Derivation ι (.refl w) (.refl w)) :
    ∃ (S : Derivation ι (.refl w) (.refl w)) (κ κ' : C(I × I, I × I)), S.square.comp κ = D.square ∧
      S.square.comp κ' = D.square ∧ ∀ ⦃E : Type⦄ [TopologicalSpace E] ⦃p : C(E, K)⦄, IsCoveringMap p →
        ∀ H : C(I × I, E), p.comp H = S.square →
          tally (p ⁻¹' L) H = 2 • tally (p ⁻¹' L) (H.comp κ) - tally (p ⁻¹' L) (H.comp κ') ∧
          ∃ η : Path (H (κ (1, 1))) (H (κ' (1, 1))), ∀ s, p (η s) = ι (ε s) := by
  obtain ⟨C, hC⟩ := exists_hidden_of_eq (γ := ε) hL rfl
  let M := (D.beside D).beside ((C.beside D.mirror).beside C.mirror)
  obtain ⟨below, hbelow⟩ := exists_hidden_of_eq (γ := .refl w)
    (δ := ((Path.refl w).trans (.refl w)).trans ((ε.trans (Path.refl w).symm).trans ε.symm)) hL (by simp)
  obtain ⟨above, habove⟩ := exists_hidden_of_eq (δ := .refl w)
    (γ := ((Path.refl w).trans (.refl w)).trans ((ε.trans (Path.refl w).symm).trans ε.symm)) hL (by simp)
  let mid := (rectangle I.half 1 0 1).comp (rectangle 0 I.half 0 1)
  let l := rectangle 0 1 0 I.half
  let r := rectangle 0 1 I.half 1
  have upper := stack_upper below (M.stack above)
  refine ⟨below.stack (M.stack above), (mid.comp l).comp r, (((mid.comp r).comp l).comp r).comp (rectangle 0 1 1 0),
    lift_piece (lift_piece (lift_piece upper (stack_lower _ _)) (beside_left _ _)) (beside_right _ _),
    lift_piece (lift_piece (lift_piece (lift_piece (lift_piece upper (stack_lower _ _)) (beside_right _ _))
      (beside_left _ _)) (beside_right _ _)) (mirror_reflect _), fun E _ p hp H whole => ?_⟩
  have upper := lift_piece whole (stack_upper _ _)
  have middle := lift_piece upper (stack_lower _ _)
  have twice := lift_piece middle (beside_left _ _)
  have back := lift_piece middle (beside_right _ _)
  have out := lift_piece back (beside_left _ _)
  have first := lift_piece twice (beside_left _ _)
  have second := lift_piece twice (beside_right _ _)
  have path := lift_piece out (beside_left _ _)
  have third := lift_piece out (beside_right _ _)
  have top {H : C(I × I, E)} (hH : p.comp H = D.square) : H (1, 1) = H (1, 0) :=
    DFunLike.congr_fun (hp.lift_unique (g := { toFun s := H (1, s) }) (g' := .const I (H (1, 0)))
      (by ext s; simp [← p.comp_apply H, hH]) 0 rfl) 1
  have same := hp.lift_unique (first.trans second.symm) (1, 0) ((top first).symm.trans (by simp))
  refine ⟨?_, ⟨{ toFun s := H ((((mid.comp r).comp l).comp l) (1, s)) }, ?_, ?_⟩,
    fun s => (DFunLike.congr_fun path (1, s)).trans (C.top s)⟩
  · rw [tally_stack hL whole, tally_stack hL upper, tally_beside hL middle, tally_beside hL twice, tally_beside hL back,
      tally_beside hL out, hbelow hp _ (lift_piece whole (stack_lower _ _)),
      habove hp _ (lift_piece upper (stack_upper _ _)), hC hp _ path,
      hC.mirror hL hp _ (lift_piece back (beside_right _ _)), (framed hL _ third).tally_reflect, same, two_smul]
    simp only [zero_add, add_zero, sub_eq_add_neg]
    rfl
  · simp [mid, l, r]
  · simp [mid, l, r]

/-! ## Homology and cohomology of the covers -/

variable {E : Type} [TopologicalSpace E] {X : CWSpace} {p : C(E, X)}

/-- The cells of a cover. -/
abbrev Lift (p : C(E, X)) (n : ℕ) : Type := LiftedCell p (X.map (n := n))

/-- The boundary of every lift τ of a 3-cell is twice the 2-cell a τ less the 2-cell b τ. -/
def Bounds (p : C(E, X)) (cube : Chain (Disc 3) 3) (a b : Lift p 3 → Lift p 2) : Prop :=
  ∀ τ, boundary (Chain.map τ.map cube) - (2 • Chain.map (a τ).map Disc.square - Chain.map (b τ).map Disc.square) ∈
    relBoundaries (p ⁻¹' X.below 3) (p ⁻¹' X.below 2) 2

theorem skeleton (hp : IsCoveringMap p) {n k : ℕ} (hk : n < k) : HomologyVanishes (p ⁻¹' X.below (n + 1)) ∅ k :=
  homologyVanishes_of_attachments (B := fun n => p ⁻¹' X.below n) (by simp) (fun n => (X.attachment n).preimage hp) hk

/-- Such a cover has no homology above degree two. -/
theorem Bounds.homology {cube : Chain (Disc 3) 3} {a b : Lift p 3 → Lift p 2} (h : Bounds p cube a b)
    (hp : IsCoveringMap p) (hX : X.DimLE 3) (hcube : IsFundamental cube) (ha : a.Injective) (hb : b.Bijective) :
    ∀ i > 2, Subsingleton (Homology E i) := by
  intro i hi
  have all : p ⁻¹' X.below (3 + 1) = univ := by simp [hX.below_eq_univ]
  refine subsingleton_homology_iff.2 (all ▸ ?_)
  obtain hi | rfl := (Nat.succ_le_of_lt hi).lt_or_eq
  · exact skeleton hp hi
  have balls := (X.attachment 3).preimage hp
  have discs := (X.attachment 2).preimage hp
  have cells (m : Lift p 3 →₀ ℤ) : boundary (cellChain LiftedCell.map cube m) -
      cellChain LiftedCell.map Disc.square (2 • mapDomain a m - mapDomain b m) ∈
        relBoundaries (p ⁻¹' X.below 3) (p ⁻¹' X.below 2) 2 := by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' h h' =>
      exact mem_of_rearrange (add_mem h h') (by simp only [mapDomain_add, map_add, map_sub, smul_add, map_nsmul]; abel)
    | single τ k => exact mem_of_rearrange (Submodule.smul_mem _ k (h τ)) (by simp [smul_sub, two_smul])
  intro z hz
  have cycle : boundary z = 0 := by simpa using (mem_relCycles_succ.1 hz).2
  obtain ⟨m, hm⟩ := balls.exists_cellChain hcube (relCycles_mono subset_rfl (empty_subset _) hz)
  obtain ⟨y, hy, rest⟩ := mem_relBoundaries.1 hm
  have zero := discs.eq_zero_of_cellChain Disc.square_isFundamental (m := 2 • mapDomain a m - mapDomain b m) <|
    mem_of_rearrange (neg_mem (add_mem (boundary_mem_relBoundaries rest) (cells m)))
      (by simp only [map_sub, cycle, boundary_boundary]; abel)
  obtain rfl : m = 0 := Finsupp.ext fun τ => eq_zero (P := fun _ => True) (f := fun τ => Function.surjInv hb.2 (a τ))
    (fun _ _ => trivial) (fun τ _ => by
      have := DFunLike.congr_fun zero (a τ)
      rw [Finsupp.sub_apply, Finsupp.smul_apply, mapDomain_at ha, ← Function.surjInv_eq hb.2 (a τ),
        mapDomain_at hb.1] at this
      simpa [sub_eq_zero] using this) τ trivial
  rw [map_zero, sub_zero] at rest
  have := skeleton hp (n := 2) (k := 3) (by decide) (mem_relCycles_succ.2 ⟨rest, by simp [cycle]⟩)
  exact mem_of_rearrange (add_mem (relBoundaries_mono balls.subset subset_rfl this) (boundary_mem_relBoundaries hy))

/-- Take as coefficients the 3-chains of the cover, modulo boundaries and chains over the 2-skeleton. If the tautological
cocycle were a coboundary, then the class of τ would be a multiple of 2 − g. -/
theorem fails_of_boundary (U : UniversalCover X) (hX : X.DimLE 3) {cube : Chain (Disc 3) 3} (hcube : IsFundamental cube)
    {τ : Lift U.proj 3} {c : Chain U 2} (hc : boundary c = 0) {g : U.deck} (hg : g ≠ 1)
    (h : boundary (Chain.map τ.map cube) - (2 • c - Chain.map (U.deckMap g) c) ∈
      relBoundaries (U.proj ⁻¹' X.below 3) (U.proj ⁻¹' X.below 2) 2) : ¬ SatisfiesD2 X := by
  intro D2
  let T := relBoundaries univ (U.proj ⁻¹' X.below 3) 3
  have hT (g : U.deck) {z} (hz : z ∈ T) : Chain.map (U.deckMap g) z ∈ T :=
    map_mem_relBoundaries (fun _ _ => trivial) (fun e he => by rwa [mem_preimage, U.proj_deckMap]) hz
  let ρ : U.deck →* Module.End ℤ (Chain U 3 ⧸ T) :=
    { toFun g := T.mapQ T (Chain.map (U.deckMap g)) fun _ => hT g
      map_one' := LinearMap.ext (T.mkQ_surjective.forall.2 fun z => congrArg T.mkQ (Chain.map_id z))
      map_mul' g h := LinearMap.ext (T.mkQ_surjective.forall.2 fun z =>
        congrArg T.mkQ (Chain.map_map (U.deckMap g) (U.deckMap h) z).symm) }
  let _ : DistribMulAction U.deck (Chain U 3 ⧸ T) := .compHom _ ρ
  have low {z} (hz : z ∈ chainsIn (U.proj ⁻¹' X.below 3) 3) : T.mkQ z = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (chainsIn_le_relBoundaries hz)
  obtain ⟨ψ, hψ, e⟩ := (U.h3Vanishes_iff _).1 (D2.cohomology U (Chain U 3 ⧸ T)) T.mkQ (fun _ _ => rfl)
    fun z => (Submodule.Quotient.mk_eq_zero _).2 (boundary_mem_relBoundaries (by simp))
  have balls := (X.attachment 3).preimage U.isCoveringMap
  rw [hX.below_eq_univ, preimage_univ] at balls
  obtain ⟨y, hy, rest⟩ := mem_relBoundaries.1 h
  obtain ⟨y', hy', rest⟩ := mem_relBoundaries.1 <| skeleton U.isCoveringMap (n := 1) (k := 2) (by decide)
    (mem_relCycles_succ.2 ⟨rest, by simp [boundary_map, hc]⟩)
  rw [chainsIn_empty, Submodule.mem_bot, sub_sub, sub_sub, sub_eq_zero] at rest
  obtain ⟨w, hw⟩ := T.mkQ_surjective (ψ c)
  have multiple : Chain.map τ.map cube - (2 • w - Chain.map (U.deckMap g) w) ∈ T := by
    refine (Submodule.Quotient.eq _).1 (show T.mkQ _ = T.mkQ _ from ?_)
    rw [e, rest, map_add, map_add, ← e, ← e, low hy, low (chainsIn_mono (preimage_mono (X.attachment 2).subset) hy'),
      map_sub, map_sub, map_nsmul, map_nsmul, hψ, ← hw, add_zero, add_zero]
    rfl
  have inverse (x) : U.deckMap g (U.deckMap g⁻¹ x) = x := g.1.apply_symm_apply x
  -- The chain w is a relative cycle,
  have hwc : w ∈ relCycles univ (U.proj ⁻¹' X.below 3) 3 := by
    obtain ⟨v, -, hv⟩ := mem_relBoundaries.1 multiple
    have hτ := (mem_relCycles_succ.1 (balls.cellChain_mem hcube (single τ 1))).2
    have key : 2 • boundary w - Chain.map (U.deckMap g) (boundary w) ∈ chainsIn (U.proj ⁻¹' X.below 3) 2 :=
      mem_of_rearrange (sub_mem hτ (boundary_mem_chainsIn hv)) (by simp [boundary_map])
    refine mem_relCycles_succ.2 ⟨by simp, mem_spanned.2 fun σ hσ => not_not.1 fun out => hσ ?_⟩
    refine eq_zero (P := fun σ => ¬ ∀ x, σ x ∈ U.proj ⁻¹' X.below 3) (f := (U.deckMap g⁻¹).comp)
      (fun σ h h' => h fun x => by simpa [U.proj_deckMap] using h' x) (fun σ out => ?_) σ out
    have := not_not.1 (mt (mem_spanned.1 key σ) out)
    rw [Finsupp.sub_apply, Finsupp.smul_apply, sub_eq_zero] at this
    have back : σ = (U.deckMap g).comp ((U.deckMap g⁻¹).comp σ) := ContinuousMap.ext fun x => (inverse _).symm
    refine Eq.trans (by simp) (this.trans ?_)
    conv_lhs => rw [back]
    exact mapDomain_at (fun _ _ h => ContinuousMap.ext fun x => g.1.injective (DFunLike.congr_fun h x)) _ _
  -- and so it is a combination m of lifts of the 3-cell.
  obtain ⟨m, hm⟩ := balls.exists_cellChain hcube hwc
  let shift (g : U.deck) (l : Lift U.proj 3) : Lift U.proj 3 :=
    ⟨l.cell, (U.deckMap g).comp l.map, .trans (ContinuousMap.ext fun _ => U.proj_deckMap g _) l.proj⟩
  have moved (m : Lift U.proj 3 →₀ ℤ) : Chain.map (U.deckMap g) (cellChain LiftedCell.map cube m) =
      cellChain LiftedCell.map cube (mapDomain (shift g) m) := by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' h h' => simp only [mapDomain_add, map_add, h, h']
    | single l k => simp [Chain.map_map, shift]
  have zero := balls.eq_zero_of_cellChain hcube (m := single τ 1 - (2 • m - mapDomain (shift g) m)) <|
    mem_of_rearrange (add_mem multiple (sub_mem (Submodule.smul_mem _ 2 hm) (hT g hm)))
      (by simp only [map_sub, map_nsmul, moved, cellChain_single, one_smul, smul_sub, two_smul, map_add]; abel)
  have value (l) : single τ 1 l = 2 * m l - m (shift g⁻¹ l) := by
    have := DFunLike.congr_fun (sub_eq_zero.1 zero) l
    rw [Finsupp.sub_apply, Finsupp.smul_apply] at this
    have back : l = shift g (shift g⁻¹ l) := LiftedCell.ext rfl (ContinuousMap.ext fun x => (inverse _).symm)
    refine this.trans (congrArg₂ _ (by simp) ?_)
    conv_lhs => rw [back]
    exact mapDomain_at (fun _ _ h => LiftedCell.ext (congrArg (·.cell) h)
      (ContinuousMap.ext fun x => g.1.injective (congrArg (·.map x) h))) _ _
  have := fixed (x := m) (f := shift g⁻¹) (t := τ)
    (fun l hl => by have := value l; rw [single_eq_of_ne hl] at this; omega)
    (by have := value τ; rw [single_eq_same] at this; omega)
  exact hg (inv_eq_one.1 (U.deck_free (h := 1) (congrArg (·.map 0) this)))

/-! ## Coefficients on which the group acts trivially -/

/-- To choose a chain for every simplex is to choose a linear map. -/
theorem exists_linear {X : Type} [TopologicalSpace X] {k n : ℕ} (L : Chain X k →ₗ[ℤ] Chain X n)
    (h : ∀ σ, ∃ y, boundary y = L (single σ 1)) : ∃ D : Chain X k →ₗ[ℤ] Chain X (n + 1), ∀ z, boundary (D z) = L z := by
  choose y hy using h
  exact ⟨linearCombination ℤ y, fun z => apply_eq_of_single (boundary ∘ₗ linearCombination ℤ y) L z (by simpa using hy)⟩

/-- If the homology is that of a circle and the action is trivial, then H³ is zero. -/
theorem h3Vanishes_of_trivial {X : CWSpace} [PathConnectedSpace X] (h : HasHomologyOfCircle X) (U : UniversalCover X)
    (M : Type) [AddCommGroup M] [DistribMulAction U.deck M] (trivial : ∀ (g : U.deck) (m : M), g • m = m) :
    U.H3Vanishes M := by
  refine (U.h3Vanishes_iff M).2 fun φ hφ cocycle => ?_
  have bounds {n} (hn : n + 1 ≥ 2) {z : Chain X (n + 1)} (hz : boundary z = 0) : ∃ y, boundary y = z :=
    relBoundaries_univ_empty.le <|
      subsingleton_homology_iff.1 (h.2.2 _ hn) (relCycles_univ_empty.ge (show _ ∈ cycles X (n + 1) from hz))
  -- The cocycle comes from a cocycle φ' on X.
  have lifts {n} (σ : C(Δ n, X)) : ∃ σ', U.proj.comp σ' = σ :=
    have ⟨u, hu⟩ := U.isCoveringMap.surjective (σ (vertex 0))
    (U.isCoveringMap.exists_lift σ _ u hu).imp fun _ h => h.1
  choose lift hlift using lifts (n := 3)
  let φ' : Chain X 3 →ₗ[ℤ] M := linearCombination ℤ fun σ => φ (single (lift σ) 1)
  have down (z) : φ z = φ' (Chain.map U.proj z) := apply_eq_of_single φ (φ' ∘ₗ Chain.map U.proj) z fun σ => by
    obtain ⟨g, hg⟩ := U.deck_transitive (DFunLike.congr_fun (hlift (U.proj.comp σ)) (vertex 0))
    have : (U.deckMap g).comp σ = lift (U.proj.comp σ) := U.isCoveringMap.lift_unique
      (ContinuousMap.ext fun x => (U.proj_deckMap g _).trans (DFunLike.congr_fun (hlift (U.proj.comp σ)) x).symm) _ hg
    rw [LinearMap.comp_apply, Chain.map_single, linearCombination_single, one_smul, ← this, ← Chain.map_single, hφ, trivial]
  have cocycle' (y) : φ' (boundary y) = 0 := apply_eq_of_single (φ' ∘ₗ boundary) 0 y fun σ => by
    obtain ⟨σ, rfl⟩ := lifts σ
    rw [← Chain.map_single, LinearMap.comp_apply, boundary_map, ← down, cocycle, LinearMap.zero_apply]
  -- Fill every boundary, degree by degree.
  obtain ⟨q, onto, ker⟩ := exists_homologyClass X 1
  obtain ⟨e⟩ := h.2.1
  obtain ⟨c, hc⟩ := onto (e.symm 1)
  obtain ⟨D₀, h₀⟩ := exists_linear (X := X) (k := 0)
    (.id - augmentation.smulRight (single (.const _ (Classical.arbitrary X)) 1)) fun σ =>
      ⟨single (PathConnectedSpace.somePath (Classical.arbitrary X) (σ (vertex 0))).toEdge 1, by
        rw [Path.toEdge, boundary_edge, eq_const_of_degree_zero σ]; simp⟩
  let close : Chain X 1 →ₗ[ℤ] cycles X 1 := (LinearMap.id - D₀ ∘ₗ boundary).codRestrict _ fun z =>
    show boundary _ = 0 by simp [h₀]
  let wind : Chain X 1 →ₗ[ℤ] ℤ := (e.toAddMonoidHom.comp q).toIntLinearMap ∘ₗ close
  obtain ⟨D₁, h₁⟩ := exists_linear (.id - D₀ ∘ₗ boundary - wind.smulRight c.1) fun σ =>
    (ker (close (single σ 1) - wind (single σ 1) • c)).1 (e.injective (by simp [wind, hc]))
  have fills (y) : boundary (D₁ (boundary y)) = boundary y := by
    have : q (close (boundary y)) = 0 := (ker _).2 ⟨y, show _ = boundary y - D₀ (boundary (boundary y)) by simp⟩
    simp [h₁, wind, this]
  obtain ⟨D₂, h₂⟩ := exists_linear (.id - D₁ ∘ₗ boundary) fun σ => bounds le_rfl (by simp [fills])
  refine ⟨φ' ∘ₗ D₂ ∘ₗ Chain.map U.proj, fun g z => ?_, fun z => ?_⟩
  · have : U.proj.comp (U.deckMap g) = U.proj := ContinuousMap.ext g.2
    simp [Chain.map_map, this, trivial]
  · obtain ⟨y, hy⟩ := bounds (n := 2) (by decide) (z := Chain.map U.proj z - D₂ (boundary (Chain.map U.proj z)))
      (by simp [h₂])
    have := cocycle' y
    rw [hy, map_sub, sub_eq_zero] at this
    simp [down, this, boundary_map]

/-! ## The complex -/

open Disc

/-- The complex X = (S¹ ∨ S²) ∪ e³. The 2-cell occurs on the boundary of the 3-cell twice at π and once, backward, at π',
and the way from π to π' runs once round the circle. -/
structure Model where
  X : CWSpace
  isFinite : X.IsFinite
  dimLE : X.DimLE 3
  [oneVertex : Unique (X.Cell 0)]
  spells : X.Spells fun _ : Unit => (1 : FreeGroup Unit)
  ball : Unit ≃ X.Cell 3
  base : X
  base_mem : base ∈ X.below 2
  rim : ∀ x ∈ sphere 2, X.map (spells.twoCell ()) x = base
  (π π' : C(Disc 2, Disc 3))
  patch : (X.map (ball ())).comp π = X.map (spells.twoCell ())
  patch' : (X.map (ball ())).comp π' = X.map (spells.twoCell ())
  cube : Chain (Disc 3) 3
  fundamental : IsFundamental cube
  cover {E : Type} [TopologicalSpace E] {p : C(E, X)} (hp : IsCoveringMap p) {τ : C(Disc 3, E)}
    (hτ : p.comp τ = X.map (ball ())) :
    boundary (Chain.map τ cube) - (2 • Chain.map (τ.comp π) square - Chain.map (τ.comp π') square) ∈
      relBoundaries (p ⁻¹' X.below 3) (p ⁻¹' X.below 2) 2 ∧
    ∃ (x : Disc 2) (η : Path (τ (π x)) (τ (π' x))), p.comp η.toEdge = along (X.map (spells.oneCell ()))

attribute [instance] Model.oneVertex

theorem nonempty_model : Nonempty Model := by
  -- The circle W with its loop ε, the wedge K with its sphere D, and the complex A.
  obtain ⟨O, finite, dim, ⟨_⟩⟩ := exists_point
  have o : O := O.map (default : O.Cell 0) 0
  obtain ⟨W⟩ := nonempty_adjunction finite dim o (fun _ : Unit => .const _ o) fun _ _ _ => rfl
  have low (w : W.X) : w ∈ W.X.below 2 := W.dimLE.below_eq_univ ▸ mem_univ w
  let w := W.incl o
  let ε : Path w w := .ofEdge (along (W.X.map (W.new ()))) ((edge_vertex_zero _ _ _).trans (W.map_box _ _ left_mem_box))
    ((edge_vertex_one _ _ _).trans (lid_eq_right 0 ▸ W.map_lid () 0))
  obtain ⟨K⟩ := nonempty_adjunction W.isFinite W.dimLE w (fun _ : Unit => .const _ w) fun _ _ _ => rfl
  have rim (x) (hx : x ∈ sphere 2) : K.X.map (K.new ()) x = K.incl w := by
    obtain hx | ⟨x, rfl⟩ := sphere_succ ▸ hx
    exacts [K.map_box _ x hx, K.map_lid _ x]
  let D : Derivation K.incl (.refl w) (.refl w) :=
    { toContinuousMap := (K.X.map (K.new ())).comp ofSquare
      map_zero_left s := by
        obtain ⟨x, rfl⟩ := toInterval_surjective s
        simp [← toSquare_lid, K.map_lid]
      map_one_left _ := K.map_box _ _ (by simp [ofSquare_mem_box])
      prop' := by rintro t _ (rfl | rfl) <;> exact K.map_box _ _ (by simp [ofSquare_mem_box]) }
  obtain ⟨S, κ, κ', hκ, hκ', hS⟩ := exists_sphere (L := K.X.below 2) (fun x => K.incl_mem 2 x (low x)) ε D
  obtain ⟨A⟩ := nonempty_adjunction K.isFinite K.dimLE (K.incl w) (fun _ : Unit => S.square.comp toSquare) fun _ x hx => by
    obtain hx | ⟨x, rfl⟩ := sphere_succ ▸ hx
    · rw [← ofSquare_toSquare x] at hx
      rw [ContinuousMap.comp_apply]
      generalize toSquare x = q at hx
      obtain ⟨t, s⟩ := q
      obtain rfl | rfl | rfl := ofSquare_mem_box.1 hx <;> simp
    · simp [toSquare_lid]
  have disc : A.X.map (A.old 2 le_rfl (K.new ())) = A.incl.comp (K.X.map (K.new ())) := A.map_old _ _ _
  have base : A.incl (K.incl w) ∈ A.X.below 2 := A.incl_mem 2 _ (K.incl_mem 2 _ (low w))
  replace rim (x) (hx : x ∈ sphere 2) := (DFunLike.congr_fun disc x).trans (congrArg A.incl (rim x hx))
  let patch (κ : C(I × I, I × I)) := lid.comp ((ofSquare.comp κ).comp toSquare)
  have hpatch {κ} (h : S.square.comp κ = D.square) :
      (A.X.map (A.new ())).comp (patch κ) = A.X.map (A.old 2 le_rfl (K.new ())) := by
    ext x
    rw [disc]
    refine (A.map_lid _ _).trans (congrArg A.incl ?_)
    simpa using (DFunLike.congr_fun h (toSquare x)).trans (congrArg (K.X.map _) (ofSquare_toSquare x))
  obtain ⟨cube, hcube, hlid⟩ := square_isFundamental.exists_succ
  refine ⟨{
    X := A.X, isFinite := A.isFinite, dimLE := A.dimLE, ball := A.new, base_mem := base, rim := rim
    spells := ⟨(W.new.trans (K.old 1)).trans (A.old 1), K.new.trans (A.old 2), fun {Γ _ c} hc _ => ?_⟩
    patch := hpatch hκ, patch' := hpatch hκ', fundamental := hcube, cover := fun {E _ p} hp τ hτ => ?_, .. }⟩
  · have (i : Fin 4) : c (side (A.X.map (A.old 2 le_rfl (K.new ()))) i) = 1 :=
      (congrArg c (ContinuousMap.ext fun x => rim _ (side_mem_sphere i x))).trans (hc.const base)
    simp [around, this]
  -- The box of the 3-cell goes to the vertex, and its lid is a lift H of the sphere to the part of the cover over K.
  replace hτ (x) : p (τ x) = A.X.map (A.new ()) x := DFunLike.congr_fun hτ x
  have box := map_mem_chainsIn (f := τ) (A' := p ⁻¹' A.X.below 2)
    (fun x hx => by rwa [mem_preimage, hτ, A.map_box _ x hx]) hlid
  obtain ⟨E', _, p', f, hp', comm, hf⟩ := hp.exists_pullback A.incl
  have hpf (e) : p (f e) = A.incl (p' e) := DFunLike.congr_fun comm e
  obtain ⟨e, he, hfe⟩ := hf (S.square (0, 0)) (τ (lid (ofSquare (0, 0)))) (by simp [hτ, A.map_lid])
  obtain ⟨H, hH, rfl⟩ := hp'.exists_lift S.square (0, 0) e he
  have hlift : f.comp H = τ.comp (lid.comp ofSquare) :=
    hp.lift_unique (by ext x; simp [hpf, hτ, A.map_lid, ← p'.comp_apply H, hH]) (0, 0) hfe
  have piece (κ : C(I × I, I × I)) : f.comp ((H.comp κ).comp toSquare) = τ.comp (patch κ) := by
    rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, hlift]; rfl
  have whole : f.comp (H.comp toSquare) = τ.comp lid := by rw [← ContinuousMap.comp_assoc, hlift]; ext; simp
  have ends (κ : C(I × I, I × I)) : τ (patch κ (ofSquare (1, 1))) = f (H (κ (1, 1))) := by
    simpa using (DFunLike.congr_fun (piece κ) (ofSquare (1, 1))).symm
  obtain ⟨tallies, η, hη⟩ := hS hp' H hH
  refine ⟨?_, _, (η.map f.continuous).cast (ends κ) (ends κ'), ?_⟩
  · simp only [tally, ← map_nsmul, ← map_sub, ← map_toSquare, Chain.map_map] at tallies
    have lid := map_mem_relBoundaries (f := f) (B' := p ⁻¹' A.X.below 3) (A' := p ⁻¹' A.X.below 2)
      (fun e _ => by rw [mem_preimage, hpf]; exact A.incl_mem _ _ (K.dimLE.below_eq_univ ▸ mem_univ _))
      (fun e he => by rw [mem_preimage, hpf]; exact A.incl_mem _ _ he) ((Submodule.Quotient.eq _).1 tallies)
    refine mem_of_rearrange (add_mem (chainsIn_le_relBoundaries box) lid) ?_
    simp only [map_sub, map_nsmul, boundary_map, Chain.map_map, piece, whole]
    abel
  · refine .trans ?_ (congrArg along ((A.map_old 1 _ _).trans (congrArg _ (K.map_old 1 _ _)))).symm
    exact ContinuousMap.ext fun x => ((hpf _).trans (congrArg A.incl (hη _))).trans
      (congrArg (fun σ : C(Δ 1, W.X) => A.incl (K.incl (σ x))) (show ε.toEdge = _ from Path.toEdge_ofEdge _ _ _))

namespace Model

variable (M : Model) {E : Type} [TopologicalSpace E] {p : C(E, M.X)}

/-- The presented group is free on one letter. -/
def free : PresentedGroup (range fun _ : Unit => (1 : FreeGroup Unit)) ≃* FreeGroup Unit :=
  (QuotientGroup.quotientMulEquivOfEq <| eq_bot_iff.2 <|
    Subgroup.normalClosure_le_normal (by rintro _ ⟨_, rfl⟩; exact one_mem _)).trans QuotientGroup.quotientBot

theorem group : HasFundamentalGroup M.X (Multiplicative ℤ) :=
  have ⟨h, x, ⟨e⟩⟩ := M.spells.hasFundamentalGroup M.dimLE
  ⟨h, x, ⟨(e.trans free).trans FreeGroup.mulEquivIntOfUnique⟩⟩

theorem proj (τ : Lift p 3) : p.comp τ.map = M.X.map (M.ball ()) :=
  τ.proj.trans (congrArg _ (M.ball.apply_symm_apply τ.cell).symm)

/-- Each place where the 2-cell occurs matches the lifts of the 3-cell with those of the 2-cell. -/
def lift {π} (h : (M.X.map (M.ball ())).comp π = M.X.map (M.spells.twoCell ())) (τ : Lift p 3) : Lift p 2 :=
  ⟨M.spells.twoCell (), τ.map.comp π, by rw [← p.comp_assoc, M.proj, h]⟩

theorem bijective (hp : IsCoveringMap p) {π} (h : (M.X.map (M.ball ())).comp π = M.X.map (M.spells.twoCell ())) :
    (M.lift (p := p) h).Bijective := by
  refine ⟨fun τ τ' e => LiftedCell.ext (M.ball.symm.injective rfl)
    (hp.lift_unique ((M.proj τ).trans (M.proj τ').symm) _ (congrArg (·.map 0) e)), fun ⟨c, σ, hσ⟩ => ?_⟩
  obtain ⟨⟨⟩, rfl⟩ := M.spells.twoCell.surjective c
  obtain ⟨τ, hτ, h₀⟩ := hp.exists_lift (M.X.map (M.ball ())) (π 0) (σ 0) (DFunLike.congr_fun (hσ.trans h.symm) 0)
  exact ⟨⟨_, τ, hτ⟩, LiftedCell.ext rfl (hp.lift_unique ((M.lift h ⟨_, τ, hτ⟩).proj.trans hσ.symm) 0 h₀)⟩

theorem homology_cover (hp : IsCoveringMap p) : ∀ i > 2, Subsingleton (Homology E i) :=
  Bounds.homology (a := M.lift M.patch) (b := M.lift M.patch') (fun τ => (M.cover hp (M.proj τ)).1) hp M.dimLE
    M.fundamental (M.bijective hp _).1 (M.bijective hp _)

/-- In X itself the 3-cell cancels the 2-cell. -/
theorem hasHomologyOfCircle : HasHomologyOfCircle M.X := by
  refine ⟨M.group.homology_zero, M.group.homology_one.map (·.trans Abelianization.equivOfComm.symm.toAdditiveLeft),
    fun n hn => ?_⟩
  obtain rfl | hn := hn.eq_or_lt
  · have := homologyVanishes_of_cancel M.spells.attachment_two ((M.X.attachment 3).reindex M.ball) M.fundamental (fun _ =>
      mem_of_rearrange (M.cover isCoveringMap_id rfl).1 (by rw [M.patch, M.patch', two_smul, add_sub_cancel_right])) 2
    rw [M.dimLE.below_eq_univ] at this
    exact subsingleton_homology_iff.2 (this.trans (skeleton isCoveringMap_id (n := 1) (by decide)) (empty_subset _)
      (subset_univ _))
  · exact M.homology_cover isCoveringMap_id n hn

/-- In the universal cover the two places differ by a deck transformation g, which is not trivial. -/
theorem not_satisfiesD2 : ¬ SatisfiesD2 M.X := fun D2 => by
  obtain ⟨U⟩ := D2.cover
  have hp := U.isCoveringMap
  have := M.group.1
  obtain ⟨u, hu⟩ := hp.surjective (M.X.map (M.ball ()) 0)
  obtain ⟨τ, hτ, -⟩ := hp.exists_lift (M.X.map (M.ball ())) 0 u hu
  obtain ⟨bounds, x, η, hη⟩ := M.cover hp hτ
  have ha : U.proj.comp (τ.comp M.π) = _ := (M.lift M.patch ⟨_, τ, hτ⟩).proj
  have hb : U.proj.comp (τ.comp M.π') = _ := (M.lift M.patch' ⟨_, τ, hτ⟩).proj.trans ha.symm
  obtain ⟨g, hg⟩ := U.deck_transitive (DFunLike.congr_fun hb 0)
  replace hg : (U.deckMap g).comp (τ.comp M.π) = τ.comp M.π' :=
    hp.lift_unique (ContinuousMap.ext fun x => (U.proj_deckMap g _).trans (DFunLike.congr_fun hb x).symm) 0 hg
  have nontrivial : g ≠ 1 := by
    rintro rfl
    obtain ⟨θ, hθ, loop⟩ := M.spells.exists_connection M.dimLE
    have hc := hθ.isCocycle.comp U.proj (B := univ) fun _ _ => trivial
    have null := hc.homotopic <|
      SimplyConnectedSpace.paths_homotopic η ((Path.refl _).cast rfl (DFunLike.congr_fun hg x).symm)
    rw [hη, loop] at null
    exact FreeGroup.of_ne_one () ((congrArg free (null.trans (hc.const trivial))).trans (map_one free))
  -- The lifted 2-cell a takes its boundary to a point, so it closes up to a cycle.
  generalize τ.comp M.π = a at ha hg bounds
  replace ha (x) (hx : x ∈ sphere 2) : U.proj (a x) = M.base := (DFunLike.congr_fun ha x).trans (M.rim x hx)
  have start : corner 0 ∈ sphere 2 := by simpa [side] using side_mem_sphere 0 (vertex 0)
  have sides (i) : a.comp (side (.id _) i) = .const _ (a (corner 0)) := ContinuousMap.ext fun x =>
    hp.constOn_of_comp (Disc.isPathConnected_sphere 0).isConnected.isPreconnected a.continuous.continuousOn
      (fun x hx y hy => (ha x hx).trans (ha y hy).symm) (side_mem_sphere i x) start
  let y : Chain U 2 := 4 • single (.const _ (a (corner 0))) 1
  have hy : y ∈ chainsIn (U.proj ⁻¹' M.X.below 2) 2 :=
    nsmul_mem (single_mem_chainsIn fun _ => mem_preimage.2 (mem_of_eq_of_mem (ha _ start) M.base_mem)) 4
  refine fails_of_boundary U M.dimLE M.fundamental (τ := ⟨_, τ, hτ⟩) (c := Chain.map a square - y) ?_ nontrivial ?_ D2
  · simp only [y, map_sub, map_nsmul, boundary_map, boundary_square, map_sum, Chain.map_single, sides, boundary_single_two]
    simp
  · exact mem_of_rearrange
      (add_mem bounds (chainsIn_le_relBoundaries (sub_mem (nsmul_mem hy 2) (U.deck_mem_chainsIn g hy))))
      (by simp only [map_sub, Chain.map_map, smul_sub, hg]; abel)

end Model

end Twisted

/-- The complex has the homology of a circle. Its universal cover has no homology above degree two, and H³ is zero for all
coefficients with the trivial action. But it fails D(2). -/
theorem twisted_coefficients_matter : ∃ X : CWSpace, X.IsFinite ∧ X.DimLE 3 ∧ HasFundamentalGroup X (Multiplicative ℤ) ∧
    HasHomologyOfCircle X ∧ Nonempty (UniversalCover X) ∧ (∀ U : UniversalCover X, ∀ i > 2, Subsingleton (Homology U i)) ∧
    (∀ (U : UniversalCover X) (M : Type) [AddCommGroup M] [DistribMulAction U.deck M],
      (∀ (g : U.deck) (m : M), g • m = m) → U.H3Vanishes M) ∧ ¬ SatisfiesD2 X :=
  have ⟨M⟩ := Twisted.nonempty_model
  have := M.group.1
  ⟨M.X, M.isFinite, M.dimLE, M.group, M.hasHomologyOfCircle, M.dimLE.nonempty_universalCover,
    fun U => M.homology_cover U.isCoveringMap, Twisted.h3Vanishes_of_trivial M.hasHomologyOfCircle, M.not_satisfiesD2⟩

end RelationGap
