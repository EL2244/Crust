import RelationGap.Background.Cells.Adjunction
import RelationGap.Background.FundamentalGroup.Basic
import RelationGap.Background.FundamentalGroup.Spelling

/-!
# The complex of a finite presentation

Start from a point, attach a circle for each generator, and attach a disc along a loop for each relator.
-/

noncomputable section

namespace RelationGap

variable {S J : Type}

/-- The 1-disc [−1, 1], rescaled to [0, 1]. -/
def Disc.toInterval : C(Disc 1, I) where
  toFun x := ⟨(x.1 0 + 1) / 2, by have := Disc.mem_iff_coord.1 x.2 0; constructor <;> linarith⟩

theorem Disc.coe_toInterval (x : Disc 1) : (Disc.toInterval x : ℝ) = (x.1 0 + 1) / 2 := rfl

theorem Disc.along_toInterval {X : Type} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    along (γ.toContinuousMap.comp toInterval) = γ.toEdge := by
  refine ContinuousMap.ext fun s => congrArg γ.toContinuousMap (Subtype.ext ?_)
  simp [coe_toInterval, coe_affine, I.coe_affine, left, right]
  linarith [stdSimplex.add_eq_one s]

/-- The presentation complex K of ⟨S | r⟩, together with the way it was built. -/
structure PresentationComplex (r : J → FreeGroup S) where
  K : CWSpace
  isFinite : K.IsFinite
  dimLE : K.DimLE 2
  [oneVertex : Unique (K.Cell 0)]
  spells : K.Spells r
  /-- The wedge of circles to which the 2-cells are attached. -/
  rose : CWSpace
  base : rose
  incl : C(rose, K)
  incl_mem : ∀ w, incl w ∈ K.below 2
  /-- The loop in the rose that a word describes. -/
  loop : FreeGroup S →* FundamentalGroup rose base
  /-- The loop along which a 2-cell is attached. -/
  attaching : J → Path base base
  loopClass_attaching : ∀ j, loopClass (attaching j) = loop (r j)
  /-- One side of the 2-cell runs along that loop, -/
  map_lid : ∀ j x, K.map (spells.twoCell j) (Disc.lid x) = incl (attaching j (Disc.toInterval x))
  /-- and the other three stay at the vertex. -/
  map_box : ∀ j, ∀ x ∈ Disc.box 1, K.map (spells.twoCell j) x = incl base

attribute [instance] PresentationComplex.oneVertex

/-- A cocycle has the same value round a new 2-cell as on the loop along which the cell is attached. -/
theorem Adjunction.around_eq {Y : CWSpace} {y : Y} {f : J → C(Disc 1, Y)} (K : Adjunction y f) {Γ : Type} [Group Γ]
    {c : C(Δ 1, K.X) → Γ} (hc : IsCocycle (K.X.below 2) c) (hy : y ∈ Y.below 2) (j : J) :
    around c (K.X.map (K.new j)) = c (K.incl.comp (Disc.along (f j))) := by
  have lid : Disc.side (K.X.map (K.new j)) 0 = K.incl.comp (Disc.along (f j)) :=
    (Disc.side_zero _).trans (ContinuousMap.ext fun _ => K.map_lid j _)
  have box (i : Fin 4) (hi : i ≠ 0) : c (Disc.side (K.X.map (K.new j)) i) = 1 := by
    rw [← hc.const (K.incl_mem 2 y hy)]
    exact congrArg c (ContinuousMap.ext fun s => K.map_box j _ (Disc.side_mem_box hi s))
  rw [around, lid, box 1 (by decide), box 2 (by decide), box 3 (by decide), mul_one, mul_one, mul_one]

theorem nonempty_presentationComplex [Finite S] [Finite J] (r : J → FreeGroup S) : Nonempty (PresentationComplex r) := by
  -- The rose W, with a petal for each generator.
  obtain ⟨O, finite, dim, ⟨_⟩⟩ := exists_point
  have o : O := O.map (default : O.Cell 0) 0
  obtain ⟨W⟩ := nonempty_adjunction finite dim o (fun _ : S => .const _ o) fun _ _ _ => rfl
  have low (w : W.X) : w ∈ W.X.below 2 := W.dimLE.below_eq_univ ▸ Set.mem_univ w
  let petal (s : S) : Path (W.incl o) (W.incl o) := .ofEdge (Disc.along (W.X.map (W.new s)))
    ((edge_vertex_zero _ _ _).trans (W.map_box s _ Disc.left_mem_box))
    ((edge_vertex_one _ _ _).trans (Disc.lid_eq_right 0 ▸ W.map_lid s 0))
  let loop := FreeGroup.lift fun s => loopClass (petal s)
  -- The complex K, with a disc for each relator.
  choose γ hγ using fun j => loopClass_surjective (loop (r j))
  obtain ⟨K⟩ := nonempty_adjunction W.isFinite W.dimLE (W.incl o) (fun j => (γ j).toContinuousMap.comp Disc.toInterval) <| by
    have h₀ : Disc.toInterval Disc.left = 0 := Subtype.ext (by simp [Disc.coe_toInterval, Disc.left])
    have h₁ : Disc.toInterval Disc.right = 1 := Subtype.ext (by simp [Disc.coe_toInterval, Disc.right])
    simp [Disc.sphere_one, h₀, h₁]
  refine ⟨{
    K := K.X, isFinite := K.isFinite, dimLE := K.dimLE
    spells := ⟨W.new.trans (K.old 1), K.new, fun {Γ _ c} hc j => ?_⟩
    rose := W.X, base := W.incl o, incl := K.incl, incl_mem := fun w => K.incl_mem 2 w (low w)
    loop := loop, attaching := γ, loopClass_attaching := hγ, map_lid := K.map_lid, map_box := K.map_box }⟩
  -- A cocycle is a homomorphism on π₁W, so its value on the loop of a word is that word in its values on the petals.
  obtain ⟨φ, hφ⟩ := (hc.comp K.incl (B := .univ) fun w _ => K.incl_mem 2 w (low w)).exists_hom (W.incl o)
  have petals (s : S) : c (Disc.along (K.X.map (K.old 1 le_rfl (W.new s)))) = φ (loopClass (petal s)) := by
    rw [hφ, show (petal s).toEdge = _ from Path.toEdge_ofEdge _ _ _, K.map_old]; rfl
  rw [K.around_eq hc (low _), Disc.along_toInterval, ← hφ, hγ, FreeGroup.map_lift]
  simp only [Equiv.trans_apply, petals]
  exact .refl _

end RelationGap
