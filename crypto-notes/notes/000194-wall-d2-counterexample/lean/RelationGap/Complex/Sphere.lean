import RelationGap.Complex.Derivations
import RelationGap.Background.Cells.PresentationComplex
import RelationGap.Background.CellularChains
import RelationGap.RelationModule

/-!
# The sphere σ

The circular proof of a² = 1 is a hidden derivation. Together with the fifth 2-cell it closes up into a sphere σ in K, and
in every cover of K the tally of σ, relative to L, is one lift of the fifth 2-cell. This is equation (4.1). The paper gets
the sphere from the cycle by the Hurewicz theorem. Here it is put together by hand, as in Section 2.1.
-/

noncomputable section

open Set Finsupp

namespace RelationGap

/-- The subcomplex L, which consists of the 1-skeleton and the 2-cells of the first four relators. -/
def CWSpace.Spells.L {Y : CWSpace} (P : Y.Spells relator) : Set Y :=
  Y.below 2 ∪ ⋃ j : Fin 4, range (Y.map (P.twoCell j.castSucc))

/-! ## The 2-disc and the unit square -/

namespace Disc

/-- The affine map from the 2-disc onto the unit square that takes the lid to the bottom side. -/
def toSquare : C(Disc 2, I × I) where
  toFun x := (⟨(1 - x.1 0) / 2, by constructor <;> linarith [mem_iff_coord.1 x.2 0]⟩,
    ⟨(x.1 1 + 1) / 2, by constructor <;> linarith [mem_iff_coord.1 x.2 1]⟩)

/-- Its inverse. -/
def ofSquare : C(I × I, Disc 2) where
  toFun q := ⟨![1 - 2 * q.1, 2 * q.2 - 1], mem_iff_coord.2 <| Fin.forall_fin_two.2 <| by
    obtain ⟨⟨t, _, _⟩, s, _, _⟩ := q
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith⟩

theorem coe_toSquare (x : Disc 2) : (toSquare x).1.1 = (1 - x.1 0) / 2 ∧ (toSquare x).2.1 = (x.1 1 + 1) / 2 := ⟨rfl, rfl⟩

@[simp] theorem toSquare_ofSquare (q : I × I) : toSquare (ofSquare q) = q := by
  ext <;> simp [coe_toSquare, ofSquare]

@[simp] theorem ofSquare_toSquare (x : Disc 2) : ofSquare (toSquare x) = x := by
  ext i; fin_cases i <;> simp [coe_toSquare, ofSquare] <;> ring

theorem toSquare_lid (x : Disc 1) : toSquare (lid x) = (0, toInterval x) := by
  ext <;> simp [coe_toSquare, lid, coe_toInterval]

theorem toInterval_surjective : Function.Surjective toInterval := fun ⟨s, _, _⟩ =>
  ⟨⟨fun _ => 2 * s - 1, mem_iff_coord.2 fun _ => ⟨by linarith, by linarith⟩⟩, by ext; simp [coe_toInterval]⟩

theorem ofSquare_mem_box {t s : I} : ofSquare (t, s) ∈ box 1 ↔ t = 1 ∨ s = 1 ∨ s = 0 := by
  have : Fin.tail (ofSquare (t, s)).1 = fun _ => 2 * s.1 - 1 := funext fun i => by fin_cases i; rfl
  show 1 - 2 * t.1 = -1 ∨ ‖Fin.tail (ofSquare (t, s)).1‖ = 1 ↔ _
  rw [this, pi_norm_const, Real.norm_eq_abs, abs_eq zero_le_one]
  simp only [Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]
  refine or_congr ?_ (or_congr ?_ ?_) <;> constructor <;> intro <;> linarith

theorem map_toSquare : Chain.map toSquare square = squareFrom (0, 0) := by
  have affine (p q r) : toSquare.comp (triangle (.id _) p q r) =
      triangle (.id _) (toSquare p) (toSquare q) (toSquare r) := by
    ext1 x
    have hx : x 0 = 1 - x 1 - x 2 := by linarith [Fin.sum_univ_three x, stdSimplex.sum_eq_one x]
    ext <;> simp [triangle, affine_prod, coe_toSquare, coe_affine, I.coe_affine, Fin.sum_univ_three, hx] <;> ring
  have corners (i) : toSquare (corner i) = ![(0, 0), (0, 1), (1, 1), (1, 0)] i := by
    fin_cases i <;> ext <;> norm_num [coe_toSquare, corner]
  simp only [square, Fin.sum_univ_four, map_add, Chain.map_single, affine, corners]
  rfl

end Disc

/-! ## The circular proof as a disc -/

namespace PresentationComplex

open Disc Derivation

section

variable {S J : Type} {r : J → FreeGroup S} (P : PresentationComplex r)

/-- A 2-cell is a derivation of its own relator. -/
def cell (j : J) : Derivation P.incl (P.attaching j) (.refl P.base) where
  toContinuousMap := (P.K.map (P.spells.twoCell j)).comp ofSquare
  map_zero_left s := by
    obtain ⟨x, rfl⟩ := toInterval_surjective s
    simp [← toSquare_lid, P.map_lid]
  map_one_left _ := P.map_box j _ (by simp [ofSquare_mem_box])
  prop' := by rintro t _ (rfl | rfl) <;> exact (P.map_box j _ (by simp [ofSquare_mem_box])).trans (by simp)

theorem map_loop_eq_one {x : FreeGroup S} (hx : x ∈ Subgroup.normalClosure (range r)) :
    FundamentalGroup.map P.incl P.base (P.loop x) = 1 := by
  refine Subgroup.normalClosure_le_normal (N := ((FundamentalGroup.map P.incl P.base).comp P.loop).ker) ?_ hx
  rintro _ ⟨j, rfl⟩
  show FundamentalGroup.map P.incl P.base (P.loop (r j)) = 1
  rw [← P.loopClass_attaching]
  exact map_loopClass_eq_one.2 ⟨P.cell j⟩

end

variable (P : PresentationComplex relator)

theorem incl_mem_L (x : P.rose) : P.incl x ∈ P.spells.L := .inl (P.incl_mem x)

/-- The fifth relator has a derivation whose tally shows only the other four. -/
theorem fifth_relator_hidden : P.loop (relator 4) ∈ hiddenLoops P.base P.incl_mem_L :=
  fifth_relator_mem ((hiddenLoops P.base P.incl_mem_L).comap P.loop)
    (fun i => ⟨_, _, P.cell i.castSucc, hidden_of_mem fun _ => .inr (mem_iUnion.2 ⟨i, _, rfl⟩),
      P.loopClass_attaching _, loopClass_refl⟩)
    fun x hx y hy => by
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact commutator_mem_hiddenLoops _ (P.map_loop_eq_one hx) (P.map_loop_eq_one hy)

/-- A sphere in K that cancels the fifth 2-cell. It is given as a disc whose boundary goes to the vertex. -/
structure CancellingSphere where
  σ : C(Disc 2, P.K)
  closed : ∀ x ∈ sphere 2, σ x = P.incl P.base
  /-- The patch of the sphere that is occupied by the fifth 2-cell. -/
  patch : C(Disc 2, Disc 2)
  comp_patch : σ.comp patch = P.K.map (P.spells.twoCell 4)
  /-- In every cover, the sphere is homologous to that patch, relative to L. -/
  homologous {E : Type} [TopologicalSpace E] {p : C(E, P.K)} (hp : IsCoveringMap p) (σ' : C(Disc 2, E))
    (h : p.comp σ' = σ) :
    Chain.map σ' Disc.square - Chain.map (σ'.comp patch) Disc.square ∈ relBoundaries univ (p ⁻¹' P.spells.L) 2

theorem nonempty_cancellingSphere : Nonempty P.CancellingSphere := by
  have hL := P.incl_mem_L
  -- Put the fifth 2-cell beside a hidden derivation of the inverse of its relator, and close up in the 1-skeleton.
  obtain ⟨γ, δ, D, hD, hγ, hδ⟩ := inv_mem P.fifth_relator_hidden
  obtain ⟨below, hbelow⟩ := exists_hidden_of_eq (γ := .refl _) (δ := (P.attaching 4).trans γ) hL <| by
    rw [loopClass_trans, loopClass_refl, hγ, P.loopClass_attaching, mul_inv_cancel]
  obtain ⟨above, habove⟩ := exists_hidden_of_eq (γ := (Path.refl _).trans δ) (δ := .refl _) hL <| by
    rw [loopClass_trans, hδ, mul_one]
  let S := below.stack (((P.cell 4).beside D).stack above)
  let place := ((rectangle I.half 1 0 1).comp (rectangle 0 I.half 0 1)).comp (rectangle 0 1 0 I.half)
  have hplace : S.square.comp place = (P.cell 4).square :=
    lift_piece (lift_piece (stack_upper _ _) (stack_lower _ _)) (beside_left _ _)
  refine ⟨S.square.comp toSquare, fun x hx => ?_, (ofSquare.comp place).comp toSquare, ?_, fun {E} _ p hp σ' h => ?_⟩
  · rw [sphere_succ] at hx
    obtain hx | ⟨x, rfl⟩ := hx
    · rw [← ofSquare_toSquare x] at hx
      rw [ContinuousMap.comp_apply]
      generalize toSquare x = q at hx
      obtain ⟨t, s⟩ := q
      obtain rfl | rfl | rfl := ofSquare_mem_box.1 hx <;> simp
    · simp [toSquare_lid]
  · ext x
    simpa using (DFunLike.congr_fun hplace (toSquare x)).trans (congrArg (P.K.map _) (ofSquare_toSquare x))
  · have whole : p.comp (σ'.comp ofSquare) = S.square := by rw [← p.comp_assoc, h]; ext; simp
    have upper := lift_piece whole (stack_upper _ _)
    have middle := lift_piece upper (stack_lower _ _)
    have : tally (p ⁻¹' P.spells.L) (σ'.comp ofSquare) = tally (p ⁻¹' P.spells.L) ((σ'.comp ofSquare).comp place) := by
      rw [tally_stack hL whole, tally_stack hL upper, tally_beside hL middle,
        hbelow hp _ (lift_piece whole (stack_lower _ _)), habove hp _ (lift_piece upper (stack_upper _ _)),
        hD hp _ (lift_piece middle (beside_right _ _)), zero_add, add_zero, add_zero]
      rfl
    have e : (σ'.comp ofSquare).comp toSquare = σ' := by ext; simp
    have := (Submodule.Quotient.eq _).1 this
    rwa [← map_toSquare, Chain.map_map, Chain.map_map, e] at this

end PresentationComplex

end RelationGap
