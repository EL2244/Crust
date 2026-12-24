import AESIndependence.Blocks.Generation
import AESIndependence.Blocks.TwoShears

/-!
# Sets of words as blocks

The state is a word at each position, by way of `e : V ≃+ (P → W)`. Any set of positions is then a block.
-/

noncomputable section
namespace AESIndependence
open Equiv

variable {V W X Y P : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y]

namespace Block

variable (e : V ≃+ (P → W)) {S T : Set P}

open Classical in
/-- The words at the positions `S`. -/
def words (S : Set P) : Block V (S → W) where
  incl := e.symm.toAddMonoidHom.comp <| .mk' (fun f p => if h : p ∈ S then f ⟨p, h⟩ else 0) fun f g =>
    funext fun p => by by_cases h : p ∈ S <;> simp [h]
  proj := .mk' (fun v p => e v p) fun u v => funext fun p => congrFun (map_add e u v) p
  proj_incl f := funext fun p => by simp

open Classical in
theorem words_incl (f : S → W) (p : P) : e ((words e S).incl f) p = if h : p ∈ S then f ⟨p, h⟩ else 0 :=
  congrFun (e.apply_symm_apply _) p

theorem words_proj (v : V) (p : S) : (words e S).proj v p = e v p := rfl

open Classical in
theorem words_part (v : V) (p : P) : e ((words e S).part v) p = if p ∈ S then e v p else 0 := words_incl e _ p

theorem words_disjoint (h : ∀ p ∈ S, p ∉ T) : (words e S).Disjoint (words e T) :=
  ⟨fun f => funext fun p => (words_incl e f p).trans (dite_eq_right (h p p.2)),
    fun f => funext fun p => (words_incl e f p).trans (dite_eq_right fun mem => h p mem p.2)⟩

/-- The block `x` is a part of the block `w`. -/
structure Within (x : Block V X) (w : Block V Y) : Prop where
  incl : ∀ a, w.part (x.incl a) = x.incl a
  proj : ∀ v, x.proj (w.part v) = x.proj v

theorem Within.congr {x : Block V X} {w : Block V Y} {w' : Block V W} (h : x.Within w) (same : w.part = w'.part) :
    x.Within w' :=
  ⟨fun a => by rw [← same, h.incl], fun v => by rw [← same, h.proj]⟩

theorem words_within (sub : S ⊆ T) : (words e S).Within (words e T) := by
  refine ⟨fun f => e.injective (funext fun p => ?_), fun v => funext fun p => ?_⟩
  · by_cases mem : p ∈ S
    · rw [words_part, ite_eq_left (sub mem)]
    · rw [words_part, words_incl, dite_eq_right mem, ite_self]
  · rw [words_proj, words_proj, words_part, ite_eq_left (sub p.2)]

/-- A transvection group inside a block consists of affine maps of that block. -/
theorem affineShears_le_map {x : Block V X} {y : Block V Y} {w : Block V W} (hx : x.Within w) (hy : y.Within w)
    (hxy : x.Disjoint y) : affineShears x y ≤ (affineGroup W).map w.act := fun g ⟨f, ⟨A, d, hf⟩, _, value⟩ => by
  obtain ⟨⟨xincl, -⟩, yincl, yproj⟩ := hx, hy
  simp only [part_apply] at xincl yincl yproj
  let x' : Block W X := ⟨w.proj.comp x.incl, x.proj.comp w.incl, by simp [xincl]⟩
  let y' : Block W Y := ⟨w.proj.comp y.incl, y.proj.comp w.incl, by simp [yincl]⟩
  have disjoint : x'.Disjoint y' := ⟨by simp [x', y', yincl, hxy.left], by simp [x', y', xincl, hxy.right]⟩
  refine ⟨shear x' _ (disjoint.ignores fun b => A b + d),
    affineShears_le_affineGroup x' y' ⟨fun u => A (y'.proj u) + d, ⟨A, d, fun _ => rfl⟩,
      disjoint.ignores fun b => A b + d, fun _ => rfl⟩, Equiv.ext fun v => ?_⟩
  rw [act_apply, shear_apply, add_sub_cancel_left, value, hf, ← yproj v, ← xincl]
  rfl

end Block

theorem Feeds.within {H : Subgroup (Perm V)} {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y'] {x : Block V X}
    {y : Block V Y} {x' : Block V X'} {y' : Block V Y'} (h : Feeds H x.part y.part)
    (hx : x'.Within x) (hy : y'.Within y) :
    Feeds H x'.part y'.part := fun A => (h (x'.part.comp (A.comp y'.part))).imp fun g hg =>
  ⟨hg.1, fun v => by simp only [hg.2, AddMonoidHom.comp_apply, x'.part_apply, y'.part_apply, hx.incl, hy.proj]⟩

open Block (words words_incl words_proj words_part words_disjoint)

theorem isPartition_words [Fintype P] [Nontrivial W] (e : V ≃+ (P → W)) : IsPartition fun p => (words e {p}).part where
  sum v := e.injective (funext fun q => by
    rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single q fun p ne => (words_part e v q).trans (ite_eq_right ne.symm)]
    exact (words_part e v q).trans (ite_eq_left rfl))
  disjoint p q ne v := by
    simp only [Block.part_apply, (words_disjoint e (S := {p}) (T := {q}) (by simpa using ne)).left, map_zero]
  nonempty p := have : Nonempty ({p} : Set P) := ⟨p, rfl⟩; Block.exists_part_ne_zero _

/-- **Lemma 8.7(a)**, for sets of words. The source `S` of the first group may meet the target `T'` of the second. -/
theorem cosLE_words_words [Module (ZMod 2) V] [Fintype V] [Module (ZMod 2) W] [Fintype W] (e : V ≃+ (P → W))
    {T S T' S' : Set P} (first : ∀ p ∈ T, p ∉ S) (second : ∀ p ∈ T', p ∉ S') (one_way : ∀ p ∈ T, p ∉ S') :
    CosLE (affineShears (words e T) (words e S) ⊔ affineShears (words e T') (words e S'))
      (affineShears (words e T) (words e S)) (affineShears (words e T') (words e S')) (√(Fintype.card W))⁻¹ := by
  obtain ⟨s, divide⟩ := exists_multiplication W
  let times (S : Set P) : W →+ (S → W) →+ S → W :=
    .mk' (fun c => .mk' (fun f p => s c (f p)) fun _ _ => funext fun _ => map_add _ _ _)
      fun c c' => AddMonoidHom.ext fun _ => funext fun _ => by simp
  have times_apply (S c f p) : times S c f p = s c (f p) := rfl
  clear_value times
  refine cosLE_shears_of_slopes _ _ (words_disjoint e first).ignores_affine
    (fun g hg => ⟨(words_disjoint e one_way).ignores_affine g hg, (words_disjoint e second).ignores_affine g hg⟩)
    (times T') (fun c g ⟨A, d, value⟩ => ⟨(times T' c).comp A, times T' c d, by simp [value]⟩) fun f ⟨A, d, value⟩ => ?_
  let shared : (T' → W) →+ S → W := (words e S).proj.comp (words e T').incl
  refine ⟨A.comp shared, fun v b => by simp [value, shared, add_right_comm], fun c hc => ?_⟩
  obtain ⟨c', undo⟩ := divide c hc
  refine ⟨_, ⟨A.comp (times S c'), 0, fun _ => rfl⟩, (A.comp (times S c')).comp shared, fun v b => by simp [shared],
    fun b => congrArg A (funext fun p => ?_)⟩
  by_cases h : p.1 ∈ T' <;> simp [shared, times_apply, words_proj, words_incl, h, undo]

end AESIndependence
