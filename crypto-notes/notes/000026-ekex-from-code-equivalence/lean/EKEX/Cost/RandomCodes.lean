import EKEX.Cost.Frames
import EKEX.Geometry.RandomCodes

/-! # Drawing frames, self-orthogonal codes and isometries

All three are made from a uniform tuple of orthogonal vectors. -/

noncomputable section
namespace EKEX
open Complexity Matrix LinearCode Geometry
open Fintype (card)
variable {p : ℕ} [Modulus p] {I κ α : Type} [Coordinates I] [Bits α] {e k l n s : ℕ}

/-- An isometry is written as the images of the unit vectors. -/
def Geometry.Isom.rows (g : Isom p I) : Matrix I I (ZMod p) := Matrix.of fun i => g • (Pi.single i 1 : I → ZMod p)

instance isomBits : Bits (Isom p I) := writtenAs Isom.rows

namespace Circuit

@[circuit] theorem rows : HasCirc (fun g : Isom p I => g.rows) 0 := recode input fun j => ⟨j, fun _ => rfl⟩

@[circuit] theorem isom_vector (g : Isom p I) (v : I → ZMod p) : g • v = v ᵥ* g.rows :=
  (g.map.toMatrix'_mulVec v).symm.trans (mulVec_transpose g.rows v)

@[circuit] theorem isom_code (g : Isom p I) (X : Code p I) : g • X = ofGenerator (echelon X * g.rows) :=
  (map_code X g.map).trans (congrArg _ (funext fun _ => isom_vector g _))

end Circuit

instance faithful_isom : Faithful (Isom p I) :=
  faithful_writtenAs fun g k h => Isom.ext fun v => by rw [Circuit.isom_vector, h, Circuit.isom_vector]

namespace Samples

@[circuit] theorem tuple [Fintype κ] [DecidableEq κ] {negative : Bool} (size : card I + card κ + 1 ≤ n) (count : card κ ≤ e) :
    Samples (fun x : Code p I × Finset κ => uniformOn (Perpendicular x.1 (sign negative) x.2))
      ((e + 1) * (2 ^ 19 * (n * (n * n)) + 2 ^ 33 * (n * n) + 2 ^ 37 * n)) :=
  (perpendicular (by cases negative <;> simp [sign]) (by omega) le_rfl (by omega)).mono (Nat.mul_le_mul_right _ (by omega))

@[circuit] theorem randomFrame_eq (C : Code p I) (e : ℕ) : randomFrame C e = @_root_.ite _ (C ≤ C.dual) (Classical.propDecidable _)
    (uniformOn (Perpendicular (C ⊔ ofGenerator (of fun j i => echelon C i j)) (sign true) .univ)) (.pure 0) := by
  split_ifs with h
  · have reduced (v : I → ZMod p) : representative C v = v ↔ ∀ j, (fun i => echelon C i j) ⬝ᵥ v = 0 := by
      simp only [representative, sub_eq_self, dotProduct_comm _ v]; exact funext_iff
    refine uniformOn_congr fun b => ⟨fun f i => ?_, fun f => ?_⟩
    · exact ⟨mem_dual_with.2 ⟨f.mem_dual i, (reduced _).1 (f.reduced i)⟩, by simp, fun _ => (f.gram i i).trans (ite_eq_left rfl),
        fun j ne => (f.gram i j).trans (ite_eq_right ne)⟩
    · refine ⟨h, fun i => (mem_dual_with.1 (f i).1).1, fun i j => ?_, fun i => (reduced _).2 (mem_dual_with.1 (f i).1).2⟩
      split_ifs with e
      exacts [e ▸ (f i).2.2.1 (by simp), (f i).2.2.2 j e]
  · exact uniformOn_of_not fun ⟨_, f⟩ => h f.selfOrthogonal

/-! ## Self-orthogonal codes -/

/-- The code spanned by the vectors `b + ι b'` for `k` pairs of vectors. -/
def pairSpan (b : Fin k × Bool → I → ZMod p) : Code p I := ofGenerator (of fun i => b (i, false) + (ι : ZMod p) • b (i, true))

theorem selfOrthogonal_pairSpan {b : Fin k × Bool → I → ZMod p} (h : Perpendicular ⊥ (sign false) .univ b) :
    SelfOrthogonal k (pairSpan b) := by
  have gram i j : b i ⬝ᵥ b j = if i = j then 1 else 0 := by
    split_ifs with e; exacts [e ▸ (h i).2.2.1 (by simp), (h i).2.2.2 j e]
  refine ⟨ofGenerator_le.2 fun i => Circuit.mem_dual_rows.2 (funext fun j => ?_), ?_⟩
  · change (b (j, false) + (ι : ZMod p) • b (j, true)) ⬝ᵥ (b (i, false) + (ι : ZMod p) • b (i, true)) = 0
    by_cases e : j = i <;> simp [gram, e, Modulus.ι_mul_ι]
  · refine (finrank_span_eq_card (b := fun i => b (i, false) + (ι : ZMod p) • b (i, true))
      (Fintype.linearIndependent_iff.2 fun a zero i => ?_)).trans (Fintype.card_fin k)
    simpa [sum_dotProduct, gram] using congrArg (· ⬝ᵥ b (i, false)) zero

/-- A uniform self-orthogonal code of dimension `k` is made from `k` pairs of uniform orthonormal vectors. -/
@[circuit] theorem randomCode_eq (k : ℕ) : randomCode p I k = if 2 * k ≤ card I then
    (uniformOn (Perpendicular (⊥ : Code p I) (sign false) (.univ : Finset (Fin k × Bool)))).map pairSpan else .pure ⊥ := by
  split_ifs with fits
  swap
  · exact uniformOn_of_not fun ⟨_, h⟩ => fits h.two_mul_le
  obtain ⟨place, inj⟩ : Nonempty (Fin k × Bool ↪ I) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have possible : ∃ b, Perpendicular (⊥ : Code p I) (sign false) (.univ : Finset (Fin k × Bool)) b :=
    ⟨fun i => Pi.single (place i) 1, fun i => ⟨by simp, by simp, by simp [sign], fun j ne => by simp [inj.eq_iff, ne, ne.symm]⟩⟩
  refine (eq_randomCode (fun X hX => ?_) fun g => ?_).symm
  · obtain ⟨b, hb, rfl⟩ := Law.mem_support_map.1 hX
    exact selfOrthogonal_pairSpan ((mem_support_uniformOn possible).1 hb)
  conv_rhs => rw [← map_uniformOn_equiv (R := Perpendicular (⊥ : Code p I) (sign false) .univ) possible
    (MulAction.toPerm g) fun b => by simp [Perpendicular]]
  rw [Law.map_map, Law.map_map]
  refine Law.map_congr _ fun b => eq_of_forall_ge_iff fun X => ?_
  change Submodule.map g.map _ ≤ X ↔ _
  rw [Submodule.map_le_iff_le_comap, pairSpan, pairSpan, ofGenerator_le, ofGenerator_le]
  refine forall_congr' fun i => ?_
  change g.map (_ + _ • _) ∈ X ↔ _
  rw [map_add, map_smul]; rfl

attribute [circuit] pairSpan

/-! ## Isometries -/

/-- The images of the unit vectors of `B`. -/
def images (B : Finset I) (g : Isom p I) : I → I → ZMod p := fun i => if i ∈ B then g • (Pi.single i 1 : I → ZMod p) else 0

theorem perpendicular_iff {B : Finset I} {b : I → I → ZMod p} :
    Perpendicular (space p B).dual (sign false) B b ↔ ∃ g, Fixes (space p B).dual g ∧ images B g = b := by
  have maps (g : Isom p I) (fixes : Fixes (space p B).dual g) : Perpendicular (space p B).dual (sign false) B (images B g) := fun i => by
    by_cases h : i ∈ B
    · refine ⟨fun w hw => ?_, by simp [h], by simp [images, h, sign], fun j ne => ?_⟩
      · rw [images, ite_eq_left h, ← fixes w hw, dot_smul]; exact dual_dot hw (single_mem_space h 1)
      · by_cases h' : j ∈ B <;> simp [images, h, h', ne, ne.symm]
    · simp [images, h]
  refine ⟨fun h => ?_, fun ⟨g, fixes, e⟩ => e ▸ maps g fixes⟩
  obtain ⟨g, fixes, e⟩ := (maps 1 fixes_one).witt (by simp [sign]) h
  exact ⟨g, fixes, funext fun i => by by_cases h : i ∈ B <;> simp [← e, images, h]⟩

theorem rows_eq {B : Finset I} {g : Isom p I} (fixes : Fixes (space p B).dual g) :
    g.rows = of fun i => if i ∈ B then images B g i else Pi.single i 1 := funext fun i => by
  change g • (Pi.single i 1 : I → ZMod p) = if i ∈ B then images B g i else Pi.single i 1
  split_ifs with h
  exacts [(ite_eq_left h).symm, fixes _ (dual_space (p := p) B ▸ single_mem_space (Finset.mem_compl.2 h) 1)]

open Classical in
/-- The isometry with these images. -/
def withImages (B : Finset I) (b : I → I → ZMod p) : Isom p I :=
  if h : Perpendicular (space p B).dual (sign false) B b then (perpendicular_iff.1 h).choose else 1

open Classical in
@[circuit] theorem _root_.EKEX.Circuit.withImages {B : α → Finset I} {b : α → I → I → ZMod p}
    (h : HasCirc (fun x => if Perpendicular (space p (B x)).dual (sign false) (B x) (b x) then
      of fun i => if i ∈ B x then b x i else Pi.single i 1 else (1 : Isom p I).rows) s) : HasCirc (fun x => withImages (B x) (b x)) s := by
  change HasCirc (fun x => (Samples.withImages (B x) (b x)).rows) s
  refine h.congr fun x => ?_
  unfold Samples.withImages
  split_ifs with valid
  · obtain ⟨fixes, e⟩ := (perpendicular_iff.1 valid).choose_spec
    rw [rows_eq fixes, e]
  · rfl

@[circuit] theorem space_eq (B : Finset I) : space p B = ofParityCheck (of fun i j => if i = j ∧ i ∉ B then (1 : ZMod p) else 0) := by
  ext v
  rw [mem_ofParityCheck, mem_space, funext_iff]
  exact forall_congr' fun i => by by_cases h : i ∈ B <;> simp [mulVec, dotProduct, h]

@[circuit] theorem isometryOn_eq (B : Finset I) :
    isometryOn p B = (uniformOn (Perpendicular (space p B).dual (sign false) B)).map (withImages B) := by
  have spec {b} (h : Perpendicular (space p B).dual (sign false) B b) : Fixes (space p B).dual (withImages B b) ∧ images B (withImages B b) = b := by
    rw [withImages, dite_eq_left h]; exact (perpendicular_iff.1 h).choose_spec
  refine (map_uniformOn ⟨_, perpendicular_iff.2 ⟨1, fixes_one, rfl⟩⟩ (fun _ h => (spec h).1)
    (fun b b' h h' e => by rw [← (spec h).2, e, (spec h').2]) fun g fixes => ?_).symm
  have h := perpendicular_iff.2 ⟨g, fixes, rfl⟩
  exact ⟨_, h, Isom.ext fun v => by rw [Circuit.isom_vector, Circuit.isom_vector, rows_eq (spec h).1, (spec h).2, rows_eq fixes]⟩

attribute [circuit] Perpendicular

end Samples
end EKEX
