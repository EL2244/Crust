import AESIndependence.Angles.Spreading
import AESIndependence.Blocks.Generation
import AESIndependence.Blocks.TwoShears
import AESIndependence.InversionColumn.Directions
import AESIndependence.Rounds.Keyed
import Shared.Algebra.Groups.AlternatingSimple

/-!
# Quadratic functions of a random linear form

With three or more words, quadratic additions after a random linear map leave only about `4 / q` of the squared length
of a bias. Call two of the words `o` and `j`, and the others the rest. Three groups form a cycle: the first adds the
cube of word `o` to word `j`, the second adds word `j` to the rest, and the third adds the rest to word `o`. Any two of
them are nearly orthogonal, and together they generate the even permutations.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv Relation

variable {F E : Type} [Field F] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℕ} {o j : Fin a}

/-! ## The two linear groups -/

/-- The indicator of the words other than `o` and `j`. -/
private def rest (o j : Fin a) : Fin a → F := fun i => if i = o ∨ i = j then 0 else 1

private def restTo (o j : Fin a) : (Fin a → F) →ₗ[F] (Fin a → F) →ₗ[F] Fin a → F :=
  .mk₂ F (fun w x => ((rest o j * w) ⬝ᵥ x) • Pi.single o 1) (by simp [mul_add, add_smul]) (by simp [mul_smul])
    (by simp [add_smul]) (by simp [mul_smul])

private def toRest (o j : Fin a) : (Fin a → F) →ₗ[F] (Fin a → F) →ₗ[F] Fin a → F :=
  .mk₂ F (fun w x => x j • (rest o j * w)) (by simp [mul_add]) (by simp [smul_smul, mul_comm]) (by simp [add_smul])
    (by simp [mul_smul])

private theorem restTo_apply (w x : Fin a → F) : restTo o j w x = ((rest o j * w) ⬝ᵥ x) • Pi.single o 1 := rfl

private theorem toRest_apply (w x : Fin a → F) : toRest o j w x = x j • (rest o j * w) := rfl

variable (F) in
/-- The paper's `X₁`, which adds a linear form in the rest to word `o`. -/
private def addRest (o j : Fin a) : Subgroup (Perm (Fin a → F)) := tilts (restTo o j) (by simp [restTo_apply, rest])

variable (F) in
/-- The paper's `X₂`, which adds multiples of word `j` to the rest. -/
private def addToRest (o j : Fin a) : Subgroup (Perm (Fin a → F)) := tilts (toRest o j) (by simp [toRest_apply, rest])

private theorem smul_single_one (c : F) (i : Fin a) : c • (Pi.single i 1 : Fin a → F) = Pi.single i c := by
  rw [← Pi.single_smul', smul_eq_mul, mul_one]

variable [Fintype F] [CharP F 2] (hjo : j ≠ o)

local notation "q" => (Fintype.card F : ℝ)

/-! ## Lemma 12.2(a) -/

section
include hjo

private theorem spreads_cube_addRest : Spreads (cubicShears (.word F j) (.word F o)) (addRest F o j) (3 / q) := by
  let _ := ZMod.algebra F 2
  let form : (Fin a → F) →+ (Fin a → F) → F := .mk' (fun w x => (rest o j * w) ⬝ᵥ x) fun _ _ => by ext; simp [mul_add]
  have value (w x) : form w x = (rest o j * w) ⬝ᵥ x := rfl
  have ignores : ∀ g ∈ form.range, Ignores (.word F j) g ∧ Ignores (.word F o) g := by
    rintro _ ⟨w, rfl⟩
    simp [Ignores, value, rest]
  have same : addRest F o j = shears (.word F o) form.range := Subgroup.ext fun g =>
    ⟨fun ⟨w, h⟩ => ⟨form w, ⟨w, rfl⟩, (ignores _ ⟨w, rfl⟩).2, by simp [h, value, restTo_apply, smul_single_one]⟩,
      fun ⟨_, ⟨w, eq⟩, _, h⟩ => ⟨w, by simp [h, ← eq, value, restTo_apply, smul_single_one]⟩⟩
  rw [same]
  exact spreads_cubicShears_shears (Block.word_disjoint hjo) ignores fun c _ ⟨w, eq⟩ =>
    ⟨c • w, funext fun x => by simp [← eq, value]⟩

private theorem spreads_cube_addToRest : Spreads (cubicShears (.word F j) (.word F o)) (addToRest F o j) (1 / q) := by
  refine spreads_tilts _ _ (s := o) (by simp [toRest_apply, rest])
    (K := {h | ∃ (B A : F →+ F) (d : F), ∀ z, h z = B (z ^ 3) + A z + d})
    (fun c h ⟨B, A, d, eq⟩ => ⟨.comp (.mulLeft c) B, .comp (.mulLeft c) A, c * d, fun z => by simp [eq, mul_add]⟩)
    (u := fun _ : Unit => Pi.single j 1) (by simp [hjo.symm]) fun g => ⟨?_, ?_⟩
  · exact fun ⟨f, ⟨B, A, d, eq⟩, _, h⟩ => ⟨_, ⟨B, A, d, fun _ => rfl⟩, (), fun x => by
      rw [h, eq, smul_single_one]; rfl⟩
  · exact fun ⟨h, ⟨B, A, d, eq⟩, _, hg⟩ => ⟨fun x => h (x o), ⟨B, A, d, fun x => eq _⟩,
      (Block.word_disjoint hjo).ignores h, fun x => by rw [hg, smul_single_one]; rfl⟩

private theorem spreads_addToRest_addRest : Spreads (addToRest F o j) (addRest F o j) (1 / q) := by
  refine spreads_tilts _ _ (s := j) (by simp [restTo_apply, hjo]) (K := {h | ∃ c : F, ∀ z, h z = c * z})
    (fun c h ⟨d, eq⟩ => ⟨c * d, by simp [eq, mul_assoc]⟩) (u := fun w => rest o j * w) (by simp [rest])
    fun g => ⟨?_, ?_⟩
  · exact fun ⟨w, h⟩ => ⟨id, ⟨1, by simp⟩, w, h⟩
  · exact fun ⟨h, ⟨c, eq⟩, w, hg⟩ => ⟨c • w, fun x => by simp [hg, eq, toRest_apply, mul_smul]⟩

private theorem cycle_generates [DecidableEq F] (ha : 3 ≤ a) (hq : 4 ≤ Fintype.card F) :
    alternatingGroup (Fin a → F) ≤ cubicShears (.word F j) (.word F o) ⊔ (addRest F o j ⊔ addToRest F o j) := by
  set H := cubicShears (.word F j) (.word F o) ⊔ (addRest F o j ⊔ addToRest F o j)
  let Arc (i l : Fin a) := i ≠ l ∧ AddsMultiples H i l
  have first : Arc j o := ⟨hjo, fun c => ⟨shear (.word F j) (c * · o) ((Block.word_disjoint hjo).ignores (c * ·)),
    Subgroup.mem_sup_left (shear_mem (𝓕 := cubicFunctions F (.word F o)) ⟨0, .mulLeft c, 0, by simp⟩ _), fun _ => rfl⟩⟩
  have second {i} (ho : i ≠ o) (hj : i ≠ j) : Arc i j := ⟨hj, fun c =>
    ⟨_, Subgroup.mem_sup_right (Subgroup.mem_sup_right (tilt_mem _ _ (Pi.single i c))), fun x => funext fun l => by
      by_cases h : l = i <;> simp [tilt_apply, toRest_apply, rest, h, ho, hj, mul_comm]⟩⟩
  have third {i} (ho : i ≠ o) (hj : i ≠ j) : Arc o i := ⟨ho.symm, fun c =>
    ⟨_, Subgroup.mem_sup_right (Subgroup.mem_sup_left (tilt_mem _ _ (Pi.single i c))), fun x => by
      simp [tilt_apply, restTo_apply, dotProduct, Pi.single_apply, smul_single_one, rest, ho, hj]⟩⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {o, j}) (t := Finset.univ)
    (Finset.card_le_two.trans_lt (by rwa [Finset.card_univ, Fintype.card_fin]))
  obtain ⟨ro, rj⟩ : r ≠ o ∧ r ≠ j := by simpa using hr
  have around : TransGen Arc o j := .head (third ro rj) (.single (second ro rj))
  refine alternatingGroup_le_of_addsMultiples hq (fun i l => .of_path (.trans (b := o) ?_ ?_)) hjo le_sup_left
  · by_cases ho : i = o; · exact ho ▸ around.tail first
    by_cases hj : i = j
    exacts [hj ▸ .single first, .head (second ho hj) (.single first)]
  · by_cases ho : l = o; · exact ho ▸ around.tail first
    by_cases hj : l = j
    exacts [hj ▸ around, .single (third ho hj)]

end

/-! ## A random linear map -/

/-- The paper's `s₀` for three or more words. -/
def formBound (Q : ℝ) : ℝ := (4 + 2 * √(3 / Q)) / (Q - 1)

omit [Fintype F] in
private theorem cubicShears_le (hjo : j ≠ o) : cubicShears (.word F j) (.word F o) ≤ quadraticAdditions F o := by
  rintro g ⟨f, ⟨B, A, d, eq⟩, -, hg⟩
  rw [show g = additions o fun z => (B (z ^ 3) + A z + d) • (Pi.single j 1 : Fin a → F) from Equiv.ext fun x => by
    rw [additions_smul (by simp [hjo.symm]), hg, eq, smul_single_one]; rfl]
  exact Involutions.mem_span _
    (smul_mem_quadratic (mem_quadratic.2 (((DegreeLT.cube.map B).add (.linear A)).add (.const d))) _)

/-- The three angles combine to the bound `s₀`. -/
private theorem spreads_cube (hjo : j ≠ o) :
    Spreads (cubicShears (.word F j) (.word F o)) (addRest F o j ⊔ addToRest F o j) (formBound q) := by
  have value {Q : ℝ} (one : 1 < Q) : √(1 / Q) < 1 ∧
      (3 / Q + 1 / Q + 2 * √(3 / Q) * √(1 / Q) * √(1 / Q)) / (1 - √(1 / Q) ^ 2) = formBound Q := by
    have pos : 0 < Q := by linarith
    have ne : Q - 1 ≠ 0 := by linarith
    refine ⟨(Real.sqrt_lt' one_pos).2 (by rwa [one_pow, div_lt_one pos]), ?_⟩
    rw [mul_assoc _ √(1 / Q), ← sq, Real.sq_sqrt (by positivity), formBound]
    field_simp
    ring
  obtain ⟨small, eq⟩ := value (Nat.one_lt_cast.2 (Fintype.one_lt_card (α := F)))
  rw [← eq]
  exact Spreads.sup (spreads_cube_addRest hjo) (spreads_cube_addToRest hjo) (spreads_addToRest_addRest hjo).cosLE.swap
    (by positivity) (by positivity) small

variable [DecidableEq F]

/-- The conjugates of the first group form a normal subgroup of the alternating group, which is simple. -/
private theorem conjugates_generate (hjo : j ≠ o) (ha : 3 ≤ a) (hq : 4 ≤ Fintype.card F) :
    alternatingGroup _ ≤ conjugates (cubicShears (.word F j) (.word F o)) (addRest F o j ⊔ addToRest F o j) := by
  have normal := (cycle_generates hjo ha hq).trans
    (sup_le (le_conjugates.trans Subgroup.le_normalizer) le_normalizer_conjugates)
  refine Perm.alternatingGroup_le_of_conj_mem (fun σ hσ τ hτ => (normal hτ σ).1 hσ) ?_ fun bot => ?_
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact le_trans (by norm_num) ((Nat.pow_le_pow_right (by norm_num) ha).trans (Nat.pow_le_pow_left hq a))
  · have key := bot.le (le_conjugates (affineShears_le_cubicShears _ _ (addKey_mem_affineShears _ 1)))
    simpa using congrFun (Equiv.congr_fun (Subgroup.mem_bot.1 key) 0) j

/-- A uniform element of a group stays uniform when it is multiplied by an element of a subgroup. -/
private theorem ex_le_of_cosets {G : Type} [Group G] [Finite G] {Y U : Subgroup G} (le : Y ≤ U) (w : G → ℝ) {s : ℝ}
    (h : ∀ g, ((unif Y).ex fun y => w (y * g)) ≤ s) : ((unif U).ex fun g => w g) ≤ s := by
  have slide (y : Y) : ((unif U).ex fun g => w g) = (unif U).ex fun g => w (y * g) :=
    (ex_unif_comp (law_mul_left (⟨y, le y.2⟩ : U)) fun g => w g).symm
  rw [← (unif Y).ex_const ((unif U).ex fun g => w g), Law.ex_congr _ slide, Law.ex_comm]
  exact Law.ex_le_const _ fun g => h g

/-- Step 3 of **Lemma 12.3.** -/
theorem ex_sq_norm_avg_quadratic_le (ha : 3 ≤ a) (hq : 4 ≤ Fintype.card F) (o : Fin a)
    (ρ : OrthRep (Perm (Fin a → F)) E) {f : E} (bias : ρ.avg (alternatingGroup _) f = 0) :
    ((unif (fieldLinearGroup F a)).ex fun g => ‖ρ.avg (quadraticAdditions F o) (ρ g f)‖ ^ 2) ≤
      formBound q * ‖f‖ ^ 2 := by
  obtain ⟨j, hjo⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) o
  refine ex_le_of_cosets (Y := addRest F o j ⊔ addToRest F o j)
    (sup_le (tilts_le_fieldLinearGroup _ _) (tilts_le_fieldLinearGroup _ _))
    (fun g => ‖ρ.avg (quadraticAdditions F o) (ρ g f)‖ ^ 2) fun g => ?_
  have bound := spreads_cube hjo ρ (ρ g f) (by
    rw [← ρ.avg_avg_of_ge (conjugates_generate hjo ha hq), ρ.avg_map_comm (normalizes_alternating g), bias, map_zero,
      map_zero])
  rw [ρ.norm_map] at bound
  refine (Law.ex_mono _ fun y => ?_).trans bound
  simp only [ρ.mul_apply]
  exact ρ.sq_norm_avg_anti (cubicShears_le hjo) _

end AESIndependence.InversionColumn
