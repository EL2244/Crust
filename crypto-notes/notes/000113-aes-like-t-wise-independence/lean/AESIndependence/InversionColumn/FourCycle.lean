import AESIndependence.Angles.CommutingFamilies
import AESIndependence.Blocks.Generation
import AESIndependence.Blocks.TwoShears
import AESIndependence.InversionColumn.Degree

/-!
# Two words that add quadratic functions to each other

With only two words there is no third word to play the part of `z` in the toy. So we cut each word into two blocks. Each
of the four blocks is added to the next, round a cycle that alternates between the words, and one of the four steps also
adds a cube. Consecutive steps are like those of the toy, opposite steps commute, and together they generate the even
permutations.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv Relation
open scoped RealInnerProductSpace

variable {V W X Y K R E : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y] [Field K]
  [AddCommGroup R] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : OrthRep (Perm V) E} {x y : Block V W} {f g : E}

variable (ρ x y) in
/-- Every map that adds a quadratic function of the block `y` to the block `x` fixes `f`. -/
def QuadraticsFix (f : E) : Prop :=
  ∀ h : W → W, DegreeLT 3 h → ∀ π : Perm V, (∀ v, π v = v + x.incl (h (y.proj v))) → ρ π f = f

private theorem QuadraticsFix.affine (hf : QuadraticsFix ρ x y f) (u : Block W X) (w : Block W Y) :
    ρ.Fixed (affineShears (x.comp u) (y.comp w)) f := fun π ⟨_, ⟨A, d, eq⟩, _, hπ⟩ =>
  hf _ ((((DegreeLT.linear (k := 1) A).add (.const d)).comp w.proj 0).map u.incl) π fun v => by simp [hπ, eq]

private theorem QuadraticsFix.cubic [CharP K 2] (hf : QuadraticsFix ρ x y f) (u : Block W X) (w : Block W K) :
    ρ.Fixed (cubicShears (x.comp u) (y.comp w)) f := fun π ⟨_, ⟨B, A, d, eq⟩, _, hπ⟩ =>
  hf _ (((((DegreeLT.cube.map B).add (.linear A)).add (.const d)).comp w.proj 0).map u.incl) π fun v => by simp [hπ, eq]

variable [Module (ZMod 2) V] [Fintype V] [Fintype K] [Fintype R]

section
variable {x₁ y₁ : Block V K} {x₂ y₂ : Block V R} (hx : x₁.Disjoint x₂) (hy : y₁.Disjoint y₂) (h₁₁ : x₁.Disjoint y₁)
  (h₁₂ : x₁.Disjoint y₂) (h₂₁ : x₂.Disjoint y₁) (h₂₂ : x₂.Disjoint y₂) (hK : 16 ≤ Fintype.card K)
  (hR : Fintype.card K ≤ Fintype.card R)
include hx hy h₁₁ h₁₂ h₂₁ h₂₂ hK hR

private theorem cosLE_cycle :
    CosLE (cubicShears x₁ y₁ ⊔ affineShears x₂ y₂ ⊔ (affineShears y₁ x₂ ⊔ affineShears y₂ x₁))
      (cubicShears x₁ y₁ ⊔ affineShears x₂ y₂) (affineShears y₁ x₂ ⊔ affineShears y₂ x₁)
      (2 * √(3 / Fintype.card K)) := by
  have le {n : ℕ} (h : Fintype.card K ≤ n) : (√n)⁻¹ ≤ √(3 / Fintype.card K) := by
    rw [← Real.sqrt_inv, inv_eq_one_div]
    exact Real.sqrt_le_sqrt (div_le_div₀ (by norm_num) (by norm_num) (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 h))
  have first : Commutes (cubicShears x₁ y₁) (affineShears x₂ y₂) := commute_shears h₂₁.ignores_cubic h₁₂.ignores_affine
  have second : Commutes (affineShears y₁ x₂) (affineShears y₂ x₁) :=
    commute_shears h₂₂.symm.ignores_affine h₁₁.symm.ignores_affine
  simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false, Nat.cast_ofNat] using
    CosLE.of_commuting_families (X := fun b => cond b (cubicShears x₁ y₁) (affineShears x₂ y₂))
      (Y := fun b => cond b (affineShears y₁ x₂) (affineShears y₂ x₁)) (adj := fun _ _ => True) (d := 2)
      (Real.sqrt_nonneg (3 / Fintype.card K)) (by simp [first, first.symm]) (by simp [second, second.symm]) (by simp)
      (fun | true, true, _ => cosLE_cubic_affine h₁₁ hx h₂₁.symm
           | true, false, _ => (cosLE_affine_cubic h₁₂.symm hy.symm h₁₁).swap.mono (le le_rfl)
           | false, true, _ => (cosLE_affine_affine h₂₁.symm hy h₂₂).swap.mono (le hR)
           | false, false, _ => (cosLE_affine_affine h₂₂ hx.symm h₁₂.symm).mono (le hR))
      (fun _ => Finset.card_le_univ _) fun _ => Finset.card_le_univ _

private theorem four_steps_generate [DecidableEq V] (sum : ∀ v, x₁.part v + x₂.part v + (y₁.part v + y₂.part v) = v)
    {H : Subgroup (Perm V)}
    (le : cubicShears x₁ y₁ ⊔ affineShears x₂ y₂ ⊔ (affineShears y₁ x₂ ⊔ affineShears y₂ x₁) ≤ H) :
    alternatingGroup V ≤ H := by
  simp only [sup_le_iff] at le
  obtain ⟨⟨cubic, c⟩, b, d⟩ := le
  obtain ⟨r, hr⟩ := Fintype.exists_ne_of_one_lt_card (by omega) (0 : R)
  let e : Fin 4 → V →+ V := ![x₁.part, y₁.part, x₂.part, y₂.part]
  have partition : IsPartition e := by
    refine ⟨fun v => ?_, ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_four, add_assoc, add_add_add_comm]; exact sum v
    · simp [e, Fin.forall_fin_succ, hx.left, hx.right, hy.left, hy.right, h₁₁.left, h₁₁.right, h₁₂.left, h₁₂.right,
        h₂₁.left, h₂₁.right, h₂₂.left, h₂₂.right]
    · exact ⟨![x₁.incl 1, y₁.incl 1, x₂.incl r, y₂.incl r] i, by fin_cases i <;> simp [e, hr]⟩
  have step (i : Fin 4) : Feeds H (e i) (e (i + 1)) := by
    fin_cases i
    · exact feeds_of_le h₁₁ ((linearShears_le_affineShears _ _).trans ((affineShears_le_cubicShears _ _).trans cubic))
    · exact feeds_of_le h₂₁.symm ((linearShears_le_affineShears _ _).trans b)
    · exact feeds_of_le h₂₂ ((linearShears_le_affineShears _ _).trans c)
    · exact feeds_of_le h₁₂.symm ((linearShears_le_affineShears _ _).trans d)
  have linear : linearGroup V ≤ H := linearGroup_le partition fun i j => by
    have next : TransGen (fun i j => Feeds H (e i) (e j)) i (i + 1) := .single (step i)
    obtain rfl | rfl | rfl | rfl : j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 ∨ j = i + 1 + 1 + 1 + 1 := by omega
    exacts [next, next.tail (step _), (next.tail (step _)).tail (step _),
      ((next.tail (step _)).tail (step _)).tail (step _)]
  exact alternatingGroup_le (hK.trans (Fintype.card_le_of_injective _ x₁.incl_injective)) (by omega)
    (affineGroup_le linear (by simp) (b (addKey_mem_affineShears _ 1))) h₁₁ cubic

end

/-- **Lemma 12.2(b),** for any way to cut a word into a field `K` and a larger block `R`. -/
theorem inner_le_of_quadraticsFix [DecidableEq V] [CharP K 2] (h : x.IsCompl y) (cut : W ≃+ K × R)
    (hK : 16 ≤ Fintype.card K) (hR : Fintype.card K ≤ Fintype.card R) (hf : QuadraticsFix ρ x y f)
    (hg : QuadraticsFix ρ y x g) (bias : ρ.avg (alternatingGroup V) f = 0) :
    ⟪f, g⟫ ≤ 2 * √(3 / Fintype.card K) * (‖f‖ * ‖g‖) := by
  obtain ⟨u, w, halves⟩ : ∃ (u : Block W K) (w : Block W R), u.IsCompl w :=
    ⟨.comp (.ofEquiv cut) .fst, .comp (.ofEquiv cut) .snd, ⟨by simp, by simp⟩, fun v => cut.injective (by simp)⟩
  have inside (z : Block V W) : (z.comp u).Disjoint (z.comp w) := ⟨by simp [halves.left], by simp [halves.right]⟩
  have across {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (u : Block W X) (w : Block W Y) :
      (x.comp u).Disjoint (y.comp w) := ⟨by simp [h.left], by simp [h.right]⟩
  have generates := four_steps_generate (inside x) (inside y) (across u u) (across u w) (across w u) (across w w) hK hR
    (fun v => by simp only [Block.part_apply, Block.comp_incl, Block.comp_proj, ← map_add, halves.sum, h.sum]) le_rfl
  exact (cosLE_cycle (inside x) (inside y) (across u u) (across u w) (across w u) (across w w) hK hR).inner_le ρ
    (OrthRep.fixed_sup.2 ⟨hf.cubic u u, hf.affine w w⟩) (OrthRep.fixed_sup.2 ⟨hg.affine u w, hg.affine w u⟩)
    (by rw [← ρ.avg_avg_of_ge generates, bias, map_zero])

end AESIndependence.InversionColumn
