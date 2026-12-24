import AESIndependence.Angles.CosineRules
import AESIndependence.InversionColumn.Degree
import AESIndependence.InversionColumn.Spans
import AESIndependence.Rounds.Keyed
import AESIndependence.Word.CountingZeros
import AESIndependence.Word.Scalings
import Shared.Algebra.Fields.Trace

/-!
# The S-box randomises the source of an addition

In the toy, the step `x ↦ x + c y` makes a weighted sum of the `x` uniform unless the same sum of the `y` is zero, and a
second step makes that unlikely. Here the two keys around the inversion of `y` take the place of the second step.

The setting is a representation in which a permutation `π` of the word `y` acts as `ω π`, and in which `N g` adds `g y`
to some other part of the state. A character of `N` is a weighted sum. If the weights are an affine function of `y`,
then every quadratic addition leaves the sum alone. For all other weights, the count of zeros applies.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv Finset
open scoped RealInnerProductSpace

variable {F G E : Type} [Field F] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℕ} {p : ℝ}

/-- The paper's `p₁`: the bound of Lemma 10.2 on the chance that a weighted sum of `t` words vanishes. -/
def zeroChance (q : ℝ) (t : ℕ) : ℝ := min ((2 * t - 2) / q) (1 / 2 + 1 / (2 * q))

variable (F) in
/-- The functions that are affine over the field. -/
def lines : Set (F → F) := {g | ∃ u d, (fun y => u * y + d) = g}

theorem lines_subset_quadratic : lines F ⊆ quadratic F F := by
  rintro _ ⟨u, d, rfl⟩
  exact (DegreeLT.linear (k := 1) (.mulLeft u)).add (.const d)

variable [Fintype F] [DecidableEq F]

/-- Every character that occurs in `ρ` is a weighted sum with at most `t` terms. -/
def HasShortSums (ρ : OrthRep G E) (N : Involutions (F → F) G) (t : ℕ) : Prop :=
  ∀ χ f, ρ.component N χ f ≠ 0 → ∃ s : Finset F, #s ≤ t ∧ ∀ g : F → F, (∀ y ∈ s, g y = 0) → χ g = 0

variable [CharP F 2]

/-- Lemma 10.2 in terms of characters. -/
theorem pr_trivial_le (χ : Character (F → F)) (const : ∀ d, χ (fun _ => d) = 0) (curved : ∃ g ∈ quadratic F F, χ g ≠ 0)
    {s : Finset F} (few : #s ≤ t) (outside : ∀ g : F → F, (∀ y ∈ s, g y = 0) → χ g = 0) (hq : 16 ≤ Fintype.card F) :
    ((unif (F × F)).pr fun k => ∀ u, χ (fun y => u * ((y + k.2)⁻¹ + k.1)⁻¹) = 0) ≤ zeroChance (Fintype.card F) t := by
  let _ := ZMod.algebra F 2
  have weight (y : F) : ∃ w : F, ∀ z : F, χ (Pi.single y z) = Algebra.trace (ZMod 2) F (w * z) :=
    FiniteField.exists_forall_eq_trace_mul ((χ.comp (.single (fun _ => F) y)).toZModLinearMap 2)
  choose W hW using weight
  have value (g : F → F) : χ g = Algebra.trace (ZMod 2) F (∑ y, W y * g y) := by
    simp only [map_sum (Algebra.trace (ZMod 2) F), ← hW, ← map_sum χ, univ_sum_single]
  have vanishes (g : F → F) (h : ∀ u, χ (fun y => u * g y) = 0) : ∑ y, W y * g y = 0 :=
    FiniteField.eq_of_forall_trace_mul_eq (ZMod 2) fun u => by
      rw [zero_mul, map_zero, ← h u, value, sum_mul]
      exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  have notAffine : ¬∃ α β, ∀ y, W y = α * y + β := by
    rintro ⟨α, β, affine⟩
    obtain ⟨g, hg, ne⟩ := curved
    refine ne ?_
    simp only [value, affine, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, mul_zero, add_zero, map_zero,
      (mem_quadratic.1 hg).id_mul.sum_eq_zero hq, (mem_quadratic.1 hg).sum_eq_zero (by omega)]
  have support : #{y | W y ≠ 0} ≤ t := few.trans' <| card_le_card fun y => not_imp_not.1 fun out => by
    simpa using vanishes (fun z => if z = y then 1 else 0) fun u => outside _ fun z hz => by
      rw [ite_eq_right (ne_of_mem_of_not_mem hz out), mul_zero]
  refine (Law.pr_mono _ fun k : F × F => vanishes fun y => ((y + k.2)⁻¹ + k.1)⁻¹).trans ?_
  rw [pr_unif, Fintype.card_prod, Nat.cast_mul, ← sq, div_le_iff₀ (pow_pos (Nat.cast_pos.2 Fintype.card_pos) 2)]
  exact card_zeros_le (by simpa using vanishes (fun _ => 1) fun u => const _) notAffine support

variable [Finite G] {ρ : OrthRep G E} {ω : Perm F →* G} {N : Involutions (F → F) G}
  (conj : ∀ π g, N g * ω π = ω π * N (g ∘ π)) (short : HasShortSums ρ N t) (hq : 16 ≤ Fintype.card F)
  (hp : zeroChance (Fintype.card F) t ≤ p)
include conj short hq hp

/-- Inversion between two keys shrinks a vector that the affine additions fix and the quadratic ones average to zero. -/
theorem sq_norm_keyed_le {f : E} (keys : (ρ.comp ω).Fixed (translations F) f) (affine : ρ.Fixed (N.span (lines F)) f)
    (curved : ρ.avg (N.span (quadratic F F)) f = 0) : ‖(ρ.comp ω).keyed [inversion F] f‖ ^ 2 ≤ p * ‖f‖ ^ 2 := by
  let v (c : F) : Perm F := inversion F * addKey c * inversion F
  have move (π : Perm F) := avg_span_map ρ N (· ∘ π) (conj π) (lines F)
  -- Only the part of `f` that the affine additions still fix after `v c` can be correlated with `f`.
  have overlap (c : F) : ⟪f, ρ (ω (v c)) f⟫ ≤ ‖ρ.avg (N.span (lines F)) (ρ (ω (v c)) f)‖ ^ 2 := by
    have twice (h : E) : ρ (ω (v c)) (ρ (ω (v c)) h) = h := by
      rw [← ρ.mul_apply, ← map_mul, show v c * v c = 1 from Equiv.ext fun y => by
        simp [v, add_assoc, CharTwo.add_self_eq_zero], map_one, ρ.one_apply]
    have other (h : E) : ρ.avg (N.span ((· ∘ v c) '' lines F)) h =
        ρ (ω (v c)) (ρ.avg (N.span (lines F)) (ρ (ω (v c)) h)) := by rw [move, twice]
    calc ⟪f, ρ (ω (v c)) f⟫
        = ⟪f, ρ.avg (N.span (lines F)) (ρ.avg (N.span ((· ∘ v c) '' lines F)) (ρ (ω (v c)) f))⟫ := by
          rw [← (ρ.isProjection _).isSymmetric, other, twice, affine.avg_eq]
      _ ≤ _ := by
          rw [avg_span_comm, ← (ρ.isProjection _).isSymmetric, other]
          exact (real_inner_le_norm _ _).trans_eq (by rw [ρ.norm_map, sq])
  calc ‖(ρ.comp ω).keyed [inversion F] f‖ ^ 2
      = (unif (F × F)).ex fun k => ⟪f, ρ (ω (v k.1)) f⟫ := by
        rw [OrthRep.keyed_single, keys.avg_eq, ← (OrthRep.isProjection _ _).inner_self, OrthRep.avg_translations,
          real_inner_smul_right, inner_sum, inv_mul_eq_div, ← ex_unif, ex_unif_pair]
        refine Law.ex_congr _ fun c => ?_
        rw [OrthRep.inner_map_left, inversion_inv]
        simp only [v, Law.ex_const, map_mul, Module.End.mul_apply, OrthRep.comp_apply]
    _ ≤ (unif (F × F)).ex fun k => ‖ρ.avg (N.span ((· ∘ ⇑(v k.1 * addKey k.2)) '' lines F)) f‖ ^ 2 :=
        Law.ex_mono _ fun k => (overlap k.1).trans_eq <| by
          rw [← ρ.norm_map (ω (v k.1 * addKey k.2)) (ρ.avg _ f), ← move, map_mul ω (v k.1), ρ.mul_apply,
            show ρ (ω (addKey k.2)) f = f from keys _ (addKey_mem _)]
    _ ≤ p * ‖f‖ ^ 2 := ex_sq_norm_avg_span_le _ _ fun χ occurs => by
        obtain ⟨s, few, hs⟩ := short χ f occurs
        have const (d : F) : χ (fun _ => d) = 0 :=
          by_contra fun ne => occurs (ρ.component_eq_zero N (fixed_span.1 affine _ ⟨0, d, by simp⟩) ne)
        refine le_trans (Law.pr_mono _ fun k h u => h _ ⟨_, ⟨u, 0, rfl⟩, funext fun _ => add_zero _⟩)
          ((pr_trivial_le χ const (exists_ne_zero_of_avg_eq_zero curved occurs) few hs hq).trans hp)

/-- The core of **Lemma 12.5.** After an inversion between two keys, random affine additions leave little more of a
vector than random quadratic additions do. -/
theorem sq_norm_avg_lines_keyed_le (pos : 0 ≤ p) (f : E) :
    ‖ρ.avg (N.span (lines F)) ((ρ.comp ω).keyed [inversion F] f)‖ ^ 2 ≤
      ‖ρ.avg (N.span (quadratic F F)) ((ρ.comp ω).keyed [inversion F] f)‖ ^ 2 + p * ‖f‖ ^ 2 := by
  have keys := (ρ.comp ω).fixed_keyed [inversion F] f
  have adjoint := (ρ.comp ω).inner_keyed (inversion F) f
  generalize (ρ.comp ω).keyed [inversion F] f = h at keys adjoint ⊢
  have le : N.span (lines F) ≤ N.span (quadratic F F) := span_mono lines_subset_quadratic
  have stays {B : Set (F → F)} (closed : ∀ d : F, ∀ g ∈ B, g ∘ addKey d ∈ B) :
      (ρ.comp ω).Fixed (translations F) (ρ.avg (N.span B) h) := by
    rintro _ ⟨d, rfl⟩
    exact map_avg_span ρ (conj (addKey d)) (closed d) (keys _ (addKey_mem d))
  -- The difference between the two averages is a vector to which the last lemma applies.
  have shrinks := sq_norm_keyed_le conj short hq hp (f := ρ.avg (N.span (lines F)) h - ρ.avg (N.span (quadratic F F)) h)
    (.sub (stays fun d _ ⟨u, e, eq⟩ => ⟨u, u * d + e, funext fun y => by simp [← eq, mul_add, add_assoc]⟩)
      (stays fun d _ hg => (mem_quadratic.1 hg).comp (.id F) d))
    ((ρ.fixed_avg _ h).sub ((ρ.fixed_avg _ h).mono le)) (by rw [map_sub, ρ.avg_avg_of_ge le, ρ.avg_idem, sub_self])
  have length := (ρ.isProjection (N.span (quadratic F F))).sq_norm_sub (ρ.avg (N.span (lines F)) h)
  rw [ρ.avg_avg_of_ge le] at length
  specialize adjoint (ρ.avg (N.span (lines F)) h - ρ.avg (N.span (quadratic F F)) h)
  rw [inner_sub_right, (ρ.isProjection _).inner_self, (ρ.isProjection _).inner_self, ← length, inversion_inv] at adjoint
  generalize ρ.avg (N.span (lines F)) h - ρ.avg (N.span (quadratic F F)) h = d at shrinks length adjoint
  have bound := (sq_inner_le f _).trans (mul_le_mul_of_nonneg_left shrinks (sq_nonneg ‖f‖))
  rw [← adjoint] at bound
  linarith [le_of_sq_le_mul (x := ‖d‖ ^ 2) (y := p * ‖f‖ ^ 2) (by positivity) (by linarith)]

end AESIndependence.InversionColumn
