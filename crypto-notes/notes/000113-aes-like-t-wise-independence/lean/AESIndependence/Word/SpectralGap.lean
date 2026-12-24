import AESIndependence.Rounds.Keyed
import Shared.Probability.Uniform

/-!
# The spectral gap of an S-box

The statements define the gap by a random walk. Here we show that it is the paper's `1 - λ²`: of whatever the even
permutations average to zero, the two keys around the S-box remove at least that share of the squared length.
-/

noncomputable section
namespace AESIndependence
open Equiv Finset
open OrthRep (onFunctions)
open Subgroup (normalizer)
open scoped RealInnerProductSpace

variable {W E : Type} [AddCommGroup W] [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Perm W} {γ : ℝ}

/-- The mean squared change of a vector in one step of the walk is twice what the keys remove. -/
theorem Word.ex_keyStep (ρ : OrthRep (Perm W) E) (S : Perm W) (f : E) :
    ((keyStep S).ex fun h => ‖ρ h⁻¹ f - f‖ ^ 2 / 2) = ‖f‖ ^ 2 - ‖ρ.keyed [S] f‖ ^ 2 := by
  have change (h : Perm W) : ‖ρ h⁻¹ f - f‖ ^ 2 / 2 = ‖f‖ ^ 2 - ⟪f, ρ h f⟫ := by
    rw [norm_sub_sq_real, ρ.norm_map, ρ.inner_map_right]; ring
  rw [Law.ex_congr _ change, Law.ex_sub, Law.ex_const, ← real_inner_self_eq_norm_sq (ρ.keyed _ _), ρ.inner_keyed,
    ρ.keyed_single, ρ.keyed_single, ρ.avg_idem, keyStep, ex_law, ex_unif]
  simp only [ρ.avg_translations, map_smul, ← smul_sum, real_inner_smul_right]
  simp only [map_sum, inner_sum, Fintype.sum_prod_type, ρ.mul_apply, Fintype.card_prod, Nat.cast_mul]
  ring

variable [DecidableEq W]

/-- Of what the even permutations average to zero, the keys around `S` remove at least the share `γ`. -/
def HasGap (S : Perm W) (γ : ℝ) : Prop :=
  ∀ f, γ * (‖f‖ ^ 2 - ‖(onFunctions (Perm W) (Perm W)).avg (alternatingGroup W) f‖ ^ 2) ≤
    ‖f‖ ^ 2 - ‖(onFunctions (Perm W) (Perm W)).keyed [S] f‖ ^ 2

theorem HasGap.mono {γ' : ℝ} (h : HasGap S γ) (le : γ' ≤ γ) : HasGap S γ' := fun f =>
  (mul_le_mul_of_nonneg_right le (sub_nonneg.2 ((OrthRep.isProjection _ _).sq_norm_le f))).trans (h f)

/-- **Proposition 11.5(b).** Affine maps before and after the S-box make no difference. -/
theorem HasGap.affine (h : HasGap S γ) {L L' : Perm W} (hL : L ∈ normalizer (translations W))
    (hL' : L' ∈ normalizer (translations W)) : HasGap (L * S * L') γ := fun f => by
  simpa only [OrthRep.keyed_mul_right _ hL', OrthRep.keyed_mul_left _ hL, OrthRep.norm_map,
    OrthRep.avg_map_comm _ (normalizes_alternating L')] using h (onFunctions (Perm W) (Perm W) L' f)

namespace Word

/-- The amount by which `φ` satisfies the inequality in the definition of the gap. -/
def margin (S : Perm W) (γ : ℝ) (φ : Perm W → ℝ) : ℝ :=
  ((unif (alternatingGroup W)).ex fun g => (keyStep S).ex fun h => (φ (h * g) - φ g) ^ 2 / 2) -
    γ * (unif (alternatingGroup W)).variance fun g => φ g

theorem sum_margin (f : EuclideanSpace ℝ (Perm W)) : ∑ x, margin S γ (fun g => f (g * x)) =
    ‖f‖ ^ 2 - ‖(onFunctions (Perm W) (Perm W)).keyed [S] f‖ ^ 2 -
      γ * (‖f‖ ^ 2 - ‖(onFunctions (Perm W) (Perm W)).avg (alternatingGroup W) f‖ ^ 2) := by
  have change (h g : Perm W) : ∑ x, (f (h * g * x) - f (g * x)) ^ 2 / 2 =
      ‖onFunctions (Perm W) (Perm W) h⁻¹ f - f‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => by simp [mul_assoc]
  have length (g : Perm W) : ∑ x, f (g * x) ^ 2 = ‖f‖ ^ 2 :=
    (Equiv.sum_comp (Equiv.mulLeft g) fun x => f x ^ 2).trans (EuclideanSpace.real_norm_sq_eq f).symm
  have mean (x : Perm W) : ((unif (alternatingGroup W)).ex fun g => f (g * x)) =
      (onFunctions (Perm W) (Perm W)).avg (alternatingGroup W) f x := by
    rw [ex_unif, OrthRep.avg_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, inv_mul_eq_div]
    exact congrArg (· / _) (Fintype.sum_equiv (Equiv.inv _) _ _ fun g => by simp)
  simp only [margin, Law.variance_eq, sum_sub_distrib, ← mul_sum, ← Law.ex_sum, change, length, mean, ex_keyStep,
    Law.ex_const, ← EuclideanSpace.real_norm_sq_eq]

/-- The indicator of a subgroup is fixed by that subgroup and by nothing else. -/
theorem exists_not_fixed {G : Type} [Group G] [Fintype G] {U K : Subgroup G} (h : ¬U ≤ K) :
    ∃ f, (onFunctions G G).Fixed K f ∧ 0 < ‖f‖ ^ 2 - ‖(onFunctions G G).avg U f‖ ^ 2 := by
  classical
  refine ⟨.toLp 2 fun x => if x ∈ K then 1 else 0,
    fun g hg => PiLp.ext fun x => by simp [K.mul_mem_cancel_left (K.inv_mem hg)], ?_⟩
  rw [← (OrthRep.isProjection _ U).sq_norm_sub]
  refine pow_pos (norm_pos_iff.2 fun zero => h fun g hg => ?_) 2
  simpa using congrArg (· 1) ((OrthRep.avg_eq_self_iff _).1 (sub_eq_zero.1 zero).symm g hg)

end Word

open Word

variable (even : translations W ≤ alternatingGroup W)
include even

theorem hasGap_iff_margin : HasGap S γ ↔ ∀ φ, 0 ≤ margin S γ φ := by
  classical
  refine ⟨fun h φ => ?_, fun h f => sub_nonneg.1 (sum_margin f ▸ sum_nonneg fun _ _ => h _)⟩
  -- Extend `φ` by zero to the odd permutations. The walk stays among the even ones.
  let f : EuclideanSpace ℝ (Perm W) := .toLp 2 fun x => if x ∈ alternatingGroup W then φ x else 0
  have key (u : W) : Perm.sign (addKey u) = 1 := Perm.mem_alternatingGroup.1 (even (addKey_mem u))
  have sign (g : alternatingGroup W) : Perm.sign g.1 = 1 := Perm.mem_alternatingGroup.1 g.2
  have each (x : Perm W) :
      margin S γ (fun g => f (g * x)) = (if x ∈ alternatingGroup W then 1 else 0) * margin S γ φ := by
    by_cases hx : Perm.sign x = 1
    · have shift (ψ : Perm W → ℝ) : ((unif (alternatingGroup W)).ex fun g => ψ g) =
          (unif (alternatingGroup W)).ex fun g => ψ (g * x) := by
        rw [ex_unif, ex_unif,
          ← Equiv.sum_comp (Equiv.mulRight (⟨x, Perm.mem_alternatingGroup.2 hx⟩ : alternatingGroup W))]
        rfl
      rw [margin.eq_1 S γ φ, Law.variance_eq, shift φ, shift (φ · ^ 2),
        shift fun g => (keyStep S).ex fun h => (φ (h * g) - φ g) ^ 2 / 2]
      simp [margin, Law.variance_eq, keyStep, f, Perm.mem_alternatingGroup, key, sign, hx, mul_assoc]
    · simp [margin, Law.variance_eq, keyStep, f, Perm.mem_alternatingGroup, key, sign, hx]
  have total := sub_nonneg.2 (h f)
  rw [← sum_margin, sum_congr rfl fun x _ => each x, ← sum_mul, sum_boole] at total
  exact nonneg_of_mul_nonneg_right total (Nat.cast_pos.2 (card_pos.2 ⟨1, by simp⟩))

variable [Nontrivial W]

theorem HasGap.le_one (h : HasGap S γ) : γ ≤ 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  obtain ⟨f, -, moved⟩ := exists_not_fixed (U := alternatingGroup W) (K := ⊥) fun le =>
    hu (by simpa using congrArg (· 0) (Subgroup.mem_bot.1 (le (even (addKey_mem u)))))
  rw [← (OrthRep.isProjection _ _).sq_norm_sub] at moved
  have := (h (f - (onFunctions (Perm W) (Perm W)).avg (alternatingGroup W) f)).trans (sub_le_self _ (sq_nonneg _))
  exact le_of_mul_le_mul_right (by simpa using this) moved

/-- **Definition 7.4**, in its two forms. -/
theorem le_spectralGap_iff : γ ≤ spectralGap S ↔ HasGap S γ := by
  have zero : HasGap S 0 := fun f => by
    rw [zero_mul, sub_nonneg]; exact pow_le_pow_left₀ (norm_nonneg _) (OrthRep.norm_keyed_le _ _ f) 2
  rw [show spectralGap S = sSup {γ | HasGap S γ} by simp only [hasGap_iff_margin even, margin, sub_nonneg, spectralGap]]
  refine ⟨HasGap.mono fun f => ?_, fun h => le_csSup ⟨1, fun _ => HasGap.le_one even⟩ h⟩
  obtain fixed | moved := (sub_nonneg.2 (((onFunctions (Perm W) (Perm W)).isProjection
    (alternatingGroup W)).sq_norm_le f)).eq_or_lt
  · simpa only [← fixed, mul_zero] using zero f
  · exact (le_div_iff₀ moved).1 (csSup_le ⟨0, zero⟩ fun γ h => (le_div_iff₀ moved).2 (h f))

theorem hasGap_spectralGap (S : Perm W) : HasGap S (spectralGap S) := (le_spectralGap_iff even).1 le_rfl

theorem spectralGap_le_one (S : Perm W) : spectralGap S ≤ 1 := (hasGap_spectralGap even S).le_one even

/-- The gap bounds the keys around `S` in every representation. -/
theorem damps_of_spectralGap (S : Perm W) (ρ : OrthRep (Perm W) E) :
    Damps (ρ.keyed [S]) (ρ.avg (alternatingGroup W)) √(1 - spectralGap S) :=
  ρ.embedsIn_regular.transfer (fun _ hφ => hφ.keyed [S]) (fun _ hφ => hφ.avg (alternatingGroup W)) fun f => by
    rw [Real.sq_sqrt (sub_nonneg.2 (spectralGap_le_one even S))]
    linarith [hasGap_spectralGap even S f]

end AESIndependence
