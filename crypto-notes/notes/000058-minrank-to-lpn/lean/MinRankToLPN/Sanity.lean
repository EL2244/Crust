import MinRankToLPN.Binary
import MinRankToLPN.Definitions.Merger
import MinRankToLPN.Sanity.Noiseless
import PlainMinRank.Equivalences
import Shared.Algebra.Fields.Defs
import Shared.Probability.Concentration.Binomial
import Shared.LinearAlgebra.GrowthTactic
import Shared.Complexity.Math.F2

/-!
# Checks on the statements, and the smallest example

The checks on the hypothesis are in `PlainMinRank.Sanity`, and `Sanity/Noiseless` shows that the conclusions fail without noise.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Filter Matrix

/-- There is a field of every degree. -/
theorem exists_binaryField {f : ℕ} (pos : f ≠ 0) : ∃ K : BinaryField, K.degree = f :=
  ⟨⟨GaloisField 2 f, _, (Module.finBasis F2 _).equivFun⟩, GaloisField.finrank 2 pos⟩

/-- The conclusion is not a matter of statistics: an attacker with unlimited time does tell LPN from uniform, by trying every secret. -/
theorem lpn_is_far_from_uniform {η : ℝ} (pos : 0 ≤ η) (lt : η < 1 / 2) :
    ∀ᶠ k : ℕ in atTop, ¬Close (99 / 100) (lpn k (k ^ 2) η).sample (unif _) := by
  obtain ⟨δ, hδ, e⟩ : ∃ δ > 0, η + δ = 1 / 2 - δ := ⟨(1 / 2 - η) / 2, by linarith, by ring⟩
  have small : ∀ᶠ k : ℕ in atTop, 2 ^ k * Real.exp (-(2 * (k ^ 2 : ℕ) * δ ^ 2)) < 1 / 200 := by growth
  refine small.mono fun k small close => ?_
  generalize k ^ 2 = D at *
  let decodes (p : Matrix (Fin D) (Fin k) F2 × Str D) := ∃ s, (hammingNorm (p.1 *ᵥ s + p.2) : ℝ) ≤ D * (η + δ)
  have real : (lpn k D η).sample.pr (¬decodes ·) ≤ Real.exp (-(2 * D * δ ^ 2)) := by
    simp only [NoisyEquations.sample, NoisyEquations.planted, lpn, Law.pr_map, Law.pr_bind]
    refine Law.ex_le_const _ fun A => Law.ex_le_const _ fun s => le_trans ?_ (hoeffding_binomial_upper pos (by linarith) D hδ.le)
    rw [← bernoulli_fin_hammingNorm pos (by linarith)]
    exact Law.pr_mono _ fun e far => (not_le.1 fun h => far ⟨s, by rwa [add_add_cancel_left]⟩).le
  have ideal : (unif _).pr decodes ≤ 2 ^ k * Real.exp (-(2 * D * δ ^ 2)) := by
    refine (Law.pr_exists_le_card_mul_const (p := Real.exp (-(2 * D * δ ^ 2))) _ fun s => ?_).trans (by simp)
    rw [pr_unif_prod, e]
    refine Law.ex_le_const _ fun A => le_of_eq_of_le ?_ (hoeffding_binomial_lower (p := 1 / 2) (by norm_num) (by norm_num) D hδ.le)
    rw [← bernoulli_fin_hammingNorm (by norm_num) (by norm_num), bernoulli_half]
    exact pr_unif_comp (law_add_left (A *ᵥ s)) fun y => (hammingNorm y : ℝ) ≤ D * (1 / 2 - δ)
  rw [Law.pr_not] at real
  linarith [(abs_le.1 (close decodes)).2,
    le_mul_of_one_le_left (Real.exp_pos (-(2 * D * δ ^ 2))).le (one_le_pow₀ (n := k) (one_le_two (α := ℝ)))]
where
  bernoulli_fin_hammingNorm {D : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : ℕ → Prop) :
      ((bernoulliBits (Fin D) p).pr fun e => E (hammingNorm e)) = (binomial D p).pr E := by
    rw [pr_bernoulli_hammingNorm h0 h1, Fintype.card_fin]

/-- With `π = 1` every right-hand side is replaced, and the instance is uniform. -/
theorem fieldLPN_one (K : Type) [Field K] [Finite K] (k D : ℕ) : fieldLPN K k D 1 = unif _ := Law.ext' fun ψ => by
  simp [fieldLPN, Law.iid, ex_unif_pair]

/-- There are constants for the primitives, also with room for a planted solution of rank above one. -/
theorem exists_constants : ∃ κ : Constants, 0 < κ.μ - 1 - 2 * κ.γ := ⟨⟨1, 1, 2, 1.5, 0.1, by norm_num⟩, by norm_num⟩

/-- If MinRank is hard, then both premises of Theorem 8.1 hold at every polynomial hardness, whatever its constants `B` and `C` are. -/
theorem MinRankIsHard.premises {𝒞 : Circuits} (hard : MinRankIsHard 𝒞 .polynomial) : ∃ κ, ∀ B > 0, ∀ C j : ℕ, ∀ᶠ k : ℕ in atTop,
    Nat.log 2 (k ^ j) ^ C ≤ k ∧
      𝒞.HasPrimitives κ B (Nat.log 2 k) (k ^ C * (k ^ j) ^ 4) (1 / (k ^ C * (k ^ j) ^ 4 : ℕ)) := by
  have region : RegionIsHard 𝒞 .polynomial := hard.elim (fun ⟨x, y, few, h⟩ => one_point_gives_region 𝒞 _ x y few h) id
  refine region.primitives.imp fun κ primitives B hB C j => ?_
  filter_upwards [primitives B hB (C + j * 4), eventually_exists_log (2 * C) j] with k h ⟨l, hl, above, below⟩
  refine ⟨le_trans (Nat.pow_le_pow_left ?_ C) ((pow_mul l 2 C).ge.trans below), by rwa [← pow_mul, ← pow_add]⟩
  refine (Nat.log_mono_right ((Nat.pow_le_pow_left above j).trans (pow_mul 2 l j).ge)).trans ?_
  rw [Nat.log_pow one_lt_two, pow_two]
  exact Nat.mul_le_mul_left l hl

/-- **Two products become one** (equation (2.2)). -/
theorem winograd : ∀ a b c d : F2, a * b + c * d = (a + d) * (b + c) + a * c + b * d := by decide

/-- This cuts the fraction of wrong equations from 3/8 to 1/4. -/
theorem winograd_rates : ((unif (F2 × F2 × F2 × F2)).pr fun (a, b, c, d) => a * b + c * d = 1) = 3 / 8 ∧
    ((unif (F2 × F2 × F2 × F2)).pr fun (a, b, c, d) => (a + d) * (b + c) = 1) = 1 / 4 := by
  simp only [Law.pr_eq, ex_unif_pair, ex_unif_F2]
  simp +decide only [ite_true, ite_false]
  norm_num

/-- **Equation (2.1).** With uniform constants `c`, the right-hand side of the merging identity is almost always zero. -/
theorem merged_noise_is_sparse {g H : ℕ} (x : Fin H → Str g) :
    ((unif (Str g)).pr fun c => ∑ h, ∏ u, (c u + x h u) ≠ 0) ≤ H / 2 ^ g := by
  have one (h : Fin H) : ((unif (Str g)).pr fun c => c = x h + 1) ≤ 1 / 2 ^ g := (mass_unif (x h + 1)).trans_le (by simp)
  refine ((Law.pr_mono _ fun c ne => ?_).trans (Law.pr_exists_le_card_mul_const _ one)).trans (by simp [div_eq_mul_inv])
  contrapose! ne
  refine Finset.sum_eq_zero fun h _ => ?_
  obtain ⟨u, hu⟩ := Function.ne_iff.1 (ne h)
  exact Finset.prod_eq_zero (Finset.mem_univ u) ((by decide : ∀ a b : F2, a ≠ b + 1 → a + b = 0) _ _ hu)

section
open Finset
variable {B S : Type} [Fintype B] [Fintype S] {g r D pads : ℕ}

/-- If no product is left, then later pads must cancel each noisy cell, wherever it is spread. -/
theorem Merger.cancels (M : Merger (g + 1) (r + 1) B S D pads 0) (j : Fin pads) (a : Fin (g + 1) → B) (ℓ : S) (ω : Fin D) :
    M.spread j ω (a, some ℓ) = ∑ j', ∑ c, (M.cross j' c fun u => some (j, 0, a u, ℓ)) * M.spread j' ω c := by
  classical
  let α (u : Fin (g + 1)) (e : Entry pads (r + 1) B S) : F2 := if e = some (j, 0, a u, ℓ) then 1 else 0
  have picks (w : Fin (g + 1) → Entry pads (r + 1) B S) : ∏ u, α u (w u) = if w = fun u => some (j, 0, a u, ℓ) then 1 else 0 := by
    simp [α, Fintype.prod_boole, funext_iff]
  have noise (j' c) : padNoise α j' c = if c = (a, some ℓ) then if j' = j then 1 else 0 else 0 := by
    obtain ⟨a', _ | ℓ'⟩ := c
    · simp [padNoise]
    by_cases hj : j' = j <;> by_cases ha : ∀ u, a' u = a u <;> by_cases hℓ : ℓ' = ℓ <;>
      simp [padNoise, picks, funext_iff, forall_and, filter_eq', hj, ha, hℓ]
  have identity := M.identity F2 α ω
  simp only [noise, picks, smul_add, sum_add_distrib] at identity
  exact CharTwo.add_eq_zero.1 (by simpa [mul_comm] using identity)

/-- Merging is not free: the noise cannot be removed altogether, unless every position is made an unknown. -/
theorem Merger.some_product_is_left (M : Merger (g + 1) (r + 1) B S D pads 0) : D ≤ pads * Fintype.card B ^ (g + 1) := by
  classical
  obtain ⟨t, covers⟩ := M.covers
  let column (j c) : Str D := fun ω => M.spread j ω c
  let V := Submodule.span F2 (Set.range fun p : Fin pads × (Fin (g + 1) → B) => column p.1 (p.2, none))
  have all (j c) : column j c ∈ V := by
    induction h : pads - j.val using Nat.strong_induction_on generalizing j c with | _ n later
    obtain ⟨a, _ | ℓ⟩ := c
    · exact Submodule.subset_span ⟨(j, a), rfl⟩
    rw [show column j (a, some ℓ) = ∑ j', ∑ c, (M.cross j' c fun u => some (j, 0, a u, ℓ)) • column j' c from
      funext fun ω => by simpa [column, Finset.sum_apply] using M.cancels j a ℓ ω]
    refine V.sum_mem fun j' _ => V.sum_mem fun c _ => ?_
    by_cases zero : (M.cross j' c fun u => some (j, 0, a u, ℓ)) = 0
    · rw [zero, zero_smul]
      exact V.zero_mem
    · have : j < j' := M.earlier j' c _ zero 0 _ rfl
      exact V.smul_mem _ (later _ (by omega) j' c rfl)
  have top : V = ⊤ := eq_top_iff.2 fun v _ => by
    rw [← Matrix.one_mulVec v, ← covers, Matrix.sum_mulVec]
    refine V.sum_mem fun j _ => ?_
    rw [← Matrix.mulVec_mulVec, show M.spread j *ᵥ (t j *ᵥ v) = ∑ c, (t j *ᵥ v) c • column j c from
      funext fun ω => (sum_congr rfl fun c _ => mul_comm _ _).trans (Finset.sum_apply ω univ fun c => (t j *ᵥ v) c • column j c).symm]
    exact V.sum_mem fun c _ => V.smul_mem _ (all j c)
  have dimension : Module.finrank F2 V ≤ Fintype.card (Fin pads × (Fin (g + 1) → B)) := finrank_range_le_card _
  rw [top, finrank_top] at dimension
  simpa using dimension

/-- So at the sizes of `ProductsMerge`, from `b = 2` on, some product has to be left. -/
theorem not_canMerge_zero {e a b : ℕ} (ha : 0 < a) (hb : 2 ≤ b) : ¬CanMerge (g + 1) e a ((g + 1) * b) 0 := by
  rintro ⟨pads, F, merge⟩
  obtain ⟨n, merge⟩ := eventually_atTop.1 merge
  have large : n + pads < 2 ^ (n + pads) := Nat.lt_two_pow_self
  have merge := merge _ (by omega) ⟨n + pads, rfl⟩
  generalize 2 ^ (n + pads) = q at large merge
  obtain ⟨r, hr⟩ : ∃ r, q ^ e = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.pow_pos (by omega))).symm⟩
  rw [hr] at merge
  obtain ⟨M⟩ := merge
  refine M.some_product_is_left.not_gt ?_
  rw [Fintype.card_fin, ← pow_mul]
  calc _ < q * q ^ (a * (g + 1)) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ ≤ _ := (pow_succ' ..).ge.trans (Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.mul_le_mul_left (a * (g + 1)) hb, Nat.mul_pos ha g.succ_pos]))

end

/-- The figures of Section 6 follow from the constants of Section 8.2. For `k²` equations and a noise rate of 1%, these are `C₂ = 123`
and `π = 0.02`. -/
theorem factors_for_one_percent :
    IsLeast {g : ℕ | 3 ≤ g ∧ 2 ^ 49 * 123 ^ 6 * (g : ℝ) ^ 4 * Real.log g ≤ 0.02 * 2 ^ g} 127 ∧ 6 * 10 ^ 10 < 2 ^ 15 * 123 ^ 2 * 127 := by
  have log (j : ℕ) : Real.log (2 ^ j) = j * Real.log 2 := Real.log_pow 2 j
  refine ⟨⟨⟨by norm_num, ?_⟩, fun g ⟨three, h⟩ => not_lt.1 fun small => h.not_gt ?_⟩, by norm_num⟩
  · have := Real.log_le_log (x := (127 : ℕ)) (y := 2 ^ 7) (by norm_num) (by norm_num)
    rw [log] at this
    refine (mul_le_mul_of_nonneg_left (c := 4.86) (by push_cast at this ⊢; linarith [Real.log_two_lt_d9]) (by positivity)).trans ?_
    norm_num
  · have := Real.log_le_log (x := 2 ^ Nat.log 2 g) (y := g) (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    rw [log] at this
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (show 0.69 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)).trans this) (by positivity))
    interval_cases g <;> norm_num

/-- At every noise rate and for every number of equations, `g ^ G` is above `2 ^ 10 ^ 11`. -/
theorem sizes_are_enormous {b g : ℕ} {π : ℝ} (hb : 1 ≤ b) (three : 3 ≤ g) (lt : π < 1)
    (h : 2 ^ 49 * (41 * (b + 1)) ^ 6 * (g : ℝ) ^ 4 * Real.log g ≤ π * 2 ^ g) :
    10 ^ 11 < Nat.log 2 (g ^ (2 ^ 15 * (41 * (b + 1)) ^ 2 * g)) := by
  have g3 : (3 : ℝ) ≤ g := by exact_mod_cast three
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have log : 1 ≤ Real.log g := (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans g3)
  have large : 87 ≤ g := (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).1 <| calc
    (2 : ℝ) ^ 87 ≤ 2 ^ 49 * (41 * (1 + 1)) ^ 6 * 1 ^ 4 * 1 := by norm_num
    _ ≤ _ := by gcongr; linarith
    _ ≤ π * 2 ^ g := h
    _ ≤ _ := mul_le_of_le_one_left (by positivity) lt.le
  have many : 10 ^ 11 < 6 * (2 ^ 15 * (41 * (b + 1)) ^ 2 * g) :=
    lt_of_lt_of_le (by norm_num) (show 6 * (2 ^ 15 * (41 * (1 + 1)) ^ 2 * 87) ≤ _ by gcongr)
  exact many.trans_le (Nat.le_log_of_pow_le one_lt_two ((pow_mul ..).trans_le (Nat.pow_le_pow_left (by omega) _)))

end MinRankToLPN
