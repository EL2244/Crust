import TwoWeak.Cascade.Bound
import TwoWeak.Cascade.Example
import TwoWeak.Circuits.Offsets
import TwoWeak.Models.UniformTests
import TwoWeak.Programs.Constructions
import TwoWeak.Tightness.BadBlocks
import TwoWeak.Uniform.ClassicalQueries
import Shared.LinearAlgebra.Estimates

/-!
# The bound without whitening keys is tight

This is the example of Proposition 10.5, with a pseudorandom permutation in place of a uniform one. A member is replaced by the
identity if it maps `0` to a bad block, and the distinguisher accepts if the image of `0` is not bad. The analysis uses only
probabilities that an efficient distinguisher can observe, so pseudorandomness is enough for it.
-/

noncomputable section
namespace TwoWeak
open Cascade Complexity Cryptography Equiv Finset Shared

namespace Tightness

section OneLength
variable {n m : ℕ} (T : Block n → Prop) [DecidablePred T] {ν : Law (Perm (Block n))} {ε δ : ℝ}

/-- Accepts if the image of `0` lies in `T`. -/
def landsIn (f : Block n → Block n) : ℝ := if T (f 0) then 1 else 0

/-- The advantage against the example is at most the share of blocks outside `T`, plus two advantages against `ν`. -/
theorem advantage_keepInside_le {p : Perm (Block n) → ℝ} (range : ∀ π, p π ∈ Set.Icc 0 1) :
    |(ν.map (keepInside T)).ex p - (unif _).ex p| ≤ (unif _).pr (¬T ·) +
      (|(ν.ex fun π => landsIn T π * p π) - (unif (Perm (Block n))).ex fun π => landsIn T π * p π| +
        |(ν.ex fun π => landsIn T π) - (unif (Perm (Block n))).ex fun π => landsIn T π|) := by
  have split (ρ : Law (Perm (Block n))) :
      (ρ.map (keepInside T)).ex p = (ρ.ex fun π => landsIn T π * p π) + (1 - ρ.ex fun π => landsIn T π) * p 1 := by
    rw [← ρ.ex_const 1, ← Law.ex_sub, ← Law.ex_mul_const, ← Law.ex_add]
    exact ρ.ex_congr fun π => by by_cases inside : T (π 0) <;> simp [keepInside, landsIn, inside]
  have uniform : |((unif _).map (keepInside T)).ex p - (unif _).ex p| ≤ (unif _).pr (¬T ·) := by
    rw [← pr_unif_comp (law_perm_apply (0 : Block n)) (¬T ·), Law.ex_map, ← Law.ex_sub, Law.pr_eq]
    refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun π => ?_)
    by_cases inside : T (π 0)
    · simp [keepInside, inside]
    · simpa [keepInside, inside] using abs_sub_le_of_nonneg_of_le (range 1).1 (range 1).2 (range π).1 (range π).2
  refine (abs_sub_le _ (((unif _).map (keepInside T)).ex p) _).trans ((add_comm ..).trans_le (add_le_add uniform ?_))
  have bound (a a' b b' : ℝ) : |a + (1 - b) * p 1 - (a' + (1 - b') * p 1)| ≤ |a - a'| + |b - b'| :=
    calc _ = |a - a' - (b - b') * p 1| := congrArg abs (by ring)
      _ ≤ |a - a'| + |b - b'| * p 1 := (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (range 1).1])
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (range 1).2)
  rw [split, split]
  exact bound ..

/-- The attack of Proposition 10.5, if each probability that it relies on is off by at most `δ`. -/
theorem cascadeBound_le_advantage (pos : 1 ≤ n) (some : 1 ≤ m) (zero : T 0) (range : ε ∈ Set.Icc 0 1) (large : 1 / (2 ^ n - 1) ≤ δ)
    (share : |ε - (unif _).pr (¬T ·)| ≤ δ)
    (pairs : ∀ x, |(ν.pr fun π => T (π 0) ∧ T (π x)) - (unif (Perm (Block n))).pr fun π => T (π 0) ∧ T (π x)| ≤ δ) :
    cascadeBound m ε ≤
      |((power (ν.map (keepInside T)) m).ex fun π => landsIn T π) - (unif (Perm (Block n))).ex fun π => landsIn T π| +
        (4 * m ^ 2 + 4 * m + 1) * δ := by
  have nonneg : 0 ≤ δ := (abs_nonneg _).trans share
  have uniform := pr_unif_comp (law_perm_apply (0 : Block n)) T
  obtain ⟨e, replaced, he⟩ : ∃ e, (ν.pr fun π => ¬T (π 0)) = e ∧ e ∈ Set.Icc 0 1 := ⟨_, rfl, ν.pr_nonneg _, ν.pr_le_one _⟩
  obtain ⟨t, inside, ht⟩ : ∃ t, (unif _).pr T = t ∧ t ∈ Set.Icc 0 1 := ⟨_, rfl, Law.pr_nonneg .., Law.pr_le_one ..⟩
  have single : |1 - e - t| ≤ δ := by simpa only [← replaced, Law.pr_not, sub_sub_cancel, and_self, uniform, inside] using pairs 0
  have double (x : Block n) : (1 - e) ^ 2 - 4 * δ ≤ ν.pr fun π => T (π 0) ∧ T (π x) := by
    have ideal := le_pr_unif_pair pos (univ.filter T) x
    simp only [← pr_unif_apply_mem _ (0 : Block n), mem_filter, mem_univ, true_and, uniform, inside] at ideal
    have square := Real.abs_pow_sub_pow_le_mul (x := 1 - e) (abs_le.2 ⟨by linarith [he.2], by linarith [he.1]⟩)
      ((abs_of_nonneg ht.1).trans_le ht.2) 2
    have small : t / (2 ^ n - 1) ≤ 1 / (2 ^ n - 1) := div_le_div_of_nonneg_right ht.2 (sub_nonneg.2 (one_le_pow₀ one_le_two))
    push_cast at square
    linarith [(abs_le.1 (pairs x)).1, (abs_le.1 square).2]
  have attack := le_pr_cascade_inside zero replaced (by positivity) double m
  have terms : ∑ j ∈ Finset.range m, e ^ j ≤ m := by
    simpa using sum_le_sum (s := Finset.range m) fun j _ => pow_le_one₀ (n := j) he.1 he.2
  have near : |ε - e| ≤ 2 * δ := by
    rw [Law.pr_not, inside] at share
    exact abs_le.2 ⟨by linarith [(abs_le.1 share).1, (abs_le.1 single).1], by linarith [(abs_le.1 share).2, (abs_le.1 single).2]⟩
  have continuous := (abs_cascadeBound_sub_le some range he).trans (mul_le_mul_of_nonneg_left near (by positivity))
  simp only [landsIn, ← Law.pr_eq, uniform, inside]
  linarith [(abs_le.1 continuous).2, (abs_le.1 single).1, mul_le_mul_of_nonneg_left terms nonneg,
    le_abs_self (((power (ν.map (keepInside T)) m).pr fun π => T (π 0)) - t)]

end OneLength

namespace BadBlocks
variable {n m : ℕ → ℕ} {ε : ℕ → ℝ} {sides : Sides} (B : BadBlocks n ε) (F : Family fun κ => Perm (Block (n κ)))

/-- A member that maps `0` to a bad block is replaced by the identity. -/
@[reducible] def avoid : Family fun κ => Perm (Block (n κ)) where
  Key := F.Key
  member κ K := keepInside (B.bad κ · = false) (F.member κ K)

theorem isClassicalTest_landsIn (hn : PolyTime n) : IsClassicalTest n n fun κ => landsIn (B.bad κ · = false) :=
  have bad := B.efficient.call
  ⟨fun _ => [fun _ => false], fun κ answers => answers.all fun y => !B.bad κ y, by polytime, efficient_iff.2 (by polytime),
    fun κ f => if_congr (by simp; rfl) rfl rfl⟩

theorem isEfficientTest_landsIn (hn : PolyTime n) (sides : Sides) :
    IsEfficientTest (ciphers sides n) .nonUniform fun κ π => landsIn (B.bad κ · = false) π :=
  ((B.isClassicalTest_landsIn hn).uniform_ciphers hn sides).nonUniform

variable {F} (strong : F.IsPseudorandom (ciphers sides n) .nonUniform 0)
include strong

theorem avoid_secure (hn : PolyTime n) (p) (test : IsEfficientTest (ciphers sides n) .nonUniform p) :
    (B.avoid F).advantage (ciphers sides n) p ≲ ε := by
  have unitary (κ : ℕ) := hasUnitaryOracles_permutationAccess sides (n κ)
  obtain ⟨δ, small, first⟩ := strong.secure _ ((B.isEfficientTest_landsIn hn sides).mul_nonUniform unitary test)
  obtain ⟨δ', small', second⟩ := strong.secure _ (B.isEfficientTest_landsIn hn sides)
  obtain ⟨_, -, test⟩ := test
  refine ⟨_, small.add small', fun κ => ?_⟩
  simp only [Family.advantage, Access.advantage, permutationAccess_mean, Pi.zero_apply, zero_add] at first second ⊢
  exact (advantage_keepInside_le (ν := law (F.member κ)) _ ((test κ).mem_Icc (unitary κ))).trans
    (add_le_add (by simpa using B.share_le κ) (add_le_add (first κ) (second κ)))

/-- A non-uniform distinguisher can be told the second block at which the family looks least random. -/
theorem exists_pairs_close (hn : PolyTime n) : ∃ δ, Negligible δ ∧ ∀ κ x,
    |((law (F.member κ)).pr fun π => B.bad κ (π 0) = false ∧ B.bad κ (π x) = false) -
      (unif (Perm (Block (n κ)))).pr fun π => B.bad κ (π 0) = false ∧ B.bad κ (π x) = false| ≤ δ κ := by
  let both (κ : ℕ) (x : Block (n κ)) (π : Perm (Block (n κ))) :=
    landsIn (B.bad κ · = false) π * landsIn (B.bad κ · = false) (withOffsets x 0 π)
  choose worst largest using fun κ => Finite.exists_max fun x => (ciphers sides n κ).advantage (law (F.member κ)) (both κ x)
  have test := B.isEfficientTest_landsIn hn sides
  obtain ⟨δ, small, secure⟩ := strong.secure _ <| test.mul_nonUniform (fun κ => hasUnitaryOracles_permutationAccess sides (n κ))
    (test.withOffsets_nonUniform (polyBounded_of_pbound hn.ptime.pbound) worst fun _ => 0)
  refine ⟨δ, small, fun κ x => le_of_eq_of_le ?_ (((largest κ x).trans (secure κ)).trans_eq (zero_add _))⟩
  simp [Access.advantage, permutationAccess_mean, Law.pr_eq, both, landsIn, withOffsets, ← ite_and, and_comm]

theorem avoid_attains (params : Parameters n m ε) : (fun κ => cascadeBound (m κ) (ε κ)) ≲
    ((B.avoid F).product m).advantage (ciphers sides n) fun κ π => landsIn (B.bad κ · = false) π := by
  have hm := polyBounded_of_pbound params.m_polyTime.ptime.pbound
  obtain ⟨δ, small, pairs⟩ := B.exists_pairs_close strong params.blockLength.polyTime
  have tiny := params.blockLength.negligible
  refine .of_eventually_le_add ((small.add (tiny.add tiny)).poly_mul (m := fun κ => 4 * m κ ^ 2 + 4 * m κ + 1) (by fun_prop)) ?_
  filter_upwards [params.blockLength.eventually_ge 1] with κ pos
  have nonneg : 0 ≤ δ κ := (abs_nonneg _).trans (pairs κ 0)
  have block : (0 : ℝ) < 1 / 2 ^ n κ := by positivity
  have two : (2 : ℝ) ≤ 2 ^ n κ := le_self_pow₀ one_le_two (by omega)
  have large : (1 : ℝ) / (2 ^ n κ - 1) ≤ 1 / 2 ^ n κ + 1 / 2 ^ n κ := by
    rw [← add_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [Family.advantage, Access.advantage, permutationAccess_mean, law_prod_ofFn ((B.avoid F).member κ)]
  push_cast
  refine cascadeBound_le_advantage (ν := law (F.member κ)) _ pos (params.m_pos κ) (B.zero κ) ⟨params.ε_nonneg κ, params.ε_le_one κ⟩
    (by linarith) ?_ fun x => (pairs κ x).trans (by linarith)
  simp only [Bool.not_eq_false]
  exact abs_le.2 ⟨by linarith [B.share_le κ], by linarith [B.le_share κ]⟩

end BadBlocks

end Tightness

theorem plain_cascade_is_tight : PlainCascadeIsTight := by
  rintro sides n m ε params digits ⟨π, strong⟩
  obtain ⟨B⟩ := Tightness.nonempty_badBlocks params digits
  have hn := params.blockLength.polyTime
  have efficient := strong.efficient.keep_if hn (c := (B.bad · · = false)) (.eq (efficient_iff.1 B.efficient) (.const false))
  exact ⟨B.avoid π, ⟨efficient, B.avoid_secure strong hn⟩, _, B.isClassicalTest_landsIn hn, B.isEfficientTest_landsIn hn sides,
    B.avoid_attains strong params⟩

end TwoWeak
