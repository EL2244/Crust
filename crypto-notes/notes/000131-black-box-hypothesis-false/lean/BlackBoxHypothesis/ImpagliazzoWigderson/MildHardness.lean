import Shared.Cryptography.OneWay.Counting
import Shared.Cryptography.Definitions.Attackers
import Shared.Probability.Concentration.Hoeffding

/-!
# From hardness in the worst case to mild hardness on average

Cut the input of `f` into `d` blocks of `b` bits, write each block as a unit vector of length `2 ^ b`, and extend `f` to a function
that is linear in each of the `d` vectors. For constant `b`, the input is longer only by a constant factor.

Every value of `f` is the sum of the extension over the `2 ^ d` corners of a box, which may be placed anywhere. So a circuit that is
wrong on much less than a `2 ^ (-d)` fraction of the inputs of the extension yields a circuit for `f`.
-/

noncomputable section

namespace BlackBoxHypothesis.ImpagliazzoWigderson

open Complexity Cryptography Finset

variable {d b l s : ℕ}

/-- Every circuit with `s` gates is wrong about `g` on a fraction `δ` of the inputs. -/
def MildlyHard (g : Str l → F2) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ C : Str l → F2, HasCirc C s → δ ≤ (unif (Str l)).pr fun x => C x ≠ g x

variable (place : Fin d × Str b ≃ Fin l) (f : (Fin d → Str b) → F2)

/-- The multilinear extension of `f`. The entry `σ` of the `i`-th vector is the bit of `v` at `place (i, σ)`. -/
def extension (v : Str l) : F2 := ∑ x, f x * ∏ i, v (place (i, x i))

/-- A corner of the box whose edges are the unit vectors for the blocks of `x`. -/
def corner (x : Fin d → Str b) (c : Str d) : Str l :=
  fun t => c (place.symm t).1 * if x (place.symm t).1 = (place.symm t).2 then 1 else 0

/-- The sum of `C` over that box, placed at `r`. -/
def boxSum (C : Str l → F2) (r : Str l) (x : Fin d → Str b) : F2 := ∑ c, C (r + corner place x c)

theorem boxSum_extension (r : Str l) (x : Fin d → Str b) : boxSum place (extension place f) r x = f x := by
  have edge : ∀ u v : F2, ∑ c : F2, (u + c * v) = v := by
    simp only [F2.sum_univ]
    decide
  calc _ = ∑ y, f y * ∏ i, ∑ c : F2, (r (place (i, y i)) + c * if x i = y i then 1 else 0) := by
        simp only [boxSum, extension, corner, Pi.add_apply, Equiv.symm_apply_apply]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [← mul_sum, Fintype.prod_sum]
    _ = ∑ y, f y * if x = y then 1 else 0 := by simp only [edge, Fintype.prod_boole, ← funext_iff]
    _ = f x := by simp

theorem hasCirc_boxSum {C : Str l → F2} (hC : HasCirc C s) (r : Str l) :
    HasCirc (boxSum place C r) (2 ^ d * (s + l * (b + 1) + 1)) := by
  have corners (c : Str d) : HasCirc (fun x => r + corner place x c) (Fintype.card (Fin l) * (len (Str b) + 0 + 1)) :=
    .pi_const fun t =>
      ((hasCirc_eq_const (place.symm t).2).comp_proj (IsProj.apply (δ := fun _ => Str b) (place.symm t).1)).op
        (fun u _ => r t + c (place.symm t).1 * u) ((IsProj.const 0).hasCirc (s := 0))
  exact (HasCirc.sum univ fun c _ => hC.comp (corners c)).mono (by simp)

/-- Each corner of a randomly placed box is uniform, so a circuit with few errors is usually right on all of them. -/
theorem pr_boxSum_ne_le (C : Str l → F2) (x : Fin d → Str b) :
    ((unif (Str l)).pr fun r => boxSum place C r x ≠ f x) ≤
      2 ^ d * (unif (Str l)).pr fun v => C v ≠ extension place f v :=
  calc _ ≤ (unif (Str l)).pr fun r => ∃ c, C (r + corner place x c) ≠ extension place f (r + corner place x c) :=
        Law.pr_mono _ fun r wrong => by
          by_contra! right
          exact wrong ((sum_congr rfl fun c _ => right c).trans (boxSum_extension place f r x))
    _ ≤ Fintype.card (Str d) * (unif (Str l)).pr fun v => C v ≠ extension place f v :=
        Law.pr_exists_le_card_mul_const _ fun c =>
          (pr_unif_comp (law_add_right (corner place x c)) fun v => C v ≠ extension place f v).le
    _ = _ := by simp

/-- If a randomized rule is right on each of `2 ^ n` inputs with probability `3 / 4`, then for some `O(n)` choices of its coins
the majority is right on all of them. -/
theorem exists_majority_eq {X Ω : Type} [Fintype X] {n : ℕ} (μ : Law Ω) (rule : Ω → X → F2) (f : X → F2)
    (few : Fintype.card X ≤ 2 ^ n) (rarely : ∀ x, (μ.pr fun r => rule r x ≠ f x) ≤ 1 / 4) :
    ∃ r : Fin (8 * (n + 1)) → Ω, ∀ x, (majority fun i => rule (r i) x) = f x := by
  have each (x : X) : ((μ.iid (Fin (8 * (n + 1)))).pr fun r => (majority fun i => rule (r i) x) ≠ f x) ≤ 1 / 2 ^ (n + 1) :=
    calc _ ≤ (μ.iid (Fin (8 * (n + 1)))).pr fun r => 2 * #{i | rule (r i) x = f x} ≤ Fintype.card (Fin (8 * (n + 1))) :=
          Law.pr_mono _ fun r => two_mul_card_le_of_majority_ne
      _ ≤ _ := Law.hoeffding_majority (ε := 1 / 4) (fun _ => μ) (fun _ r => rule r x = f x)
          (fun _ => by linarith [(μ.pr_not fun r => rule r x = f x).ge.trans (rarely x)]) (by norm_num)
      _ = 1 / Real.exp 1 ^ (n + 1) := by
          rw [← Real.exp_nat_mul, one_div (Real.exp _), ← Real.exp_neg, Fintype.card_fin]
          congr 1
          push_cast
          ring
      _ ≤ 1 / 2 ^ (n + 1) := by grw [← Real.exp_one_gt_two]
  obtain ⟨r, right⟩ := Law.exists_forall_not _ <| (sum_le_sum fun x _ => each x).trans_lt <| by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast few.trans_lt (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self)
  exact ⟨r, fun x => not_not.1 (right x)⟩

/-- **The extension of a hard function is mildly hard.** -/
theorem mildlyHard_extension {R : ℕ} (votes : 8 * (b * d + 1) ≤ R)
    (hard : ¬HasCirc f (R * (2 ^ d * (s + l * (b + 1) + 1)) + (R + 2) ^ 3)) :
    MildlyHard (extension place f) s (1 / (4 * 2 ^ d)) := by
  intro C hC
  by_contra! few
  obtain ⟨r, right⟩ := exists_majority_eq (n := b * d) (unif (Str l)) (boxSum place C) f (by simp [pow_mul]) fun x =>
    calc _ ≤ 2 ^ d * (1 / (4 * 2 ^ d) : ℝ) := (pr_boxSum_ne_le place f C x).trans (by gcongr)
      _ = 1 / 4 := by field_simp
  exact hard ((hasCirc_majority_of (fun i => hasCirc_boxSum place hC (r i)) (by simpa using votes)).congr
    fun x => (right x).symm)

end BlackBoxHypothesis.ImpagliazzoWigderson
