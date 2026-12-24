import Shared.Cryptography.Definitions.Attackers
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic
import Shared.Probability.Concentration.Chebyshev

/-!
# Pairwise independent shifts

A key of `2 l + κ` bits gives `2 ^ κ` pairwise independent strings of length `l`. By Chebyshev's inequality they rarely all miss
a set whose density is well above `2 ^ (-κ)`.
-/

noncomputable section

namespace BlackBoxHypothesis.ImpagliazzoWigderson

open Complexity Cryptography Finset

variable {l κ : ℕ}

/-- The product of `v` with the Hankel matrix whose antidiagonals are listed in `a`. -/
def hankel (a : Str (l + κ)) (v : Str κ) : Str l := fun t => ∑ s : Fin κ, a ⟨t + s, by omega⟩ * v s

/-- The equations can be solved one after another, since each involves an entry of `a` that the earlier ones do not. -/
theorem hankel_surjective {v : Str κ} (hv : v ≠ 0) : Function.Surjective fun a : Str (l + κ) => hankel a v := by
  obtain ⟨last, nonzero, greatest⟩ := exists_max_image {s | v s ≠ 0} id (by simpa [Finset.Nonempty, funext_iff] using hv)
  simp only [mem_filter, mem_univ, true_and, id] at nonzero greatest
  have solve (y : ℕ → F2) (n : ℕ) : ∃ a : ℕ → F2, ∀ t < n, ∑ s : Fin κ, a (t + s) * v s = y t := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a, solved⟩ := ih
      refine ⟨fun i => a i + if i = n + last then y n - ∑ s : Fin κ, a (n + s) * v s else 0, fun t ht => ?_⟩
      simp only [add_mul, sum_add_distrib]
      rw [sum_eq_single (f := fun s : Fin κ => (if t + s = n + last then _ else 0) * v s) last ?_ (by simp)]
      · obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 ht
        · simp [solved t lt, lt.ne]
        · rw [ite_eq_left rfl, F2.eq_one_of_ne_zero nonzero, mul_one, add_sub_cancel]
      · intro s _ ne
        by_cases zero : v s = 0
        · rw [zero, mul_zero]
        · have before : s.val < last := lt_of_le_of_ne (greatest s zero) (Fin.val_injective.ne ne)
          rw [ite_eq_right (by omega), zero_mul]
  intro y
  obtain ⟨a, solved⟩ := solve (fun t => if h : t < l then y ⟨t, h⟩ else 0) l
  exact ⟨fun i => a i, funext fun t => (solved t t.2).trans (dite_eq_left t.2)⟩

/-- The key of an affine map. -/
abbrev ShiftKey (l κ : ℕ) : Type := Str (l + κ) × Str l

/-- The `j`-th shift. -/
def shiftOf (key : ShiftKey l κ) (j : Str κ) : Str l := hankel key.1 j + key.2

/-- Each shift is uniform. -/
theorem ex_shiftOf (j : Str κ) (φ : Str l → ℝ) :
    ((unif (ShiftKey l κ)).ex fun key => φ (shiftOf key j)) = (unif (Str l)).ex φ := by
  simp only [ex_unif_pair, shiftOf, ex_unif_comp (law_add_left _) φ, Law.ex_const]

/-- Two shifts are independent. -/
theorem ex_shiftOf_mul {j j' : Str κ} (ne : j ≠ j') (φ ψ : Str l → ℝ) :
    ((unif (ShiftKey l κ)).ex fun key => φ (shiftOf key j) * ψ (shiftOf key j')) =
      (unif (Str l)).ex φ * (unif (Str l)).ex ψ := by
  have uniform : (law fun a : Str (l + κ) => hankel a (j' - j)) = unif (Str l) :=
    law_of_surjective (.mk' (fun a => hankel a (j' - j)) fun a a' => funext fun t => by
      simp only [hankel, Pi.add_apply, add_mul, sum_add_distrib]) (hankel_surjective (sub_ne_zero.2 ne.symm))
  have difference (key : ShiftKey l κ) : shiftOf key j' = shiftOf key j + hankel key.1 (j' - j) := funext fun t => by
    simp only [shiftOf, hankel, Pi.add_apply, Pi.sub_apply, mul_sub, sum_sub_distrib]
    ring
  calc _ = (unif (Str (l + κ))).ex fun a => (unif (Str l)).ex fun x => φ x * ψ (x + hankel a (j' - j)) := by
        simp only [difference, ex_unif_pair]
        exact Law.ex_congr _ fun a => ex_unif_comp (law_add_left (hankel a j)) fun x => φ x * ψ (x + hankel a (j' - j))
    _ = (unif (Str l)).ex fun x => φ x * (unif (Str l)).ex ψ := by
        rw [Law.ex_comm]
        refine Law.ex_congr _ fun x => ?_
        rw [Law.ex_const_mul, ex_unif_comp uniform fun y => ψ (x + y), ex_unif_comp (law_add_left x) ψ]
    _ = _ := Law.ex_mul_const ..

/-- Uncorrelated trials, with `m` successes on average, all fail with probability `O(1 / m)`. -/
theorem ex_prod_one_sub_le {Ω J : Type} [Fintype J] (μ : Law Ω) {w : J → Ω → ℝ} (range : ∀ j ω, 0 ≤ w j ω ∧ w j ω ≤ 1)
    (uncorrelated : ∀ j j', j ≠ j' → (μ.ex fun ω => w j ω * w j' ω) = μ.ex (w j) * μ.ex (w j')) {m : ℝ} (pos : 0 < m)
    (mean : ∑ j, μ.ex (w j) = m) : (μ.ex fun ω => ∏ j, (1 - w j ω)) ≤ 6 / m := by
  have variance : (μ.variance fun ω => ∑ j, w j ω) ≤ m := by
    rw [μ.variance_sum_of_uncorrelated univ w fun j _ j' _ => uncorrelated j j', ← mean]
    exact sum_le_sum fun j _ => μ.variance_le_ex _ (range j)
  have few := μ.chebyshev_lower (fun ω => ∑ j, w j ω) (half_pos pos)
  rw [Law.ex_sum, mean] at few
  have nonneg (ω : Ω) : 0 ≤ ∑ j, w j ω := sum_nonneg fun j _ => (range j ω).1
  have small (ω : Ω) : ∏ j, (1 - w j ω) ≤ (1 + ∑ j, w j ω)⁻¹ :=
    (Real.prod_one_sub_le_exp_neg_sum univ fun j _ => (range j ω).2).trans (Real.exp_neg_le_inv_one_add (by linarith [nonneg ω]))
  calc _ ≤ (m / 2)⁻¹ + μ.pr fun ω => ∑ j, w j ω ≤ m - m / 2 :=
        μ.ex_le_add_pr (by positivity) (fun ω => (small ω).trans (inv_le_one_of_one_le₀ (by linarith [nonneg ω])))
          fun ω many => (small ω).trans (inv_anti₀ (half_pos pos) (by linarith [not_le.1 many]))
    _ ≤ (m / 2)⁻¹ + m / (m / 2) ^ 2 := add_le_add le_rfl (few.trans (by gcongr))
    _ = 6 / m := by field_simp; norm_num

/-- **Shifted strings rarely all miss a dense set**, whatever the strings were. -/
theorem ex_miss_le {w : Str l → ℝ} (range : ∀ x, 0 ≤ w x ∧ w x ≤ 1) {δ : ℝ} (pos : 0 < δ) (dense : δ ≤ (unif (Str l)).ex w)
    (y : Str κ → Str l) : ((unif (ShiftKey l κ)).ex fun key => ∏ j, (1 - w (y j + shiftOf key j))) ≤ 6 / (2 ^ κ * δ) := by
  have moved (j : Str κ) := ex_unif_comp (law_add_left (y j)) w
  have each (j : Str κ) := ex_shiftOf j fun x => w (y j + x)
  have density_pos := pos.trans_le dense
  refine (ex_prod_one_sub_le _ (w := fun j key => w (y j + shiftOf key j)) (m := 2 ^ κ * (unif (Str l)).ex w)
    (fun _ _ => range _) (fun j j' ne => ?_) (by positivity) ?_).trans (by gcongr)
  · rw [each, each]
    exact ex_shiftOf_mul ne (fun x => w (y j + x)) fun x => w (y j' + x)
  · simp [each, moved]

end BlackBoxHypothesis.ImpagliazzoWigderson
