import CoinFlipping.Teams.Basic
import Shared.Probability.Concentration.Chebyshev

/-!
# Martingale differences on the cube

Reveal the variables from the last to the first. The change in the conditional mean of `g` when `x i` is revealed is
`increment i g`, the paper's `xᵢ gᵢ`. This file has the facts about it that open the proof of Lemma 8.7.
-/

noncomputable section

namespace CoinFlipping.Step

open Cube Finset

variable {n : ℕ}

local notation "Ω" => Fin n → Bool
local notation "𝔼" => Law.ex (unif (Fin n → Bool))

/-- The sets whose least element is `i`. -/
def startingAt (i : Fin n) : Finset (Finset (Fin n)) := {S | i ∈ S ∧ ∀ j ∈ S, i ≤ j}

/-- The martingale difference of `g` at coordinate `i`. -/
def increment (i : Fin n) (g : Ω → ℝ) : Ω → ℝ := part (startingAt i) g

/-- The point `x`, with its coordinates up to `i` replaced by those of `u`. -/
def splice (i : Fin n) (u x : Ω) : Ω := (Set.Iic i).piecewise u x

variable {i : Fin n} {S : Finset (Fin n)}

theorem mem_startingAt : S ∈ startingAt i ↔ i ∈ S ∧ ∀ j ∈ S, i ≤ j := by simp [startingAt]

theorem sum_sum_startingAt (c : Finset (Fin n) → ℝ) : ∑ i, ∑ S ∈ startingAt i, c S = ∑ S, c S - c ∅ := by
  rw [← sum_erase_eq_sub (mem_univ ∅), ← sum_biUnion]
  · refine sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
    simp only [mem_biUnion, mem_univ, true_and, mem_startingAt, mem_erase, and_true, ← nonempty_iff_ne_empty]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.1⟩, fun h => S.exists_min_image id h⟩
  · refine fun i _ j _ ne => disjoint_left.2 fun S hi hj => ne ?_
    rw [mem_startingAt] at hi hj
    exact le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)

theorem sum_ex_increment_mul (f g : Ω → ℝ) :
    ∑ i, (𝔼 fun x => increment i f x * increment i g x) = (unif Ω).covariance f g := by
  rw [Law.covariance_eq, ← plancherel, ← coeff_empty f, ← coeff_empty g,
    ← sum_sum_startingAt fun S => coeff f S * coeff g S]
  refine sum_congr rfl fun i _ => (ex_mul_part _ g _).trans (sum_congr rfl fun S hS => ?_)
  rw [increment, coeff_part, ite_eq_left hS, mul_comm]

/-- A sum of terms that start at `i` is `x i` times a function of the later coordinates. -/
theorem dependsOn_part_sq {F : Finset (Finset (Fin n))} (hF : F ⊆ startingAt i) (g : Ω → ℝ) :
    DependsOn (fun x => part F g x ^ 2) (Set.Ioi i) := by
  have factor (x : Ω) : part F g x = bitSign (x i) * ∑ S ∈ F, coeff g S * chi (S.erase i) x := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [mul_left_comm, ← chi_insert (notMem_erase i S), insert_erase (mem_startingAt.1 (hF hS)).1]
  intro x y h
  simp only [factor, mul_pow, bitSign_sq]
  rw [sum_congr rfl fun S hS => congrArg _ <| chi_congr fun j hj =>
    h j (lt_of_le_of_ne ((mem_startingAt.1 (hF hS)).2 j (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm)]

/-! ## Resampling the first coordinates -/

theorem splice_flipAt {j : Fin n} (h : j ≤ i) (u x : Ω) : splice i (flipAt j u) x = flipAt j (splice i u x) :=
  funext fun l => by by_cases hl : l = j <;> simp [splice, Set.piecewise, hl, h, flipAt_eq_update]

theorem ex_ex_splice (i : Fin n) (ψ : Ω → ℝ) : (𝔼 fun x => 𝔼 fun u => ψ (splice i u x)) = 𝔼 ψ := by
  rw [unif_fun]
  exact congrArg (·.ex ψ) (Law.pi_resample (fun _ => unif Bool) (· ≤ i))

theorem ex_mul_ex_splice {v : Ω → ℝ} (hv : DependsOn v (Set.Ioi i)) (ψ : Ω → ℝ) :
    (𝔼 fun x => v x * 𝔼 fun u => ψ (splice i u x)) = 𝔼 fun x => v x * ψ x := by
  rw [← ex_ex_splice i fun x => v x * ψ x]
  refine Law.ex_congr _ fun x => (Law.ex_const_mul _ _ _).symm.trans (Law.ex_congr _ fun u => ?_)
  rw [hv (x := splice i u x) (y := x) fun j hj => Set.piecewise_eq_of_notMem _ _ _ (Set.notMem_Iic.2 hj)]

theorem ex_eq_zero_of_odd {h : Ω → ℝ} (odd : ∀ x, h (flipAt i x) = -h x) : 𝔼 h = 0 := by
  have := ex_unif_comp (law_flipAt i) h
  simp only [odd, Law.ex_neg] at this
  linarith

theorem ex_chi_splice (i : Fin n) (S : Finset (Fin n)) (x : Ω) :
    (𝔼 fun u => chi S (splice i u x)) = if ∀ j ∈ S, i < j then chi S x else 0 := by
  split_ifs with h
  · exact (Law.ex_congr _ fun u => chi_congr fun j hj => ite_eq_right (not_le.2 (h j hj))).trans (Law.ex_const _ _)
  · obtain ⟨j, hj, le⟩ : ∃ j ∈ S, j ≤ i := by simpa using h
    exact ex_eq_zero_of_odd (i := j) fun u => by simp [splice_flipAt le, chi_flipAt, hj]

/-- Up to sign, the martingale difference is a conditional mean of the derivative. -/
theorem abs_increment_le (i : Fin n) (g : Ω → ℝ) (x : Ω) :
    |increment i g x| ≤ 𝔼 fun u => |(g (splice i u x) - g (flipAt i (splice i u x))) / 2| := by
  have term (S : Finset (Fin n)) : bitSign (x i) * (𝔼 fun u =>
      bitSign (u i) * ((if i ∈ S then coeff g S else 0) * chi S (splice i u x))) =
      if S ∈ startingAt i then coeff g S * chi S x else 0 := by
    by_cases hi : i ∈ S
    · have factor (y : Ω) : chi S y = bitSign (y i) * chi (S.erase i) y := by
        rw [← chi_insert (notMem_erase i S), insert_erase hi]
      have cancel (u : Ω) : bitSign (u i) * chi S (splice i u x) = chi (S.erase i) (splice i u x) := by
        rw [factor, show splice i u x i = u i from ite_eq_left Set.self_mem_Iic, ← mul_assoc, bitSign_mul_self, one_mul]
      have least : (∀ j ∈ S.erase i, i < j) ↔ S ∈ startingAt i := by simp only [mem_startingAt, mem_erase]; grind
      simp only [ite_eq_left hi, mul_left_comm _ (coeff g S), cancel, Law.ex_const_mul, ex_chi_splice, least]
      split_ifs <;> simp [factor]
    · simp [hi, mem_startingAt]
  have mean : increment i g x =
      bitSign (x i) * 𝔼 fun u => bitSign (u i) * ((g (splice i u x) - g (flipAt i (splice i u x))) / 2) := by
    have expand (y : Ω) : (g y - g (flipAt i y)) / 2 = ∑ S, (if i ∈ S then coeff g S else 0) * chi S y := by
      simpa only [coeff_half_sub_flipAt] using (sum_coeff_mul_chi (fun y => (g y - g (flipAt i y)) / 2) y).symm
    simp only [expand, mul_sum, Law.ex_sum, term]
    simp [increment, part, ← sum_filter]
  rw [mean, abs_mul, abs_bitSign, one_mul]
  exact (Law.abs_ex_le _ _).trans (by simp only [abs_mul, abs_bitSign, one_mul, le_rfl])

theorem ex_abs_increment_le (f : Ω → Bool) (i : Fin n) :
    (𝔼 fun x => |increment i (fun y => bitSign (f y)) x|) ≤ CoinFlipping.influence (unif _) f {i} := by
  refine (Law.ex_mono _ (abs_increment_le i _)).trans ?_
  rw [ex_ex_splice i fun y => |(bitSign (f y) - bitSign (f (flipAt i y))) / 2|, influence_singleton, Law.pr_eq]
  exact Law.ex_mono _ fun y => by cases f y <;> cases f (flipAt i y) <;> norm_num

/-! ## Stopping -/

/-- The differences that come after a stopping time have little weight if the stopping is rare. Here `u i` indicates
that it has happened before `x i` is revealed. -/
theorem sum_ex_mul_increment_sq_le {u : ℕ → Ω → ℝ} (nonneg : ∀ k x, 0 ≤ u k x) (anti : ∀ k x, u (k + 1) x ≤ u k x)
    (known : ∀ i : Fin n, DependsOn (u i) (Set.Ioi i)) (g : Ω → ℝ) (c : ℝ) :
    ∑ i : Fin n, (𝔼 fun x => u i x * increment i g x ^ 2) ≤ 𝔼 fun x => u 0 x * (g x - c) ^ 2 := by
  let M (k : ℕ) (x : Ω) : ℝ := part {S | ∀ j ∈ S, k ≤ j.1} g x - c
  let V (k : ℕ) : ℝ := 𝔼 fun x => u k x * M k x ^ 2
  have step (i : Fin n) : (𝔼 fun x => u i x * increment i g x ^ 2) ≤ V i - V (i + 1) := by
    have add (x : Ω) : M i x = increment i g x + M (i + 1) x := by
      simp only [M, increment, part, startingAt, sum_filter, ← add_sub_assoc, ← sum_add_distrib]
      refine congrArg (· - c) (sum_congr rfl fun S _ => ?_)
      have : (∀ j ∈ S, i.1 + 1 ≤ j.1) ↔ i ∉ S ∧ ∀ j ∈ S, i ≤ j := by grind
      by_cases hi : i ∈ S <;> simp only [this, hi, Fin.val_fin_le] <;> simp
    have cross : (𝔼 fun x => u i x * M (i + 1) x * increment i g x) = 0 := ex_eq_zero_of_odd (i := i) fun x => by
      have odd : increment i g (flipAt i x) = -increment i g x := by
        rw [increment, part, part, ← sum_neg_distrib]
        exact sum_congr rfl fun S hS => by simp [chi_flipAt, (mem_startingAt.1 hS).1]
      have even : M (i + 1) (flipAt i x) = M (i + 1) x := congrArg (· - c) <| sum_congr rfl fun S hS =>
        congrArg _ (chi_congr fun j hj => flipAt_of_ne (Fin.ne_of_gt ((mem_filter.1 hS).2 j hj)) x)
      rw [odd, even, known i fun j hj => flipAt_of_ne (ne_of_gt hj) x, mul_neg]
    rw [← add_zero (𝔼 _), ← mul_zero 2, ← cross, ← Law.ex_const_mul, ← Law.ex_add, ← Law.ex_sub]
    refine Law.ex_mono _ fun x => ?_
    rw [add]
    linarith [mul_le_mul_of_nonneg_right (anti i x) (sq_nonneg (M (i + 1) x))]
  calc _ ≤ ∑ i : Fin n, (V i - V (i + 1)) := sum_le_sum fun i _ => step i
    _ = V 0 - V n := by rw [Fin.sum_univ_eq_sum_range fun k => V k - V (k + 1), sum_range_sub']
    _ ≤ V 0 := sub_le_self _ (Law.ex_nonneg _ _ fun x => mul_nonneg (nonneg n x) (sq_nonneg _))
    _ = _ := by simp [V, M, part, sum_coeff_mul_chi]

end CoinFlipping.Step
