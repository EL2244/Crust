import Mathlib
import Shared.Algebra.Hamming

/-! # The volume of Hamming spheres and balls -/

open Finset

namespace Code

/-- The number of words within distance `r` of a given word of length `n` over an alphabet of size `q`. -/
def ballVolume (q n r : ℕ) : ℕ := ∑ j ∈ range (r + 1), n.choose j * (q - 1) ^ j

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- The number of words that differ from `y` exactly on `S`. -/
theorem card_differ_eq (y : ι → A) (S : Finset ι) :
    #{x : ι → A | ({i | x i ≠ y i} : Finset ι) = S} = (Fintype.card A - 1) ^ #S := by
  have h : ({x : ι → A | ({i | x i ≠ y i} : Finset ι) = S} : Finset _) =
      Fintype.piFinset fun i => if i ∈ S then univ.erase (y i) else {y i} := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset, Finset.ext_iff, and_iff_right (mem_univ x)]
    exact forall_congr' fun i => by by_cases hi : i ∈ S <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  simp [apply_ite Finset.card]

theorem card_sphere (y : ι → A) (j : ℕ) :
    #{x : ι → A | hammingDist x y = j} = (Fintype.card ι).choose j * (Fintype.card A - 1) ^ j := by
  rw [card_eq_sum_card_fiberwise (s := {x : ι → A | hammingDist x y = j})
    (f := fun x : ι → A => ({i | x i ≠ y i} : Finset ι)) (t := powersetCard j univ)
    fun x hx => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hx).2⟩,
    ← card_univ, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  obtain rfl := (mem_powersetCard.1 hS).2
  rw [← card_differ_eq y S, filter_filter]
  exact congrArg card (filter_congr fun x _ => and_iff_right_of_imp fun h => congrArg card h)

theorem card_ball (y : ι → A) (r : ℕ) :
    #{x : ι → A | hammingDist x y ≤ r} = ballVolume (Fintype.card A) (Fintype.card ι) r := by
  rw [card_eq_sum_card_fiberwise (f := fun x : ι → A => hammingDist x y) (t := range (r + 1))
    fun x hx => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hx).2)]
  refine sum_congr rfl fun j hj => ?_
  rw [← card_sphere y j, filter_filter]
  exact congrArg card (filter_congr fun x _ => by have := mem_range.1 hj; dsimp only; omega)

theorem card_hammingNorm_eq [Zero A] (j : ℕ) :
    #{x : ι → A | hammingNorm x = j} = (Fintype.card ι).choose j * (Fintype.card A - 1) ^ j := card_sphere 0 j

theorem card_hammingNorm_le [Zero A] (r : ℕ) :
    #{x : ι → A | hammingNorm x ≤ r} = ballVolume (Fintype.card A) (Fintype.card ι) r := card_ball 0 r

/-- The generating function of the distances from one word. -/
theorem sum_pow_hammingDist {R : Type*} [CommSemiring R] (y : ι → A) (z : R) :
    ∑ x : ι → A, z ^ hammingDist x y = (1 + (Fintype.card A - 1 : ℕ) * z) ^ Fintype.card ι := by
  have h (i : ι) : ∑ a, z ^ (if a = y i then 0 else 1) = 1 + (Fintype.card A - 1 : ℕ) * z := by
    rw [← add_sum_erase _ _ (mem_univ (y i)), sum_congr rfl (g := fun _ => z) fun a ha => by simp [ne_of_mem_erase ha]]
    simp
  simp only [hammingDist_eq_sum, ← prod_pow_eq_pow_sum]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i a => z ^ (if a = y i then 0 else 1)]
  simp only [h, prod_const, card_univ]

theorem ballVolume_two (n r : ℕ) : ballVolume 2 n r = ∑ j ∈ range (r + 1), n.choose j := by simp [ballVolume]

theorem ballVolume_pos (q n r : ℕ) : 0 < ballVolume q n r := by
  rw [ballVolume, sum_range_succ']; simp

theorem ballVolume_mono (q n : ℕ) {r s : ℕ} (h : r ≤ s) : ballVolume q n r ≤ ballVolume q n s :=
  sum_le_sum_of_subset fun j hj => mem_range.2 (by have := mem_range.1 hj; omega)

/-- The bound on the volume of a ball from which the others follow by a choice of `z`. -/
theorem ballVolume_mul_pow_le (q n r : ℕ) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    ballVolume q n r * z ^ r ≤ (1 + (q - 1 : ℕ) * z) ^ n := by
  let f (j : ℕ) : ℝ := n.choose j * ((q - 1 : ℕ) : ℝ) ^ j * z ^ j
  calc (ballVolume q n r : ℝ) * z ^ r ≤ ∑ j ∈ range (r + 1), f j := by
        rw [ballVolume, Nat.cast_sum, sum_mul]
        refine sum_le_sum fun j hj => ?_
        rw [Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (Nat.le_of_lt_succ (mem_range.1 hj))) (by positivity)
    _ ≤ ∑ j ∈ range (n + 1) ∪ range (r + 1), f j :=
        sum_le_sum_of_subset_of_nonneg subset_union_right fun j _ _ => by simp only [f]; positivity
    _ = ∑ j ∈ range (n + 1), f j := (sum_subset subset_union_left fun j _ hj => by
        simp [f, Nat.choose_eq_zero_of_lt (show n < j by rw [mem_range] at hj; omega)]).symm
    _ = _ := by
        rw [add_comm (1 : ℝ), add_pow]
        exact sum_congr rfl fun j _ => by simp only [f, one_pow, mul_pow]; ring

/-- A crude bound, for small radius: list the `r` errors, with blanks. -/
theorem ballVolume_le_pow (q n r : ℕ) : ballVolume q n r ≤ (n * (q - 1) + 1) ^ r := by
  rw [add_pow]
  refine sum_le_sum fun j hj => ?_
  rw [one_pow, mul_one, mul_pow, Nat.cast_id]
  exact (Nat.mul_le_mul_right _ (Nat.choose_le_pow n j)).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.1 hj))))

/-- The entropy bound: a ball of radius at most `δ n`, with `δ ≤ 1 - 1 / q`, has at most `q ^ (h_q(δ) n)` words. -/
theorem ballVolume_le_exp {q n r : ℕ} {δ : ℝ} (hq : 2 ≤ q) (h0 : 0 < δ) (h1 : δ * q ≤ q - 1) (hr : r ≤ δ * n) :
    (ballVolume q n r : ℝ) ≤ Real.exp (n * (δ * Real.log (q - 1) - δ * Real.log δ - (1 - δ) * Real.log (1 - δ))) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  have hδ : 0 < 1 - δ := by nlinarith
  have hz : 0 < δ / ((q - 1) * (1 - δ)) := by positivity
  have hz1 : δ / ((q - 1) * (1 - δ)) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have hV : (0 : ℝ) < ballVolume q n r := by exact_mod_cast ballVolume_pos q n r
  have h := ballVolume_mul_pow_le q n r hz.le hz1
  have e : 1 + ((q - 1 : ℕ) : ℝ) * (δ / ((q - 1) * (1 - δ))) = (1 - δ)⁻¹ := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp; ring
  have hlog := Real.log_le_log (by positivity) h
  rw [e, Real.log_mul hV.ne' (by positivity), Real.log_pow, Real.log_pow, Real.log_inv] at hlog
  have hm := mul_le_mul_of_nonpos_right hr (Real.log_nonpos hz.le hz1)
  rw [Real.log_div h0.ne' (by positivity), Real.log_mul hq1.ne' hδ.ne'] at hlog hm
  rw [← Real.exp_log hV, Real.exp_le_exp]
  nlinarith

/-- The entropy bound in terms of Mathlib's `q`-ary entropy, which is measured in nats. -/
theorem ballVolume_le_exp_qaryEntropy {q n r : ℕ} {δ : ℝ} (hq : 2 ≤ q) (h0 : 0 < δ) (h1 : δ * q ≤ q - 1) (hr : r ≤ δ * n) :
    (ballVolume q n r : ℝ) ≤ Real.exp (n * Real.qaryEntropy q δ) := by
  refine (ballVolume_le_exp hq h0 h1 hr).trans_eq (congrArg Real.exp ?_)
  simp only [Real.qaryEntropy, Real.binEntropy, Real.log_inv]
  push_cast
  ring

end Code
