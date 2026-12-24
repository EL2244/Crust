import EKEX.Geometry.Uniform
import EKEX.Geometry.Spaces

/-! # How many vectors have a given norm

In an affine space on which the dot product has large rank, all norms are nearly equally common. Instead of Gauss sums we use
the collision probability: the difference of the norms of `z + y` and `z` is linear in `z`. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {W X : Code p I} {x y : I → ZMod p}

theorem num_mem (X : Code p I) : (num fun z => z ∈ X) = p ^ X.dim := by
  have := LinearCode.natCard_eq X
  rw [ZMod.card] at this
  exact (congrArg Nat.cast this).trans (Nat.cast_pow ..)

theorem num_coset (X : Code p I) (x : I → ZMod p) : (num fun z => z - x ∈ X) = p ^ X.dim :=
  (num_equiv (Equiv.subRight x) (· ∈ X)).trans (num_mem X)

/-- On a union of lines, a functional takes all values equally often. -/
theorem num_shift {T : (I → ZMod p) → Prop} {d : I → ZMod p} (h : ∀ z (t : ZMod p), T z → T (z + t • d))
    (o : x ⬝ᵥ d ≠ 0) (c : ZMod p) : (num fun z => T z ∧ x ⬝ᵥ z = c) = num T / p := by
  rw [eq_div_iff p_pos.ne', num, num, ← Nat.cast_mul]
  refine congrArg _ (Eq.trans (by rw [Nat.card_prod, Nat.card_zmod]) (Nat.card_congr (Equiv.ofBijective
    (fun a : {z // T z ∧ x ⬝ᵥ z = c} × ZMod p => ⟨a.1.1 + a.2 • d, h _ _ a.1.2.1⟩) ⟨?_, fun z => ?_⟩)))
  · rintro ⟨⟨z, _, a⟩, t⟩ ⟨⟨z', _, b⟩, t'⟩ e
    have e : z + t • d = z' + t' • d := congrArg Subtype.val e
    obtain rfl : t = t' := by simpa [a, b, o] using congrArg (x ⬝ᵥ ·) e
    obtain rfl := add_right_cancel e
    rfl
  · exact ⟨(⟨z.1 + ((c - x ⬝ᵥ z.1) / (x ⬝ᵥ d)) • d, h _ _ z.2, by simp [o]⟩, -((c - x ⬝ᵥ z.1) / (x ⬝ᵥ d))),
      Subtype.ext (by simp)⟩

theorem num_dot (n : y ∉ W) (x : I → ZMod p) (c : ZMod p) :
    (num fun z => z - x ∈ W.dual ∧ y ⬝ᵥ z = c) = p ^ W.dual.dim / p := by
  obtain ⟨d, m, o⟩ := exists_dot n
  rw [num_shift (T := fun z => z - x ∈ W.dual) (fun z t k => ?_) o, num_coset]
  rw [add_sub_right_comm]; exact add_mem k (Submodule.smul_mem _ t m)

theorem sum_num_norm_mul (T : (I → ZMod p) → Prop) [DecidableEq I] [DecidablePred T] (φ : ZMod p → ℝ) :
    ∑ c, (num fun z => T z ∧ z ⬝ᵥ z = c) * φ c = ∑ z, if T z then φ (z ⬝ᵥ z) else 0 := by
  simp only [num_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by by_cases t : T z <;> simp [t]

/-- The collision probability of the norm. -/
theorem sum_num_norm_sq (W : Code p I) (x : I → ZMod p) :
    ∑ c, (num fun z => z - x ∈ W.dual ∧ z ⬝ᵥ z = c) ^ 2 ≤
      p ^ W.dual.dim * (p ^ W.dual.dim / p) + p ^ (hull W).dim * p ^ W.dual.dim := by
  classical
  have := p_pos (p := p)
  calc _ = ∑ z, if z - x ∈ W.dual then num fun z' => z' - x ∈ W.dual ∧ z' ⬝ᵥ z' = z ⬝ᵥ z else 0 := by
        simp only [sq]; exact sum_num_norm_mul (fun z => z - x ∈ W.dual) _
    _ = ∑ z, ∑ y, if y ∈ W.dual ∧ z - x ∈ W.dual ∧ y ⬝ᵥ z = -(y ⬝ᵥ y) / 2 then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun z _ => ?_
        rw [← num_eq_sum]
        split
        · next m =>
          rw [← num_equiv (Equiv.addLeft z)]; refine num_congr fun y => ?_
          show z + y - x ∈ W.dual ∧ (z + y) ⬝ᵥ (z + y) = _ ↔ _
          rw [add_sub_right_comm, W.dual.add_mem_iff_right m, and_iff_right m, eq_div_iff two_ne_zero]
          simp only [add_dotProduct, dotProduct_add, dotProduct_comm z y]
          exact and_congr_right fun _ => ⟨fun t => by linear_combination t, fun t => by linear_combination t⟩
        · next m => exact (num_false fun y k => m k.2.1).symm
    _ ≤ ∑ y, ((if y ∈ W.dual then (p : ℝ) ^ W.dual.dim / p else 0) + if y ∈ hull W then (p : ℝ) ^ W.dual.dim else 0) := by
        rw [sum_comm]; refine sum_le_sum fun y _ => ?_
        rw [← num_eq_sum]
        by_cases m : y ∈ W.dual
        case neg => rw [num_false fun _ k => m k.1, ite_eq_right m, ite_eq_right fun k : y ∈ hull W => m k.2, add_zero]
        rw [num_congr fun _ => and_iff_right m, ite_eq_left m]
        by_cases n : y ∈ W
        · rw [ite_eq_left (show y ∈ hull W from ⟨n, m⟩)]
          exact le_add_of_nonneg_of_le (by positivity) ((num_mono fun _ k => k.1).trans (num_coset _ x).le)
        · rw [num_dot n, ite_eq_right fun k : y ∈ hull W => n k.1, add_zero]
    _ = _ := by rw [sum_add_distrib, ← num_mul, ← num_mul, num_mem, num_mem]

/-- Each norm is taken by a share `1 / p ± t` of an affine space, if `t² ≥ 1 / p ^ rank`. -/
theorem abs_num_norm_sub_le {t : ℝ} (t0 : 0 ≤ t) (large : 1 ≤ t ^ 2 * p ^ room W) (x : I → ZMod p) (c : ZMod p) :
    |(num fun z => z - x ∈ W.dual ∧ z ⬝ᵥ z = c) - p ^ W.dual.dim / p| ≤ t * p ^ W.dual.dim := by
  classical
  have q := p_pos (p := p)
  have total := sum_num_norm_mul (fun z => z - x ∈ W.dual) fun _ => 1
  rw [← num_eq_sum, num_coset] at total
  simp only [mul_one] at total
  have squares := sum_num_norm_sq W x
  have small : (p : ℝ) ^ (hull W).dim ≤ t ^ 2 * p ^ W.dual.dim := by
    rw [show W.dual.dim = room W + (hull W).dim by have := room_add W; have := dim_add_dim_dual W; omega, pow_add,
      ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) large
  have N0 : (0 : ℝ) < p ^ W.dual.dim := by positivity
  generalize (p : ℝ) ^ W.dual.dim = N at *
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine (single_le_sum (f := fun c => ((num fun z => z - x ∈ W.dual ∧ z ⬝ᵥ z = c) - N / p) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ c)).trans ?_
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, total, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul]
  have e : p * (N / p) ^ 2 = N * (N / p) := by field_simp
  linarith [mul_le_mul_of_nonneg_right small N0.le]

/-- A relative error that stays negligible over a million steps. -/
def tiny : ℝ := negligible / 2 ^ 30

theorem tiny_pos : 0 < tiny := div_pos negligible_pos (by positivity)
theorem tiny_le : tiny ≤ 1 / 2 ^ 30 := by unfold tiny negligible; norm_num

theorem p_pow_le_tiny {a b : ℕ} (le : a + 60 ≤ b) : (p : ℝ) ^ a ≤ tiny * p ^ b :=
  (div_le_iff₀ (pow_pos p_pos _)).1 ((p_pow_div_le le).trans (by unfold tiny negligible; norm_num))

/-- The count in a long code, where a small subspace `V` may be left out. -/
theorem abs_num_norm_outside_le {V : Code p I} (le : V ≤ W) (long : 2 * W.dim + 130 ≤ Fintype.card I) (x : I → ZMod p)
    (c : ZMod p) :
    |(num fun z => z - x ∈ W.dual ∧ z ⬝ᵥ z = c ∧ z ∉ V) - p ^ W.dual.dim / p| ≤ 2 * tiny * (p ^ W.dual.dim / p) := by
  have q := p_pos (p := p); have := tiny_pos
  have := le_room W; have := dim_add_dim_dual W; have := dim_mono le
  have a := abs_le.1 (abs_num_norm_sub_le (W := W) (t := tiny / p) (by positivity) (by
    have : 1 ≤ tiny / p * p ^ 65 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ q, one_mul]; simpa using p_pow_le_tiny (p := p) (a := 1) (b := 65) (by omega)
    refine (one_le_pow₀ this (n := 2)).trans ?_
    rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left (p_pow_le (by omega)) (sq_nonneg _)) x c)
  have b : (p : ℝ) ^ V.dim ≤ tiny * (p ^ W.dual.dim / p) := by
    rw [← mul_div_assoc, le_div_iff₀ q, ← pow_succ]; exact p_pow_le_tiny (by omega)
  have lo := num_le_add (P := fun z => z - x ∈ W.dual ∧ z ⬝ᵥ z = c) (Q := (· ∈ V))
    (E := fun z => z - x ∈ W.dual ∧ z ⬝ᵥ z = c ∧ z ∉ V) fun _ k n => ⟨k.1, k.2, n⟩
  have hi := num_mono (P := fun z => z - x ∈ W.dual ∧ z ⬝ᵥ z = c ∧ z ∉ V) (Q := fun z => z - x ∈ W.dual ∧ z ⬝ᵥ z = c)
    fun _ k => ⟨k.1, k.2.1⟩
  rw [num_mem] at lo
  rw [div_mul_eq_mul_div, mul_div_assoc] at a
  have := pow_pos q V.dim
  exact abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩

end EKEX.Geometry
