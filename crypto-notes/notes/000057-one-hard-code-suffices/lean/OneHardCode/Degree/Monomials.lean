import Shared.Complexity.Math.F2
import Shared.Algebra.MvPolynomial.Multilinear
import Shared.Probability.Concentration.HammingBall

/-!
# Monomials in bits

A monomial of degree at most `k` is a set of at most `k` variables. We count them, and show that the degree of a polynomial falls
when the small monomials inside each group of variables are taken as new variables.
-/

noncomputable section
namespace OneHardCode
open Complexity Fintype

/-- The sets of at most `k` elements. -/
abbrev Small (ι : Type) (k : ℕ) : Type := {S : Finset ι // S.card ≤ k}

variable {Ω ι Γ : Type} [Fintype ι] [Fintype Γ] {k m g : ℕ}

/-! ## Counting -/

theorem card_small_mul_pow_le {t : ℝ} (nonneg : 0 ≤ t) (le : t ≤ 1) : card (Small ι k) * t ^ k ≤ (1 + t) ^ card ι := by
  classical
  have all := Finset.prod_one_add (f := fun _ : ι => t) Finset.univ
  simp only [Finset.prod_const, Finset.card_univ] at all
  rw [all, card_subtype, ← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum fun S hS => pow_le_pow_of_le_one nonneg le (Finset.mem_filter.1 hS).2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun S _ => by simp) fun _ _ _ => by positivity)

/-- There are few monomials whose degree is close to the number of variables. This is where the errors become few. -/
theorem card_small_le_of_ratio (pos : 0 < g) (ratio : card ι ≤ g * k) : card (Small ι k) ≤ (4 * g) ^ k := by
  have one : (1 : ℝ) ≤ g := by exact_mod_cast pos
  have base : (1 + 1 / g : ℝ) ^ g ≤ 4 := by
    rw [one_div]
    linarith [Real.one_add_inv_pow_le_exp (n := g), Real.exp_one_lt_three]
  have count := card_small_mul_pow_le (ι := ι) (k := k) (t := 1 / g) (by positivity) ((div_le_one (by positivity)).2 one)
  have := count.trans ((pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) ratio).trans
    ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) base k)))
  rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity), ← mul_pow] at this
  exact_mod_cast this

theorem card_small_le_entropy {δ : ℝ} (nonneg : 0 ≤ δ) (half : δ ≤ 1 / 2) (low : k ≤ card ι * δ) :
    (card (Small ι k) : ℝ) ≤ 2 ^ (card ι * binaryEntropy δ) := by
  rw [card_subtype]
  exact card_small_subsets_le nonneg half _ fun S hS => (Nat.cast_le.2 (Finset.mem_filter.1 hS).2).trans low

/-! ## Polynomials as combinations of monomials -/

variable {f : Ω → F2}

theorem exists_coefficients {v : Ω → ι → F2} (h : HasDegreeLEIn v f k) :
    ∃ c : Small ι k → F2, ∀ x, f x = ∑ J, (∏ i ∈ J.1, v x i) * c J := by
  classical
  obtain ⟨p, degree, value⟩ := h
  refine ⟨fun J => ∑ s ∈ p.support, if s.support = J.1 then p.coeff s else 0, fun x => ?_⟩
  simp only [value, MvPolynomial.eval_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_eq_single ⟨s.support, (MvPolynomial.card_support_le_totalDegree hs).trans degree⟩
    (fun J _ ne => by rw [ite_eq_right fun e => ne (Subtype.ext e.symm), mul_zero]) (by simp), ite_eq_left rfl, mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i hi => ?_)
  rcases F2.eq_zero_or_one (v x i) with e | e <;> simp [e, Finsupp.mem_support_iff.1 hi]

omit [Fintype ι] in
/-- A monomial of degree `n * m` is a product of `n` monomials of degree `m`. -/
theorem degree_in_pieces (v : Ω → ι → F2) (n : ℕ) : ∀ S : Finset ι, S.card ≤ n * m →
    HasDegreeLEIn (fun x (P : Small ι m) => ∏ i ∈ P.1, v x i) (fun x => ∏ i ∈ S, v x i) n := by
  classical
  induction n with
  | zero => exact fun S h => by simpa [Finset.card_eq_zero.1 (show S.card = 0 by omega)] using .const 1
  | succ n ih =>
    intro S h
    obtain ⟨P, inside, size⟩ := Finset.exists_subset_card_eq (s := S) (min_le_right m S.card)
    have split := Finset.card_sdiff_add_card_eq_card inside
    rw [Nat.succ_mul] at h
    exact ((ih (S \ P) (by omega)).mul (.coord ⟨P, by omega⟩)).congr fun x => Finset.prod_sdiff inside

/-- The variables come in groups `Γ`. The new variables are the monomials of degree at most `m` inside one group. -/
theorem degree_in_groups {v : Ω → Γ × ι → F2} (h : HasDegreeLEIn v f k) (pos : 0 < m) :
    HasDegreeLEIn (fun x (q : Γ × Small ι m) => ∏ i ∈ q.2.1, v x (q.1, i)) f (card Γ + k / m) := by
  classical
  obtain ⟨c, value⟩ := exists_coefficients h
  refine (HasDegreeLEIn.sum (I := Finset.univ) fun J _ => HasDegreeLEIn.mul_const ?_ (c J)).congr fun x => (value x).symm
  let part (γ : Γ) : Finset ι := Finset.univ.filter fun i => (γ, i) ∈ J.1
  have total : ∑ γ, (part γ).card = J.1.card := by
    simp only [part, Finset.card_filter]
    rw [← Fintype.sum_prod_type fun q => if q ∈ J.1 then 1 else 0]
    simp
  refine ((HasDegreeLEIn.prod (I := Finset.univ) (f := fun γ x => ∏ i ∈ part γ, v x (γ, i))
    (d := fun γ => (part γ).card / m + 1) fun γ _ => ?_).mono ?_).congr fun x => ?_
  · exact (degree_in_pieces (m := m) (fun x i => v x (γ, i)) _ (part γ)
      ((Nat.lt_mul_div_succ _ pos).le.trans_eq (mul_comm _ _))).comp_affine (g := id) fun P => .coord (γ, P)
  · rw [Finset.sum_add_distrib, add_comm]
    refine Nat.add_le_add (by simp) ((Nat.le_div_iff_mul_le pos).2 ?_)
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun γ _ => Nat.div_mul_le_self _ m).trans (total.trans_le J.2)
  · simp only [part, Finset.prod_filter]
    rw [← Fintype.prod_prod_type fun q => if q ∈ J.1 then v x q else 1, ← Finset.prod_filter]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

end OneHardCode
