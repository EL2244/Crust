import ShamirLeakage.Background.Differencing
import ShamirLeakage.Relations.Basic
import ShamirLeakage.Relations.Linear

/-!
# Bias implies low rank (Lemma 12.2, Step 3)

Suppose that the sum `∑ T_z(f(z))` is biased. Differentiate it until it is linear. The result is still biased, so it is
constant, which says that the top coefficients are orthogonal to the short multiples of the product of the directions.
The directions can be chosen to give that product nearly any degree, and Lemma 12.1 then gives a single small modulus.

The paper averages over all the directions at once. Here each direction is chosen in its turn.
-/

noncomputable section

namespace ShamirLeakage.Bias

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {k s ρ : ℕ} {T : ZMod p → (ZMod p)[X]} {B : (ZMod p)[X]} {a δ : ℝ}

/-- The phase of the sum `∑ T_z(f(z))`. -/
def phase (I : Finset (ZMod p)) (T : ZMod p → (ZMod p)[X]) (f : (ZMod p)[X]) : ℂ := e (∑ z ∈ I, (T z).eval (f.eval z))

/-- The tuple whose sum is the discrete derivative, in the direction `h`, of the sum of `T`. -/
def difference (T : ZMod p → (ZMod p)[X]) (h : (ZMod p)[X]) (z : ZMod p) : (ZMod p)[X] := taylor (h.eval z) (T z) - T z

/-- **Inequality (12.2).** The derivative in the direction of a random multiple of `B` has bias at least `δ`. -/
def BiasedAlong (I : Finset (ZMod p)) (k : ℕ) (T : ZMod p → (ZMod p)[X]) (B : (ZMod p)[X]) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ β ≤ s, δ ≤ ‖𝔼 h ∼ randomMultiple B β, 𝔼 f ∼ randomPoly (ZMod p) k, phase I (difference T h) f‖

/-- A sum that is biased, after weighting by a factor that does not notice multiples of `B`, is biased along them. -/
theorem biasedAlong (low : B.natDegree + s ≤ k) {b : (ZMod p)[X] → ℂ} (bounded : ∀ f, ‖b f‖ ≤ 1)
    (invariant : ∀ f ∈ degreeLT (ZMod p) k, ∀ w ∈ degreeLT (ZMod p) (B.natDegree + s), B ∣ w → b (f + w) = b f)
    (hδ : 0 ≤ δ) (biased : δ ≤ ‖𝔼 f ∼ randomPoly (ZMod p) k, b f * phase I T f‖) : BiasedAlong I k T B s (δ ^ 2) := by
  intro β hβ
  have differenced := sq_le_mean_differences (q := B) (s := β) (by omega) bounded (fun f hf w hw =>
    invariant f hf w (mem_degreeLT_of_mem_randomMultiple hw (by omega)) (dvd_of_mem_randomMultiple hw)) (phase I T)
  refine ((pow_le_pow_left₀ hδ biased 2).trans differenced).trans_eq ?_
  simp only [phase, difference, ← map_neg_eq_conj, ← map_add_eq_mul, eval_sub, eval_add, taylor_eval,
    sum_sub_distrib, ← sub_eq_add_neg]

theorem eval_of_linear {P : (ZMod p)[X]} (deg : P.natDegree ≤ 1) (x : ZMod p) :
    P.eval x = P.coeff 0 + P.coeff 1 * x := by
  simp [eval_eq_sum_range' (Nat.lt_succ_of_le deg), sum_range_succ]

/-- A linear sum that is biased along the multiples of `B` is constant along them. -/
theorem BiasedAlong.orthogonal_of_linear (biased : BiasedAlong I k T B s δ) (pos : 0 < δ) (ne : B ≠ 0)
    (deg : ∀ z, (T z).natDegree ≤ 1) : Orthogonal I (fun z => (T z).coeff 1) B (B.natDegree + s) := by
  have constant (h f) : phase I (difference T h) f = e (∑ z ∈ I, (T z).coeff 1 * h.eval z) := by
    simp only [phase, difference, eval_sub, taylor_eval, eval_of_linear (deg _)]
    exact congrArg e (sum_congr rfl fun z _ => by ring)
  have bias := pos.trans_le (biased s le_rfl)
  simp only [constant, cex_const] at bias
  exact orthogonal_of_biased ne (norm_pos_iff.1 bias)

/-- Some direction of nearly full degree keeps the bias, because directions of lower degree are rare. -/
theorem BiasedAlong.exists_direction (biased : BiasedAlong I k T B s ((2 * a) ^ 2)) (pos : 0 < a)
    (rare : (p : ℝ)⁻¹ ^ (ρ + 1) ≤ a ^ 2) {β : ℕ} (lower : ρ ≤ β) (upper : β < s) :
    ∃ h : (ZMod p)[X], h ≠ 0 ∧ h.natDegree ≤ β ∧ β ≤ h.natDegree + ρ ∧
      2 * a ^ 2 ≤ ‖𝔼 f ∼ randomPoly (ZMod p) k, phase I (difference T (B * h)) f‖ := by
  classical
  by_contra! small
  have large := (biased (β + 1) upper).trans (norm_cex_le _ _)
  rw [randomMultiple, Law.ex_map] at large
  have := large.trans <| Law.ex_mono_support _
    (ψ := fun h => 2 * a ^ 2 + if h ∈ degreeLT (ZMod p) (β - ρ) then 1 else 0) fun h hh => by
      split_ifs with low
      · exact le_add_of_nonneg_of_le (by positivity) (norm_mean_le_const fun _ => norm_e_le _)
      · have := mt mem_degreeLT_of_natDegree_lt low
        exact (small h (by rintro rfl; exact low (Submodule.zero_mem _))
          (mem_degreeLT_succ.1 (mem_support_randomPoly.1 hh)) (by omega)).le.trans_eq (add_zero _).symm
  rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, pr_mem_degreeLT (by omega), ZMod.card,
    show β + 1 - (β - ρ) = ρ + 1 by omega] at this
  linarith [pow_pos pos 2]

/-- After `j + 1` derivatives the sum is linear. The product `u` of the directions can have nearly any degree `b`. -/
theorem BiasedAlong.exists_multiplier {j b : ℕ} (biased : BiasedAlong I k T B s ((2 * a) ^ 2)) (pos : 0 < a)
    (le : a ≤ 1) (rare : (p : ℝ)⁻¹ ^ (ρ + 1) ≤ (a ^ 2) ^ 2 ^ j) (deg : ∀ z, (T z).natDegree ≤ j + 1 + 1)
    (hp : j + 1 + 1 < p) (hs : ρ < s) (hk : ρ < k) (lower : j * ρ + ρ ≤ b) (upper : b + j < s + j * k) :
    ∃ u : (ZMod p)[X], u ≠ 0 ∧ u.natDegree ≤ b ∧ b ≤ u.natDegree + (j * ρ + ρ) ∧
      ∀ g : (ZMod p)[X], g.natDegree < k → ∑ z ∈ I, (T z).coeff (j + 1 + 1) * (B * (u * g)).eval z = 0 := by
  induction j using Nat.strong_induction_on generalizing T B s a b with | _ j ih =>
  have small : a ^ 2 ≤ 1 := pow_le_one₀ pos.le le
  obtain ⟨h, ne, low, high, bias⟩ := biased.exists_direction (β := min (s - 1) (b - j * ρ)) pos
    (rare.trans (pow_le_of_le_one (by positivity) small (by positivity))) (by omega) (by omega)
  have deg' (z) : (difference T (B * h) z).natDegree ≤ j + 1 := natDegree_taylor_sub (deg z) _
  suffices ∃ u : (ZMod p)[X], u ≠ 0 ∧ h.natDegree + u.natDegree ≤ b ∧ b ≤ h.natDegree + u.natDegree + (j * ρ + ρ) ∧
      ∀ g : (ZMod p)[X], g.natDegree < k → ∑ z ∈ I, (difference T (B * h) z).coeff (j + 1) * (u * g).eval z = 0 by
    obtain ⟨u, hu, low, high, kills⟩ := this
    rw [← natDegree_mul ne hu] at low high
    refine ⟨h * u, mul_ne_zero ne hu, low, high, fun g hg => mul_left_cancel₀ (natCast_succ_ne_zero hp) ?_⟩
    rw [mul_zero, ← kills g hg, Finset.mul_sum]
    exact sum_congr rfl fun z _ => by simp only [difference, coeff_taylor_sub (deg z), eval_mul]; ring
  obtain _ | j := j
  · -- The derivative is linear and biased, so it is constant.
    refine ⟨1, one_ne_zero, by rw [natDegree_one]; omega, by omega, fun g hg => by_contra fun nonzero => ?_⟩
    simp only [phase, eval_of_linear (deg' _), sum_add_distrib, map_add_eq_mul, cex_const_mul] at bias
    rw [mean_e_eq_zero (p := p) (Ξ := fun f => ∑ z ∈ I, (difference T (B * h) z).coeff 1 * f.eval z)
      (by simp [mul_add, sum_add_distrib]) (mem_degreeLT_of_natDegree_lt hg) (by simpa using nonzero), mul_zero,
      norm_zero] at bias
    linarith [pow_pos pos 2]
  -- The derivative is biased and has lower degree, so we can go on with it.
  have again := biasedAlong (I := I) (T := difference T (B * h)) (B := 1) (s := k) (k := k) (b := fun _ => 1)
    (δ := 2 * a ^ 2) (by simp) (by simp) (by simp) (by positivity) (by simpa using bias)
  have : j * ρ + j ≤ j * k := Nat.mul_le_mul_left j (show ρ + 1 ≤ k from hk)
  simp only [add_mul, one_mul] at lower upper low high ⊢
  obtain ⟨u, hu, low', high', kills⟩ := ih j j.lt_succ_self (b := b - min (s - 1) (b - (j * ρ + ρ))) again
    (by positivity) small (by rwa [← pow_mul (a ^ 2), ← pow_succ']) deg' (by omega) hk (by omega) (by omega)
  exact ⟨u, hu, by omega, by omega, by simpa using kills⟩

/-- **Step 3.** In nearly full degree, the top coefficients are orthogonal to the multiples of a slightly larger
modulus. -/
theorem BiasedAlong.orthogonal_top {j : ℕ} (biased : BiasedAlong I k T B s ((2 * a) ^ 2)) (pos : 0 < a) (le : a ≤ 1)
    (rare : (p : ℝ)⁻¹ ^ (ρ + 1) ≤ a ^ 2 ^ j) (deg : ∀ z, (T z).natDegree ≤ j + 1) (ne : B ≠ 0) (hp : j + 1 < p)
    (hs : ρ < s) (hk : 2 * (j * ρ + 1) < k) : ∃ q : (ZMod p)[X], q ≠ 0 ∧ q.natDegree ≤ j * ρ ∧
      Orthogonal I (fun z => (T z).coeff (j + 1)) (B * q) (B.natDegree + s + j * k - 2 * (j * ρ + j)) := by
  obtain _ | j := j
  · exact ⟨1, one_ne_zero, by simp, by simpa using biased.orthogonal_of_linear (by positivity) ne deg⟩
  let Ξ : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
    { toFun g := ∑ z ∈ I, (T z).coeff (j + 1 + 1) * (B * g).eval z
      map_add' f g := by simp only [mul_add, eval_add, sum_add_distrib]
      map_smul' a g := by simp [Finset.mul_sum, mul_left_comm] }
  simp only [add_mul, one_mul] at hk ⊢
  have : j * ρ + j ≤ j * k := Nat.mul_le_mul_left j (show ρ + 1 ≤ k by omega)
  have every (b) (lower : j * ρ + ρ + 1 ≤ b) (upper : b ≤ s + j * k - j) : ∃ u : (ZMod p)[X], u ≠ 0 ∧
      b ≤ u.natDegree + (j * ρ + ρ + 1) ∧ u.natDegree < b ∧ ∀ g : (ZMod p)[X], g.natDegree < k → Ξ (u * g) = 0 := by
    obtain ⟨u, hu, low, high, kills⟩ := biased.exists_multiplier (j := j) (b := b - 1) pos le
      (by rwa [← pow_mul a, ← pow_succ']) deg hp hs (by omega) (by omega) (by omega)
    exact ⟨u, hu, by omega, by omega, kills⟩
  obtain ⟨q, hq, -, low, first⟩ := every _ le_rfl (by omega)
  refine ⟨q, hq, by omega, ?_⟩
  rintro _ ⟨g, rfl⟩ small
  obtain rfl | hg := eq_or_ne g 0
  · simp
  rw [natDegree_mul (mul_ne_zero ne hq) hg, natDegree_mul ne hq] at small
  rw [mul_assoc]
  exact hankel Ξ (by omega) hk low first every g (by omega)

end ShamirLeakage.Bias
