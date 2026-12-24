import FeistelBeyondBirthday.Degree.ConditionalMeans
import FeistelBeyondBirthday.Degree.Bias

/-! # From biases to polynomials (Lemma 8.6)

Each term of a homogeneous polynomial of degree `t` is a test on `t` ciphertexts, so its mean under the cipher is bounded by `bias_t`.
There are `N choose t` terms. A general polynomial is an orthogonal sum of homogeneous ones. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

variable {V : Type} [Fintype V] [DecidableEq V] {t D : ℕ} {P Q : Perm V → ℝ} {μ : Law (Perm V)} {β S : ℝ}

/-- The total of `Q` over the permutations that send `X` to `Y`. -/
def marginal (Q : Perm V → ℝ) (X Y : Fin t → V) : ℝ := ∑ π ∈ univ.filter fun π : Perm V => π ∘ X = Y, Q π

/-- If `Q` is orthogonal to all that `t` ciphertexts can show, then its marginals on `t + 1` plaintexts are tests. -/
theorem isTest_marginal (hQ : Q ∈ (polynomials V t).perp) {X : Fin (t + 1) → V} (hX : Injective X) :
    IsTest (marginal Q X) where
  eq_zero Y hY := sum_eq_zero fun π hπ => (hY ((mem_filter.1 hπ).2 ▸ π.injective.comp hX)).elim
  sum_eq_zero a Y := by
    rw [← Submodule.mem_perp.1 hQ _ (indicator_mem_polynomials (univ.erase a) (by simp) X Y)]
    simp only [marginal, sum_filter, eq_update_iff, ite_and]
    refine sum_comm.trans (sum_congr rfl fun π _ => ?_)
    simp

theorem sum_marginal_sq (Q : Perm V → ℝ) (X : Fin t → V) :
    ∑ Y, marginal Q X Y ^ 2 = Q ⬝ᵥ fun π => marginal Q X (π ∘ X) := by
  rw [dotProduct, ← sum_fiberwise univ fun π : Perm V => π ∘ X]
  refine sum_congr rfl fun Y _ => ?_
  rw [sq]
  exact (sum_mul _ _ _).trans (sum_congr rfl fun π hπ => by rw [(mem_filter.1 hπ).2])

/-- The mean of one term under the cipher. -/
theorem BiasAtMost.ex_condMean_sq_le (h : BiasAtMost μ (t + 1) β) (hβ : 0 ≤ β) (hQ : Q ∈ (polynomials V t).perp)
    {I : Finset V} (hI : #I = t + 1) : μ.ex (condMean I Q) ^ 2 ≤
      (Fintype.card V : ℝ) ^ (t + 1) * β / (Fintype.card V).factorial * (condMean I Q ⬝ᵥ condMean I Q) := by
  set N := Fintype.card V
  set c := ((N - (t + 1)).factorial : ℝ)
  let e := (I.equivFinOfCardEq hI).symm
  let X : Fin (t + 1) → V := fun i => e i
  have term : (fun π : Perm V => marginal Q X (π ∘ X)) = c • condMean I Q := funext fun σ => by
    rw [Pi.smul_apply, condMean_apply, hI, smul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    exact sum_congr (filter_congr fun π _ =>
      funext_iff.trans ((e.surjective.forall (p := fun x : I => π x = σ x)).symm.trans Subtype.forall)) fun _ _ => rfl
  have bias : (c * μ.ex (condMean I Q)) ^ 2 ≤ β * (c * (condMean I Q ⬝ᵥ condMean I Q)) :=
    calc (c * μ.ex (condMean I Q)) ^ 2 = transition μ (marginal Q X) X ^ 2 := by rw [transition, term, ← μ.ex_const_mul]; rfl
      _ ≤ ∑ Y, transition μ (marginal Q X) Y ^ 2 :=
        single_le_sum (f := fun Y => transition μ (marginal Q X) Y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ X)
      _ ≤ β * ∑ Y, marginal Q X Y ^ 2 := h _ (isTest_marginal hQ (Subtype.val_injective.comp e.injective))
      _ = _ := by rw [sum_marginal_sq, term, dotProduct_smul, dotProduct_condMean_self, smul_eq_mul]
  have count : (N.factorial : ℝ) ≤ c * N ^ (t + 1) := by
    rw [← Nat.factorial_mul_descFactorial (hI ▸ card_le_univ I : t + 1 ≤ N), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.descFactorial_le_pow _ _) (by positivity)
  have hc : 0 < c := by positivity
  have norm : 0 ≤ condMean I Q ⬝ᵥ condMean I Q := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (pow_pos hc 2)
  linarith [mul_le_mul bias count (by positivity) (by positivity)]

/-- **Lemma 8.6**: the mean of a homogeneous polynomial under the cipher. -/
theorem BiasAtMost.ex_sq_le (h : BiasAtMost μ (t + 1) β) (hβ : 0 ≤ β) (hP : P ∈ homogeneous V t) : μ.ex P ^ 2 ≤
    (Fintype.card V).choose (t + 1) * (Fintype.card V : ℝ) ^ (t + 1) * β * (unif (Perm V)).ex fun π => P π ^ 2 := by
  obtain ⟨Q, hQ, terms, norms⟩ := exists_terms hP
  set N := Fintype.card V
  calc μ.ex P ^ 2 = (∑ I ∈ powersetCard (t + 1) univ, μ.ex (condMean I Q)) ^ 2 := by
        rw [← μ.ex_sum, terms]; exact congrArg (· ^ 2) (μ.ex_congr fun π => Finset.sum_apply π _ _)
    _ ≤ N.choose (t + 1) * ∑ I ∈ powersetCard (t + 1) univ, μ.ex (condMean I Q) ^ 2 :=
        sq_sum_le_card_mul_sum_sq.trans_eq (by rw [card_powersetCard, card_univ])
    _ ≤ N.choose (t + 1) * ((N : ℝ) ^ (t + 1) * β / N.factorial * (P ⬝ᵥ P)) := by
        gcongr
        refine (sum_le_sum fun I hI => h.ex_condMean_sq_le hβ hQ (mem_powersetCard.1 hI).2).trans ?_
        rw [← mul_sum]
        gcongr
    _ = _ := by simp only [ex_unif, Fintype.card_perm, dotProduct, sq, N]; ring

/-- The Cauchy–Schwarz inequality for two terms. -/
private theorem add_sq_le_mul {x y a b u v : ℝ} (hx : x ^ 2 ≤ a * u) (hy : y ^ 2 ≤ b * v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : (x + y) ^ 2 ≤ (a + b) * (u + v) := by
  have cross : 2 * (x * y) ≤ a * v + b * u := two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
    (by linarith [mul_le_mul hx hy (sq_nonneg y) (mul_nonneg ha hu)])
  linarith

theorem fools_zero (μ : Law (Perm V)) : Fools μ 0 0 := fun P hP => by
  have independent : WiseIndependent 0 μ := fun j hj x y _ _ => by obtain rfl := Nat.le_zero.1 hj; simp
  simp [wiseIndependent_iff.1 independent P hP]

/-- One more degree adds one term to the sum of the biases. -/
theorem Fools.succ (h : Fools μ D S) (bias : BiasAtMost μ (D + 1) β) (hβ : 0 ≤ β) :
    Fools μ (D + 1) (S + (Fintype.card V).choose (D + 1) * (Fintype.card V : ℝ) ^ (D + 1) * β) := fun F hF => by
  obtain ⟨P, hP, perp⟩ := exists_sub_mem_perp F D
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q ∈ homogeneous V D, F = fun π => P π + Q π :=
    ⟨F - P, ⟨sub_mem hF (polynomials_mono D.le_succ hP), perp⟩, by simp⟩
  have orthogonal (R) (hR : R ∈ polynomials V D) : ((unif (Perm V)).ex fun π => R π * Q π) = 0 := by
    rw [ex_unif, ← dotProduct, Submodule.mem_perp.1 hQ.2 R hR, zero_div]
  have mean : (unif (Perm V)).ex Q = 0 := by simpa using orthogonal _ (const_mem_polynomials 1)
  have := add_sq_le_mul (h P hP) (bias.ex_sq_le hβ hQ) h.nonneg (by positivity)
    (Law.ex_nonneg _ _ fun _ => sq_nonneg _) (Law.ex_nonneg _ _ fun _ => sq_nonneg _)
  simp only [add_sq (P _), Law.ex_add, mul_assoc (2 : ℝ), Law.ex_const_mul, orthogonal P hP, mean]
  linarith

end FeistelBeyondBirthday
