import Shared.Probability.Basic
import Shared.Probability.Divergence.Hellinger
import Shared.Probability.Divergence.Information
import Shared.Probability.Entropy.Families

/-!
# What little information implies (Lemma A.6)

If two variables have little mutual information, then one of them may be replaced by an independent sample. The additive
error is linear in the information, so this says something even about events of very small probability. Likewise, many
variables are nearly independent if each has little information about the others.
-/

noncomputable section
namespace Garbling.Blind
open Classical Real

variable {Ω α β γ ι : Type} {ξ δ : ℝ}

theorem le_of_sq_sqrt_sub_le {a b Δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (√a - √b) ^ 2 ≤ Δ) (pos : 0 < ξ) (le : ξ ≤ 1) :
    a ≤ (1 + ξ) * b + 2 / ξ * Δ := by
  rw [← sq_sqrt ha, ← sq_sqrt hb]
  generalize √a = x, √b = y at h
  have : x ^ 2 - (1 + ξ) * y ^ 2 ≤ 2 * Δ / ξ := by
    rw [le_div_iff₀ pos]
    nlinarith [sq_nonneg (x - y - ξ * y), mul_nonneg (sub_nonneg.2 le) (sq_nonneg (x - y))]
  rw [div_mul_eq_mul_div]
  linarith

/-- Each of `a` and `b` is at most `1 + ξ` times the other, plus `2 Δ / ξ`. -/
def Comparable (ξ Δ a b : ℝ) : Prop := a ≤ (1 + ξ) * b + 2 / ξ * Δ ∧ b ≤ (1 + ξ) * a + 2 / ξ * Δ

theorem Comparable.ex (μ : Law α) {Δ a b : α → ℝ} (h : ∀ i, Comparable ξ (Δ i) (a i) (b i)) :
    Comparable ξ (μ.ex Δ) (μ.ex a) (μ.ex b) := by
  simp only [Comparable, ← Law.ex_const_mul, ← Law.ex_add]
  exact ⟨μ.ex_mono fun i => (h i).1, μ.ex_mono fun i => (h i).2⟩

theorem Comparable.mono {Δ Δ' a b : ℝ} (h : Comparable ξ Δ a b) (pos : 0 < ξ) (le : Δ ≤ Δ') : Comparable ξ Δ' a b := by
  have : 2 / ξ * Δ ≤ 2 / ξ * Δ' := mul_le_mul_of_nonneg_left le (by positivity)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Lemma A.6(a).** Replacing `G` by a sample that is independent of `Y` hardly changes the mean of a test. The square
roots of the two means differ by at most the Hellinger distance. -/
theorem comparable_of_mutualInfo (μ : Law Ω) (Y : Ω → α) (G : Ω → β) {φ : α → β → ℝ} (h0 : ∀ y g, 0 ≤ φ y g)
    (h1 : ∀ y g, φ y g ≤ 1) (pos : 0 < ξ) (le : ξ ≤ 1) :
    Comparable ξ (μ.mutualInfo Y G) (μ.ex fun ω => φ (Y ω) (G ω)) (μ.ex fun ω => μ.ex fun ω' => φ (Y ω) (G ω')) := by
  have key : (√(μ.ex fun ω => φ (Y ω) (G ω)) - √(μ.ex fun ω => μ.ex fun ω' => φ (Y ω) (G ω'))) ^ 2 ≤
      μ.mutualInfo Y G := by
    refine (sq_sqrt_ex_sub_le_hellingerSq (μ.map fun ω => (Y ω, G ω)) ((μ.map Y).prod (μ.map G))
      (φ := fun w => φ w.1 w.2) (fun _ => h0 _ _) fun _ => h1 _ _).trans ?_
    refine (two_mul_hellingerSq_le_klDiv (μ.support_subset_prod_marginals Y G)).trans ?_
    rw [klDiv_joint_eq_mutualInfo]
    exact mul_le_of_le_one_left (μ.mutualInfo_nonneg Y G) (by linarith [log_two_lt_d9])
  have a0 := μ.ex_nonneg (fun ω => φ (Y ω) (G ω)) fun _ => h0 _ _
  have b0 := μ.ex_nonneg (fun ω => μ.ex fun ω' => φ (Y ω) (G ω')) fun _ => μ.ex_nonneg _ fun _ => h0 _ _
  exact ⟨le_of_sq_sqrt_sub_le a0 b0 key pos le, le_of_sq_sqrt_sub_le b0 a0 (by nlinarith [key]) pos le⟩

/-- Given `F`, the variable `G` may be replaced by a fresh sample that is independent of `Y`. -/
theorem comparable_of_condMutualInfo (μ : Law Ω) (Y : Ω → α) (G : Ω → β) (F : Ω → γ) {φ : γ → α → β → ℝ}
    (h0 : ∀ f y g, 0 ≤ φ f y g) (h1 : ∀ f y g, φ f y g ≤ 1) (pos : 0 < ξ) (le : ξ ≤ 1) :
    Comparable ξ (μ.condMutualInfo Y G F) (μ.ex fun ω => φ (F ω) (Y ω) (G ω))
      (μ.ex fun ω => (μ.cond (F · = F ω)).ex fun ω' => φ (F ω) (Y ω) (G ω')) := by
  rw [Law.condMutualInfo_eq_ex, ← μ.ex_ex_cond F fun f ω => φ f (Y ω) (G ω),
    ← μ.ex_ex_cond F fun f ω => (μ.cond (F · = f)).ex fun ω' => φ f (Y ω) (G ω')]
  exact Comparable.ex _ fun f => comparable_of_mutualInfo _ Y G (h0 f) (h1 f) pos le

/-! ## Many variables -/

/-- **Lemma A.6(c).** A joint law is close to the product of its marginals if it has nearly as much entropy. The bound
`δ + Δ / δ` stands in for `√Δ`. -/
theorem close_pi_marginals [Fintype ι] (ρ : Law (ι → α)) (pos : 0 < δ) :
    Close (δ + (∑ i, (ρ.map (· i)).entropy - ρ.entropy) / δ) ρ (Law.pi fun i => ρ.map (· i)) := by
  have nats {β : Type} (μ : Law β) : log 2 * μ.entropy = -μ.ex fun a => log (μ.mass a) := by
    rw [mul_comm, Law.entropy_mul_log_two, Law.ex_neg]
  have kl : klDiv ρ (Law.pi fun i => ρ.map (· i)) = log 2 * (∑ i, (ρ.map (· i)).entropy - ρ.entropy) := by
    simp only [klDiv_pi_right_eq_sub ρ.support_subset_pi_marginals, mul_sub, Finset.mul_sum, nats, Law.ex_map,
      Finset.sum_neg_distrib, neg_sub_neg]
  have small := (pinsker ρ.support_subset_pi_marginals).trans <| kl.trans_le <|
    mul_le_of_le_one_left (sub_nonneg.2 ρ.entropy_le_sum_marginals) (by linarith [log_two_lt_d9])
  refine (close_statDist _ _).mono ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ pos]
  generalize statDist ρ _ = x at small ⊢
  linarith [sq_nonneg (x - δ), sq_nonneg x, sq_nonneg δ]

/-- If, given `F`, each variable has little information about any set of the others, then they are nearly
independent. -/
theorem close_pi_of_condMutualInfo [Fintype ι] (μ : Law Ω) (X : ι → Ω → α) (F : Ω → γ) {c : ι → ℝ} (pos : 0 < δ)
    (h : ∀ j (S : Finset ι), j ∉ S → μ.condMutualInfo (fun ω (i : S) => X i ω) (X j) F ≤ c j) :
    Close (δ + (∑ j, c j) / δ) (μ.map fun ω => (F ω, fun i => X i ω))
      (μ.bind fun ω => (Law.pi fun i => (μ.cond (F · = F ω)).map (X i)).map (F ω, ·)) := by
  have chain (S : Finset ι) :
      ∑ i ∈ S, μ.condEntropy (X i) F - μ.condEntropy (fun ω (i : S) => X i ω) F ≤ ∑ i ∈ S, c i := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rw [Law.condEntropy_restrict_empty]; norm_num
    | insert j S hj ih =>
      have := h j S hj
      rw [Law.condMutualInfo_comm, Law.condMutualInfo] at this
      rw [Law.condEntropy_restrict_insert, Finset.sum_insert hj, Finset.sum_insert hj]
      linarith
  have total := chain Finset.univ
  rw [Law.condEntropy_restrict_univ] at total
  have close := Close.bind_ex (μ.map F) fun f =>
    (close_pi_marginals ((μ.cond (F · = f)).map fun ω i => X i ω) pos).map (f, ·)
  have left : ((μ.map F).bind fun f => ((μ.cond (F · = f)).map fun ω i => X i ω).map (f, ·)) =
      μ.map fun ω => (F ω, fun i => X i ω) := Law.ext' fun φ => μ.ex_ex_cond F fun f ω => φ (f, fun i => X i ω)
  rw [left] at close
  refine Close.mono close ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_sub, Law.ex_sum]
  simp only [Law.condEntropy_eq_ex] at total
  have := div_le_div_of_nonneg_right total pos.le
  exact add_le_add le_rfl this

end Garbling.Blind
