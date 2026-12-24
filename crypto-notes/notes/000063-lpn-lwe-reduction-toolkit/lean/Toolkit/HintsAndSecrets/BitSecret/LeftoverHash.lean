import Toolkit.HintsAndSecrets.FairBits
import Shared.Probability.LeftoverHash
/-!
# The leftover hash lemma for the inner product with a binary secret

Distinct binary secrets differ by `±1` in some entry, so `s ↦ ⟨z, s⟩` is a universal hash function over every ring. The
leftover hash lemma therefore applies. We need a form in which the test also sees a function of the secret, and pays
less for its likely values than for the others.
-/
namespace Toolkit.BitSecret
noncomputable section
open Classical Law Matrix Finset
variable {R n : Type} [CommRing R] [Finite R] [Fintype n] {σ : Law (n → R)}

/-- The inner product is a universal hash function on binary vectors. -/
theorem pr_collision {s s' : n → R} (binary : IsBinary s) (binary' : IsBinary s') (distinct : s ≠ s') :
    ((unif (n → R)).pr fun z => z ⬝ᵥ s = z ⬝ᵥ s') = 1 / Nat.card R := by
  obtain ⟨j, differ⟩ := Function.ne_iff.1 distinct
  have unit : (s j - s' j) * (s j - s' j) = 1 := by
    rcases binary j with h | h <;> rcases binary' j with h' | h' <;> simp_all
  have onto : Function.Surjective fun z : n → R => z ⬝ᵥ (s - s') := fun t =>
    ⟨Pi.single j (t * (s j - s' j)), by simp only [single_dotProduct, Pi.sub_apply, mul_assoc, unit, mul_one]⟩
  rw [← mass_unif' (0 : R), ← Cryptography.Noise.law_additive (fun _ _ => add_dotProduct _ _ _) onto]
  simp only [mass_def, pr_law, dotProduct_sub, sub_eq_zero]

/-- How well the test `f` tells `(z, ⟨z, s⟩)` from a uniform pair, for a fixed secret. -/
def bias (f : (n → R) → R → ℝ) (s : n → R) : ℝ := (unif (n → R)).ex fun z => f z (z ⬝ᵥ s) - (unif R).ex (f z)

/-- The leftover hash lemma, for one test. -/
theorem sq_ex_bias_le (binary : ∀ s ∈ σ.support, IsBinary s) {f : (n → R) → R → ℝ} (test : ∀ z t, 0 ≤ f z t ∧ f z t ≤ 1) :
    σ.ex (bias f) ^ 2 ≤ Nat.card R / 4 * σ.collision := by
  have := Fintype.ofFinite R
  have hash := ex_statDist_hash_sq_le (unif (n → R)) (fun z s => z ⬝ᵥ s) σ le_rfl fun s hs s' hs' distinct =>
    (pr_collision (binary s hs) (binary s' hs') distinct).trans_le (by simp)
  have seen : |σ.ex (bias f)| ≤ (unif (n → R)).ex fun z => statDist (σ.map (z ⬝ᵥ ·)) (unif R) := by
    unfold bias
    rw [ex_comm]
    refine (abs_ex_le _ _).trans (ex_mono _ fun z => ?_)
    rw [ex_sub, ex_const]
    exact (close_statDist (σ.map (z ⬝ᵥ ·)) (unif R)).abs_ex_sub_le (fun t => (test z t).1) fun t => (test z t).2
  rw [Nat.card_eq_fintype_card, ← sq_abs]
  linarith [pow_le_pow_left₀ (abs_nonneg _) seen 2]

/-- Positive weights whose sum is at most `1`. -/
structure Weights {V : Type} (μ : V → ℝ) : Prop where
  pos : ∀ v, 0 < μ v
  sum_le : ∀ T : Finset V, ∑ v ∈ T, μ v ≤ 1

theorem Weights.prod {V k : Type} [Fintype k] {μ : k → V → ℝ} (h : ∀ i, Weights (μ i)) :
    Weights fun v : k → V => ∏ i, μ i (v i) where
  pos v := prod_pos fun i _ => (h i).pos _
  sum_le T :=
    calc ∑ v ∈ T, ∏ i, μ i (v i)
      _ ≤ ∑ v ∈ Fintype.piFinset fun i => T.image (· i), ∏ i, μ i (v i) :=
        sum_le_sum_of_subset_of_nonneg (fun v hv => Fintype.mem_piFinset.2 fun i => mem_image.2 ⟨v, hv, rfl⟩)
          fun _ _ _ => prod_nonneg fun i _ => ((h i).pos _).le
      _ = ∏ i, ∑ x ∈ T.image (· i), μ i x := (prod_univ_sum _ μ).symm
      _ ≤ 1 := prod_le_one₀ (fun i _ => sum_nonneg fun x _ => ((h i).pos x).le) fun i _ => (h i).sum_le _

/-- The test may also see `view s`. Apply the lemma for each value of the view, and then the Cauchy-Schwarz inequality
with any weights `μ` on these values. -/
theorem leftover_hash_with_view {V : Type} (binary : ∀ s ∈ σ.support, IsBinary s) (view : (n → R) → V) {μ : V → ℝ}
    (weights : Weights μ) {f : V → (n → R) → R → ℝ} (test : ∀ v z t, 0 ≤ f v z t ∧ f v z t ≤ 1) :
    (σ.ex fun s => bias (f (view s)) s) ^ 2 ≤ σ.ex fun s => Nat.card R / 4 * σ.mass s * (μ (view s))⁻¹ := by
  have nonneg (v : V) (s : n → R) : 0 ≤ (Nat.card R : ℝ) / 4 * σ.mass s * (μ v)⁻¹ := by have := weights.pos v; positivity
  refine le_trans ?_ (mul_le_of_le_one_left (σ.const_le_ex fun s => nonneg _ s) (weights.sum_le (σ.map view).support))
  rw [← σ.ex_ex_cond view fun v => bias (f v), ← σ.ex_ex_cond view fun v s => Nat.card R / 4 * σ.mass s * (μ v)⁻¹,
    (σ.map view).ex_eq_sum_support, (σ.map view).ex_eq_sum_support]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun v _ => (weights.pos v).le)
    (fun v _ => mul_nonneg (mass_nonneg _ _) (const_le_ex _ (nonneg v))) fun v seen => ?_
  have possible : 0 < σ.pr (view · = v) := (mass_pos seen :)
  have hash := sq_ex_bias_le (fun s hs => binary s (σ.support_cond_subset (view · = v) hs)) (test v)
  have collides : (σ.cond (view · = v)).collision ≤ (σ.cond (view · = v)).ex σ.mass / σ.pr (view · = v) := by
    rw [← ex_div_const]
    exact ex_mono _ fun s => pr_cond_le possible (· = s)
  have := weights.pos v
  rw [mass_map, mul_pow, ex_mul_const, ex_const_mul]
  calc _ ≤ σ.pr (view · = v) ^ 2 * (Nat.card R / 4 * ((σ.cond (view · = v)).ex σ.mass / σ.pr (view · = v))) :=
        mul_le_mul_of_nonneg_left (hash.trans (by gcongr)) (sq_nonneg _)
    _ = _ := by field_simp

end
end Toolkit.BitSecret
