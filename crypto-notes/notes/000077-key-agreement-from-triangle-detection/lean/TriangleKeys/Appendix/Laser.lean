import TriangleKeys.Appendix.Hashing
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Entropy.Shannon

/-!
# One step of the laser method (Lemma A.2)

Each of `N` factors is a graded tensor of one of finitely many *kinds,* and each kind has a distribution on its components.
Setting variables to zero leaves a direct sum of about `2 ^ η` products of components, where `η` is the least of the total
entropies of the three marginals.

The paper's good triples have exactly prescribed frequencies. Here they are the *typical* ones, along which finitely many
sums are close to their means, so that there is nothing to round. The paper asks for distributions of maximum entropy. Here
they are assumed to have the product form from which the paper derives that property.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Filter Finset Real

variable {K Test α : Type} [Fintype Test] {N : ℕ} {ε : ℝ}

/-! ## Typical sequences -/

/-- The sum of `φ` along the sequence `x` is within `ε N` of its mean. -/
def Typical (μ : K → Law α) (kind : Fin N → K) (ε : ℝ) (φ : K → α → ℝ) (x : Fin N → α) : Prop :=
  |∑ t, φ (kind t) (x t) - ∑ t, (μ (kind t)).ex (φ (kind t))| ≤ ε * N

theorem Typical.le_sum {μ : K → Law α} {kind : Fin N → K} {φ : K → α → ℝ} {x : Fin N → α} {mean : ℝ}
    (typical : Typical μ kind ε φ x) (le : mean ≤ ∑ t, (μ (kind t)).ex (φ (kind t))) :
    mean - ε * N ≤ ∑ t, φ (kind t) (x t) := by
  linarith [(abs_le.1 typical).1]

/-- The weak law of large numbers, by Chebyshev's inequality. -/
theorem half_le_pr_typical (kinds : Finset K) (μ : K → Law α) (φ : Test → K → α → ℝ) (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ kind : Fin N → K, (∀ t, kind t ∈ kinds) →
      1 / 2 ≤ (Law.pi fun t => μ (kind t)).pr fun x => ∀ i, Typical μ kind ε (φ i) x := by
  let spread (i : Test) := ∑ k ∈ kinds, (μ k).variance (φ i k)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ∑ i, spread i / ε ^ 2),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with N large positive kind mem
  set P := Law.pi fun t => μ (kind t)
  have one (i : Test) : (P.pr fun x => ¬Typical μ kind ε (φ i) x) ≤ spread i / ε ^ 2 / N := by
    have chebyshev := P.chebyshev (fun x => ∑ t, φ i (kind t) (x t)) (mul_pos pos positive)
    rw [Law.ex_pi_sum _ _ fun t => φ i (kind t), Law.variance_pi_sum _ _ fun t => φ i (kind t)] at chebyshev
    have total : ∑ t, (μ (kind t)).variance (φ i (kind t)) ≤ N * spread i := by
      simpa using sum_le_card_nsmul univ _ (spread i) fun t _ =>
        single_le_sum (fun k _ => (μ k).variance_nonneg (φ i k)) (mem t)
    refine ((P.pr_mono fun x atypical => (not_le.1 atypical).le).trans chebyshev).trans ?_
    exact (div_le_div_of_nonneg_right total (sq_nonneg _)).trans_eq (by field_simp)
  have fails := (P.pr_exists_le _).trans (sum_le_sum fun i _ => one i)
  rw [P.pr_congr fun _ => not_forall.symm, Law.pr_not, ← sum_div] at fails
  linarith [(div_le_iff₀ positive).2 (show ∑ i, spread i / ε ^ 2 ≤ 1 / 2 * N by linarith)]

/-! ## The laser step -/

/-- **Step 1.** Remove the sequences that occur in no good triple. If the remaining triples have nearly equal probabilities,
then probabilities count them, and a good triple overlaps only a fraction `2 ^ (-η)` of them. -/
theorem exists_direct_of_flat (pos : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ (P : Law (Triple N)) (good : Finset (Triple N)) (c slack η : ℝ), Graded P.support → good ⊆ P.support →
      1 / 2 ≤ P.pr (· ∈ good) → (∀ y ∈ P.support, (∀ j, ∃ x ∈ good, Overlap j x y) → |logb 2 (P.mass y) - c| ≤ slack) →
      (∀ x ∈ good, ∀ j, P.pr (Overlap j x) ≤ 2 ^ (-η)) →
        ∃ S ⊆ good, IsDirect P.support S ∧ (2 : ℝ) ^ (η - 2 * slack - ε * N - 1) ≤ #S := by
  filter_upwards [exists_direct pos] with N hashing P good c slack η graded subset likely flat rare
  let remaining := {y ∈ P.support | ∀ j, ∃ x ∈ good, Overlap j x y}
  have remains : good ⊆ remaining := fun x mem => mem_filter.2 ⟨subset mem, fun _ => ⟨x, mem, fun _ => rfl⟩⟩
  have mass (y) (mem : y ∈ remaining) : 2 ^ (c - slack) ≤ P.mass y ∧ P.mass y ≤ 2 ^ (c + slack) := by
    obtain ⟨possible, overlaps⟩ := mem_filter.1 mem
    rw [← le_logb_iff_rpow_le one_lt_two (Law.mass_pos possible), ← logb_le_iff_le_rpow one_lt_two (Law.mass_pos possible)]
    obtain ⟨lower, upper⟩ := abs_le.1 (flat y possible overlaps)
    exact ⟨by linarith, by linarith⟩
  have few (x) (mem : x ∈ good) (j) : #{y ∈ remaining | Overlap j x y} ≤ (2 : ℝ) ^ (-η - (c - slack)) := by
    rw [rpow_sub two_pos (-η), le_div_iff₀ (by positivity), ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun y hy => (mass y (mem_filter.1 hy).1).1).trans ?_
    rw [← Law.pr_mem]
    exact (P.pr_mono fun y hy => (mem_filter.1 hy).2).trans (rare x mem j)
  obtain ⟨S, inGood, direct, many⟩ := hashing remaining good _
    (fun t => (graded t).imp fun _ => And.imp_right fun total y mem => total y (mem_filter.1 mem).1) remains few
  refine ⟨S, inGood, fun y possible x overlaps =>
    direct y (mem_filter.2 ⟨possible, fun j => ⟨x j, inGood (overlaps j).1, (overlaps j).2⟩⟩) x overlaps, ?_⟩
  rw [show η - 2 * slack - ε * N - 1 = -1 - (ε * N + (-η - (c - slack)) + (c + slack)) by ring, rpow_sub two_pos (-1),
    div_le_iff₀ (by positivity), rpow_add two_pos _ (c + slack), rpow_add two_pos (ε * N), rpow_neg_one, ← one_div]
  calc 1 / 2 ≤ ∑ x ∈ good, P.mass x := likely.trans_eq (P.pr_mem good)
    _ ≤ #good * 2 ^ (c + slack) := by simpa using sum_le_card_nsmul _ _ _ fun x mem => (mass x (remains mem)).2
    _ ≤ _ := (mul_le_mul_of_nonneg_right many (by positivity)).trans_eq (by ring)

/-- A distribution on the components of a graded tensor of degree at most 4, whose logarithm is a sum of three functions of
one level each. By Gibbs' inequality, it has the largest entropy that its marginals allow. -/
structure IsGibbs (μ : Law Levels) : Prop where
  graded : ∃ d ≤ 4, ∀ e ∈ μ.support, ∑ j, e j = d
  potentials : ∃ p : Fin 3 → ℕ → ℝ, ∀ e ∈ μ.support, logb 2 (μ.mass e) = ∑ j, p j (e j)

/-- **Lemma A.2.** There is a direct sum of `2 ^ (η - o(N))` terms, all of which are typical for any given functions
`φ i`. -/
theorem laser (kinds : Finset K) {μ : K → Law Levels} (gibbs : ∀ k, IsGibbs (μ k)) (φ : Test → K → Levels → ℝ)
    (pos : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ (kind : Fin N → K) (η : ℝ), (∀ t, kind t ∈ kinds) →
      (∀ j, η ≤ ∑ t, ((μ (kind t)).map (· j)).entropy) →
        let all := (Law.pi fun t => μ (kind t)).support
        ∃ S ⊆ all, IsDirect all S ∧ (2 : ℝ) ^ (η - 9 * (ε * N)) ≤ #S ∧ ∀ x ∈ S, ∀ i, Typical μ kind ε (φ i) x := by
  classical
  choose p potentials using fun k => (gibbs k).potentials
  -- A good triple is also typical for the three potentials, and for the information in each of its three sequences.
  let information (j : Fin 3) (k : K) (e : Levels) := -logb 2 ((μ k).pr (· j = e j))
  let tests := Sum.elim φ (Sum.elim (fun j k (e : Levels) => p k j (e j)) information)
  filter_upwards [half_le_pr_typical kinds μ tests pos, exists_direct_of_flat pos,
    (tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop 1] with N likely step long kind η mem entropy
  set P := Law.pi fun t => μ (kind t)
  let good := {x ∈ P.support | ∀ i, Typical μ kind ε (tests i) x}
  have graded : Graded P.support := fun t => (gibbs (kind t)).graded.imp fun _ => And.imp_right fun total x possible =>
    (Fin.sum_univ_three _).symm.trans (total _ (Law.mem_support_pi.1 possible t))
  have flat (y) (possible : y ∈ P.support) (overlaps : ∀ j, ∃ x ∈ good, Overlap j x y) :
      |logb 2 (P.mass y) - ∑ j, ∑ t, (μ (kind t)).ex fun e => p (kind t) j (e j)| ≤ 3 * (ε * N) := by
    rw [Law.mem_support_pi] at possible
    rw [Law.mass_pi, logb_prod _ _ fun t _ => Law.mem_support.1 (possible t),
      sum_congr rfl fun t _ => potentials _ _ (possible t), sum_comm, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (ε * N) fun j _ => ?_).trans_eq (by simp))
    obtain ⟨x, inGood, overlap⟩ := overlaps j
    simp only [overlap _]
    exact (mem_filter.1 inGood).2 (.inr (.inl j))
  have rare (x) (inGood : x ∈ good) (j) : P.pr (Overlap j x) ≤ 2 ^ (-(η - ε * N)) := by
    have informative : η - ε * N ≤ ∑ t, information j (kind t) (x t) :=
      ((mem_filter.1 inGood).2 (.inr (.inr j))).le_sum
        ((entropy j).trans_eq (sum_congr rfl fun _ _ => Law.entropy_map_eq_ex ..))
    calc P.pr (Overlap j x) = ∏ t, (μ (kind t)).pr (· j = x t j) := Law.pr_pi_forall _ fun t (e : Levels) => e j = x t j
      _ ≤ ∏ t, (2 : ℝ) ^ (-information j (kind t) (x t)) :=
          Finset.prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun t _ => by simpa [information] using le_rpow_logb one_lt_two _
      _ ≤ 2 ^ (-(η - ε * N)) := by
          rw [← rpow_sum_of_pos two_pos, sum_neg_distrib]
          exact rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg informative)
  obtain ⟨S, inGood, direct, many⟩ := step P good _ _ _ graded (filter_subset ..)
    ((likely kind mem).trans (P.pr_mono_support fun _ possible typical => mem_filter.2 ⟨possible, typical⟩)) flat rare
  exact ⟨S, inGood.trans (filter_subset ..), direct, (rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans many,
    fun x inS i => (mem_filter.1 (inGood inS)).2 (.inl i)⟩

end TriangleKeys.Appendix
