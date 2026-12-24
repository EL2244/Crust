import GowersFour.Marton.Endgame
import GowersFour.Marton.Compactness
import GowersFour.Background.Entropy
/-!
# The entropic polynomial Freiman–Ruzsa theorem (Theorem 5.2)

This is Marton's conjecture, a theorem of Gowers, Green, Manners and Tao that the paper cites. We minimize the
multidistance plus a small multiple of the distance from `X`. The minimizer is stuck, so its multidistance is zero, so
it consists of uniform distributions on cosets. The constant `500 p⁵` is cruder than their `O(p³)`.
-/

noncomputable section

open BigOperators Law

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]

/-- Each of the `μ i` has nearly as much entropy as their sum. -/
theorem entropy_sum_le (μ : ZMod p → Law G) (i : ZMod p) : (∑ i, μ i).entropy ≤ (μ i).entropy + p * multiDist μ := by
  have := Finset.single_le_sum (f := fun i => (∑ i, μ i).entropy - (μ i).entropy)
    (fun i hi => sub_nonneg.2 (entropy_le_sum μ hi)) (Finset.mem_univ i)
  rwa [← Fintype.card_mul_expect, ZMod.card, Finset.expect_sub_distrib, Fintype.expect_const, sub_le_iff_le_add'] at this

theorem growth_le_multiDist (μ : ZMod p → Law G) (i j : ZMod p) : growth (μ i) (μ j) ≤ 2 * p * multiDist μ := by
  unfold growth
  obtain rfl | ne := eq_or_ne i j
  · have other := entropy_le_add_left (μ (i + 1)) (μ i + μ i)
    rw [← add_assoc] at other
    linarith [entropy_add_add_le (μ (i + 1)) (μ i) (μ i), entropy_add_le_sum μ (show i + 1 ≠ i by simp),
      entropy_sum_le μ i, entropy_sum_le μ (i + 1)]
  · linarith [entropy_add_le_sum μ ne, entropy_sum_le μ i, mul_nonneg (prime_pos (p := p)).le (multiDist_nonneg μ)]

variable [Module (ZMod p) G] [Finite G]

/-- The exact case: a distribution at distance zero from itself is uniform on a coset of the space of its periods. -/
theorem exists_subspace_of_ruzsaDist_self {μ : Law G} (h : d[μ ; μ] ≤ 0) :
    ∃ H : Submodule (ZMod p) G, d[μ ; uniformOn H] ≤ 0 := by
  have indep : (μ.prod μ).Indep (fun w => w.1 + -w.2) Prod.snd := by
    refine entropy_pair_eq_add_iff.1 (le_antisymm (entropy_pair_le _ _ _) ?_)
    rw [(μ.prod μ).entropy_map_congr (fun w => (w.1 + -w.2, w.2)) fun w => w, Law.map_id, entropy_prod, prod_map_snd]
    unfold ruzsaDist at h
    exact add_le_add (show (μ + -μ).entropy ≤ _ by linarith) le_rfl
  have shift {b : G} (hb : b ∈ μ.support) (a : G) : μ.mass (a + b) = (μ + -μ).mass a := by
    refine mul_right_cancel₀ (mass_pos hb).ne' ((mass_prod μ μ (a + b, b)).symm.trans ?_)
    refine Eq.trans (pr_congr _ (by grind [add_neg_eq_iff_eq_add])) ((indep_iff.1 indep a b).trans ?_)
    exact congrArg (fun ν : Law G => (μ + -μ).mass a * ν.mass b) (prod_map_snd μ μ)
  let H : Submodule (ZMod p) G := AddSubgroup.toZModSubmodule p
    { carrier := {v | Function.Periodic μ.mass v}
      zero_mem' := Function.periodic_with_period_zero _
      add_mem' := Function.Periodic.add_period
      neg_mem' := Function.Periodic.neg }
  have invariant : μ + -uniformOn H = μ := by
    rw [add_comm]
    refine ext_mass fun x => Eq.trans ((uniformOn H).ex_congr_support fun v hv => ?_) (ex_const (uniformOn H) _)
    exact (μ.pr_congr (E := fun y => -v + y = x) (by grind)).trans (mem_support_uniformOn.1 hv x)
  have coset := entropy_le_add_dim μ (fun x => x) (fun _ => ()) H fun a ha b hb _ x => by
    rw [show x + (a - b) = x - b + a by abel, shift ha, ← shift hb, sub_add_cancel]
  rw [Law.map_id, Law.map_const, entropy_pure] at coset
  exact ⟨H, by rw [ruzsaDist, invariant, entropy_uniformOn]; linarith⟩

/-- The constant `C₁` of the paper. -/
def martonConstant (p : ℕ) : ℝ := 500 * p ^ 5

theorem martonConstant_nonneg (p : ℕ) : 0 ≤ martonConstant p := by unfold martonConstant; positivity

/-- **Theorem 5.2.** A random variable that is near another in the Ruzsa distance is near a subspace. -/
theorem polynomial_freiman_ruzsa (X Y : Law G) :
    ∃ H : Submodule (ZMod p) G, d[X ; uniformOn H] ≤ martonConstant p * d[X ; Y] := by
  have p0 := prime_pos (p := p)
  have p1 := (one_lt_prime (p := p)).le
  obtain ⟨η, pos, slow, rate⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 162 * p ^ 4 * η = 1 :=
    ⟨(162 * p ^ 4)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith [one_le_pow₀ (n := 4) p1]),
      mul_inv_cancel₀ (by positivity)⟩
  have continuous : Continuous fun μ : ZMod p → Law G => multiDist μ + η * 𝔼 i, d[μ i ; X] := by
    simp only [multiDist, ruzsaDist, Finset.expect_eq_sum_div_card]
    fun_prop
  obtain ⟨μ, -, best⟩ := isCompact_univ.exists_isMinOn ⟨0, trivial⟩ continuous.continuousOn
  rw [isMinOn_univ_iff] at best
  have nonneg := mul_nonneg p0.le (multiDist_nonneg μ)
  have entropies (i j) : (μ j).entropy ≤ (μ i).entropy + p * multiDist μ :=
    (entropy_le_sum μ (Finset.mem_univ j)).trans (entropy_sum_le μ i)
  have near (i j) : d[μ i ; -μ j] ≤ 3 * p * multiDist μ := by
    linarith [ruzsaDist_neg (μ i) (μ j), growth_le_multiDist μ j i, entropies i j]
  have self (i) : d[μ i ; μ i] ≤ 3 * p * multiDist μ := by
    have triangle := ruzsaDist_triangle (μ i) (-μ (i + 1)) (μ i)
    rw [ruzsaDist_comm (-_), ruzsaDist_neg, growth] at triangle
    linarith [entropy_add_le_sum μ (show i + 1 ≠ i by simp), entropy_sum_le μ i, entropy_sum_le μ (i + 1)]
  have stuck : Stuck μ (μ 0) (3 * p * multiDist μ) η := by
    refine ⟨pos.le, self 0, fun i => by linarith [growth_le_multiDist μ 0 i], fun i => by linarith [entropies i 0],
      fun ν => ?_⟩
    have moved : 𝔼 i, d[ν i ; X] ≤ 𝔼 i, (d[ν i ; -μ 0] + 3 * p * multiDist μ + d[μ i ; X]) := by
      gcongr with i
      linarith [ruzsaDist_triangle (ν i) (μ i) X, ruzsaDist_triangle (ν i) (-μ 0) (μ i), ruzsaDist_comm (μ i) (-μ 0),
        near i 0]
    simp only [Finset.expect_add_distrib, Fintype.expect_const] at moved
    linarith [best ν, mul_le_mul_of_nonneg_left moved pos.le]
  have zero : multiDist μ = 0 := by
    linarith [stuck.multiDist_le slow, multiDist_nonneg μ, congrArg (· * multiDist μ) rate]
  obtain ⟨i, -, typical⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty (le_refl (𝔼 i, d[μ i ; X]))
  obtain ⟨H, coset⟩ := exists_subspace_of_ruzsaDist_self (p := p) ((self i).trans_eq (by rw [zero, mul_zero]))
  have start : η * (𝔼 i, d[μ i ; X]) ≤ η * (486 * p ^ 5 * d[X ; Y] + d[X ; X]) := by
    have := best fun _ => X
    rw [Fintype.expect_const] at this
    linarith [multiDist_const_le (p := p) X Y, congrArg (· * (p * d[X ; Y])) rate]
  refine ⟨H, ?_⟩
  unfold martonConstant
  linarith [typical.trans (le_of_mul_le_mul_left start pos), ruzsaDist_triangle X (μ i) (uniformOn H),
    ruzsaDist_comm X (μ i), ruzsaDist_triangle X Y X, ruzsaDist_comm X Y, ruzsaDist_nonneg X Y,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 5) p1) (ruzsaDist_nonneg X Y)]

end GowersFour
