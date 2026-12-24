import LatticeGap.Problems.NoRadius
import LatticeGap.Problems.Perturbation
import LatticeGap.Sampling.Gaussian
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.GrowthTactic
/-!
# Approximating the minimum distance (Corollary 11.5(iii))

This is the reduction of Peikert and of Lyubashevsky and Micciancio. We perturb a lattice point by a random vector of
length `O(d √(n / log n))` and ask the decoder to undo the perturbation. If the lattice has no short vectors, it
succeeds. If there is a lattice vector `v` of length at most `d`, then the perturbations `x` and `x + v` give the same
target, and the decoder must fail on one of them.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter Finset Matrix Real

/-! ## A perturbed lattice point -/

namespace IntBasis
variable (B : IntBasis) (K : ℕ) (x : Fin B.dim → ℤ)

/-- The coordinates of the lattice point that is perturbed. They are chosen so that the target lies in the
parallelepiped of the basis, and so reveals `x / K` only modulo the lattice. -/
def origin (i : Fin B.rank) : ℤ := -⌊B.coordinates x i / K⌋

/-- That lattice point, plus the projection of `x / K`. -/
def perturbed (j : Fin B.dim) : Binary ℚ := ⟨(B.point (B.origin K x) j).val + B.project x j / K⟩

theorem dist_origin : dist (Target.mk B (B.perturbed K x)).position (toReal (B.point (B.origin K x))) =
    √(∑ j, B.project x j ^ 2 : ℚ) / K := by
  rw [Target.dist_toReal]
  simp [Target.sqDist, perturbed, div_pow, ← sum_div, sqrt_div' _ (sq_nonneg (K : ℝ))]

variable {K}

theorem origin_add (hK : 0 < K) (z : Fin B.rank → ℤ) :
    B.origin K (x + fun j => (B.point (fun i => K * z i) j).val) = B.origin K x - z := funext fun i => by
  rw [origin, coordinates_add_point, add_div, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ (by positivity),
    Int.floor_add_intCast, neg_add']
  rfl

theorem perturbed_add (hK : 0 < K) (z : Fin B.rank → ℤ) :
    B.perturbed K (x + fun j => (B.point (fun i => K * z i) j).val) = B.perturbed K x := funext fun j => by
  rw [perturbed, perturbed, B.origin_add x hK, project_add_point]
  simp only [point, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, add_div, mul_div_cancel_left₀ _ (by positivity : (K : ℚ) ≠ 0), sub_add_add_cancel]

end IntBasis

/-! ## One trial -/

section
variable (A : ∀ t : Target, Law (Fin t.basis.dim → Binary ℤ)) (B : IntBasis) (K σ : ℕ)

/-- One trial. It says `true` if the perturbation is short, and the decoder `A` nevertheless fails to undo it. -/
def gapTrial : Law Bool :=
  (perturbation B.dim B.rank σ).bind fun x => (A ⟨B, B.perturbed K x⟩).map fun y : Fin B.dim → Binary ℤ =>
    ∑ j, B.project x j ^ 2 ≤ 81 * B.rank * σ ^ 2 ∧ y ≠ B.point (B.origin K x)

variable {B K σ}

/-- If there is a short lattice vector, any decoder fails noticeably often. -/
theorem le_pr_gapTrial (hK : 0 < K) (rank : 2 ^ K ^ 2 ≤ B.rank) (short : minDist B.lattice ≤ σ) :
    1 / 4 ≤ (B.rank + 1) * (gapTrial A B K σ).pr (· = true) := by
  have small : K ^ 2 < B.rank := Nat.lt_two_pow_self.trans_le rank
  obtain ⟨z, hz, shortest⟩ := B.exists_shortest (by omega)
  have hσ : 0 < σ := mod_cast (B.one_le_minDist (by omega)).trans short
  have length : ∑ j, ((B.point (fun i => K * z i) j).val : ℝ) ^ 2 ≤ (K ^ 2 : ℕ) * σ ^ 2 := by
    refine (norm_toReal_sq (B.point fun i => K * z i)).ge.trans ?_
    rw [B.point_eq_smul (z := z) (c := K) (by simp), norm_smul, mul_pow, norm_eq_abs, sq_abs, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (shortest ▸ short) 2) (sq_nonneg _)
  simp only [gapTrial, Law.pr_bind, Law.pr_map, decide_eq_true_eq]
  refine le_ex_perturbation (P := fun j k => B.projector j k) hσ rank (mod_cast B.sum_projector_sq.le) length
    (fun _ => Law.pr_nonneg _ _) fun x hx => ?_
  -- Both perturbations are short.
  have first : ∑ j, B.project x j ^ 2 ≤ 32 * B.rank * σ ^ 2 := by
    rw [← Rat.cast_le (K := ℝ)]
    simpa [B.project_eq] using hx
  have length : ∑ j, ((B.point (fun i => K * z i) j).val : ℚ) ^ 2 ≤ B.rank * σ ^ 2 := by
    rw [← Rat.cast_le (K := ℝ)]
    simpa using length.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 small.le) (sq_nonneg _))
  have second : ∑ j, B.project (x + fun j => (B.point (fun i => K * z i) j).val) j ^ 2 ≤
      2 * ∑ j, B.project x j ^ 2 + 2 * ∑ j, ((B.point (fun i => K * z i) j).val : ℚ) ^ 2 := by
    simp only [B.project_add_point, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by linarith [sq_nonneg (B.project x j - (B.point (fun i => K * z i) j).val)]
  have : (0 : ℚ) ≤ B.rank * σ ^ 2 := by positivity
  -- They give the same target, but call for different answers.
  rw [B.perturbed_add x hK, B.origin_add x hK]
  refine le_trans (by simp) (Law.pr_le_add _ (E := fun _ => True) fun y _ => ?_)
  obtain rfl | ne := eq_or_ne y (B.point (B.origin K x))
  · refine .inr ⟨by linarith, fun h => hz (funext fun i => ?_)⟩
    simpa using B.eq_mul_of_point_eq_smul ((congrArg toReal h.symm).trans (one_smul ℝ _).symm) i
  · exact .inl ⟨by linarith, ne⟩

/-- If there is no short lattice vector, a trial says `true` only when the decoder errs on a proper instance. -/
theorem pr_gapTrial_le {γ δ : ℝ} (hγ : 2 ≤ γ) (hδ : 0 ≤ δ) (sparse : γ * (9 * √B.rank * σ / K) < minDist B.lattice)
    (decodes : ∀ p, (Target.mk B p).IsWithin (minDist B.lattice / γ) →
      1 - (A ⟨B, p⟩).pr (Target.mk B p).IsClosest ≤ δ) : (gapTrial A B K σ).pr (· = true) ≤ δ := by
  simp only [gapTrial, Law.pr_bind, Law.pr_map, decide_eq_true_eq]
  refine Law.ex_le_const _ fun x => ?_
  by_cases short : ∑ j, B.project x j ^ 2 ≤ 81 * B.rank * σ ^ 2
  · have near :
        γ * dist (Target.mk B (B.perturbed K x)).position (toReal (B.point (B.origin K x))) < minDist B.lattice := by
      rw [B.dist_origin]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (sqrt_le_iff.2 ⟨by positivity, ?_⟩) K.cast_nonneg) (by linarith)) sparse
      rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
      exact (Rat.cast_le.2 short).trans_eq (by push_cast; ring)
    refine le_trans ?_ (decodes (B.perturbed K x) ⟨_, B.point_mem _, (le_div_iff₀' (by linarith)).2 near.le⟩)
    rw [← Law.pr_not]
    exact Law.pr_mono _ fun y wrong closest => wrong.2 <|
      closest.eq (B.point_mem _) ((mul_le_mul_of_nonneg_right hγ dist_nonneg).trans_lt near)
  · simpa [short] using hδ

end

/-! ## The whole test -/

/-- The perturbation is divided by this number, which is about `√(log n)`. -/
def shrinkage (n : ℕ) : ℕ := n.log2.sqrt

theorem shrinkage_spec {n : ℕ} (hn : 2 ≤ n) :
    0 < shrinkage n ∧ 2 ^ shrinkage n ^ 2 ≤ n ∧ 0 < √(logb 2 n) ∧ √(logb 2 n) ≤ 2 * shrinkage n := by
  have log : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 hn
  have above : n.log2 < (shrinkage n + 1) * (shrinkage n + 1) := Nat.lt_succ_sqrt _
  have pos : 0 < shrinkage n := Nat.pos_of_ne_zero fun h => by rw [h] at above; omega
  refine ⟨pos, (Nat.le_log2 (by omega)).1 ((sq _).trans_le (Nat.sqrt_le _)),
    sqrt_pos.2 (lt_of_lt_of_le (mod_cast log) (log2_le_logb n)),
    sqrt_le_iff.2 ⟨by positivity, (logb_lt_log2_add_one n).le.trans ?_⟩⟩
  rw [sq]
  exact_mod_cast above.trans_le (Nat.mul_self_le_mul_self (by omega : _ ≤ 2 * shrinkage n))

/-- The test for `λ₁ ≤ d`. An integer lattice has `λ₁ ≥ 1`, so a smaller `d` is rejected at once. -/
def gapTest (A : ∀ t : Target, Law (Fin t.basis.dim → Binary ℤ)) (B : IntBasis) (d : ℚ) : Law Bool :=
  ((gapTrial A B (shrinkage B.rank) ⌈d⌉.toNat).iid (Fin (12 * (B.rank + 1)))).map fun trials =>
    1 ≤ d ∧ ∃ i, trials i = true

theorem papprox_gapTest {A : ∀ p : ℕ × Target, Law (Fin p.2.basis.dim → Binary ℤ)} (hA : Samplable A) :
    PApprox enc fun p : ℕ × IntBasis × Binary ℚ => gapTest (fun t => A (p.1, t)) p.2.1 p.2.2.val := by
  have trial {α : Type} {e : α → Tree} {n K σ : α → ℕ} {B : α → IntBasis} (hn : PTime e n) (hB : PTime e B)
      (hK : BTime e K) (hσ : BTime e σ) : PApprox e fun a => gapTrial (fun t => A (n a, t)) (B a) (K a) (σ a) := by
    have draw := (papprox_truncatedGaussian (t := fun a => 32 * ((B a).dim + 1) + (B a).rank) hσ (by polytime)).iid
      (ι := fun a => Fin (B a).dim) (by polytime)
    have call := hA.call (e := ext e fun a => Fin (B a).dim → Binary ℤ)
      (n := fun p => (n p.1, ⟨B p.1, (B p.1).perturbed (K p.1) fun j => (p.2 j).val⟩))
      (by unfold IntBasis.perturbed; polytime)
    simp only [Law.iid, Law.pi_map] at draw
    exact draw.bind (f := fun a (x : Fin (B a).dim → Binary ℤ) =>
      (A (n a, ⟨B a, (B a).perturbed (K a) fun j => (x j).val⟩)).map fun y : Fin (B a).dim → Binary ℤ =>
        decide (∑ j, (B a).project (fun j => (x j).val) j ^ 2 ≤ 81 * (B a).rank * σ a ^ 2 ∧
          y ≠ (B a).point ((B a).origin (K a) fun j => (x j).val)))
      (PApprox.map (X := fun p : Σ a, Fin (B a).dim → Binary ℤ => Fin (B p.1).dim → Binary ℤ) call.approx (by polytime))
  exact ((trial (by ptime) (by ptime) (by polytime) (by polytime)).iid (by polytime)).map (by polytime)

section
variable (A : ∀ t : Target, Law (Fin t.basis.dim → Binary ℤ)) {B : IntBasis} {d : ℚ}

private theorem ceil_spec (hd : 1 ≤ d) : (d : ℝ) ≤ ⌈d⌉.toNat ∧ (⌈d⌉.toNat : ℝ) ≤ 2 * d := by
  have eq : (⌈d⌉.toNat : ℚ) = ⌈d⌉ := by rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg (by linarith))]
  have : d ≤ ⌈d⌉.toNat ∧ ⌈d⌉.toNat ≤ 2 * d := eq ▸ ⟨Int.le_ceil d, by linarith [Int.ceil_lt_add_one d]⟩
  generalize ⌈d⌉.toNat = σ at this
  exact_mod_cast this

theorem gapTest_accepts (rank : 2 ≤ B.rank) (short : minDist B.lattice ≤ d) :
    3 / 4 ≤ (gapTest A B d).pr (· = true) := by
  have hd : 1 ≤ d := mod_cast (B.one_le_minDist (by omega)).trans short
  obtain ⟨pos, small, -⟩ := shrinkage_spec rank
  have often := le_pr_gapTrial A pos small (short.trans (ceil_spec hd).1)
  simp only [gapTest, Law.pr_map, decide_eq_true_eq, hd, true_and, ← not_forall_not]
  rw [Law.pr_not, Law.pr_pi_forall _ fun _ b => ¬b = true, prod_const, card_univ, Fintype.card_fin, Law.pr_not,
    le_sub_comm]
  refine (one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  refine le_trans ?_ (add_one_le_exp _)
  push_cast
  linarith

theorem gapTest_rejects {γ δ : ℝ} (rank : 2 ≤ B.rank) (hγ : 2 ≤ γ) (hδ : 0 ≤ δ)
    (sparse : 36 * γ * √B.rank / √(logb 2 B.rank) * d < minDist B.lattice)
    (decodes : ∀ p, (Target.mk B p).IsWithin (minDist B.lattice / γ) →
      1 - (A ⟨B, p⟩).pr (Target.mk B p).IsClosest ≤ δ) : (gapTest A B d).pr (· = true) ≤ 12 * (B.rank + 1) * δ := by
  simp only [gapTest, Law.pr_map, decide_eq_true_eq]
  by_cases hd : 1 ≤ d
  · obtain ⟨pos, -, log, large⟩ := shrinkage_spec rank
    have radius : (⌈d⌉.toNat / shrinkage B.rank : ℝ) ≤ 4 * d / √(logb 2 B.rank) := by
      rw [div_le_div_iff₀ (mod_cast pos) log]
      linarith [mul_le_mul (ceil_spec hd).2 large log.le ((Nat.cast_nonneg _).trans (ceil_spec hd).2)]
    have rarely := pr_gapTrial_le A (K := shrinkage B.rank) (σ := ⌈d⌉.toNat) hγ hδ (lt_of_le_of_lt
      (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left radius (by positivity : 0 ≤ γ * 9 * √B.rank)).trans_eq
        (by ring))) sparse) decodes
    simpa [hd] using Law.pr_exists_le_card_mul_const _ fun i : Fin (12 * (B.rank + 1)) =>
      (Law.pr_pi_apply (fun _ => gapTrial A B (shrinkage B.rank) ⌈d⌉.toNat) i (· = true)).trans_le rarely
  · exact (Law.pr_eq_zero_iff.2 fun _ _ h => hd h.1).trans_le (by positivity)

end

/-- **Corollary 11.5(iii).** Decoding solves `GapSVP` with a factor that is `O(√(n / log n))` times the gap. -/
theorem DecodingIsEasy.gapSVP (easy : DecodingIsEasy widerGap) :
    GapSVPIsEasy fun n => 36 * widerGap n * √n / √(logb 2 n) := by
  obtain ⟨A, hA, often⟩ := easy.amplify
  obtain ⟨test, htest, close⟩ := (papprox_gapTest hA).exists_sample (.const 4)
  have reliable : ∀ᶠ n : ℕ in atTop, 12 * (n + 1) * (1 / 3 : ℝ) ^ (n + 1) ≤ 1 / 4 := by
    simp only [_root_.one_div_pow]
    growth
  refine ⟨test, samplable_iff.2 htest, (often.and_eventually (reliable.and (eventually_ge_atTop 2))).mono ?_⟩
  rintro _ ⟨decodes, reliable, hn⟩ ⟨B, ⟨d⟩⟩ ⟨rfl, promise⟩
  suffices right : 3 / 4 ≤ (gapTest (fun t => A (B.rank, t)) B d).pr fun b => b = true ↔ minDist B.lattice ≤ d by
    linarith [right.trans ((close (B.rank, B, ⟨d⟩)).symm.pr_le _)]
  by_cases short : minDist B.lattice ≤ d
  · simpa only [short, iff_true] using gapTest_accepts _ hn short
  · simp only [short, iff_false, Law.pr_not]
    linarith [gapTest_rejects (fun t => A (B.rank, t)) (δ := (1 / 3) ^ (B.rank + 1)) hn
      (two_le_widerGap (Nat.le_of_succ_le hn)) (by positivity) (promise.resolve_left short) fun p => decodes ⟨B, p⟩ rfl]

end LatticeGap
