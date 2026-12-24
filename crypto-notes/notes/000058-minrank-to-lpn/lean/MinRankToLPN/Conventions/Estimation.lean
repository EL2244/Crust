import MinRankToLPN.Conventions.Reductions
import MinRankToLPN.Conventions.Robust

/-!
# The estimation lemma (Lemma 7.2)

A reduction may work only for a noticeable fraction of its inputs, and may depend on a number that it does not know. We run it
twice, with the same input and the same guess: the probability that the attacker accepts both results measures the *mean square*
of the advantage, and in a mean square the bad inputs cannot cancel the good ones. This loses a square root in the advantage.
-/

noncomputable section
namespace MinRankToLPN.Conditioning
open Complexity PlainMinRank

variable {Ω I V W X : Type} {n n' ε η δ : ℝ}

/-- With probability at least `1 / n`, the law `ρ` draws from a member of `𝒮`. We use this only through its consequence that a
nonnegative function with a small mean under `ρ` has a small mean under some member. -/
def Hits (n : ℝ) (ρ : Law V) (𝒮 : Law V → Prop) : Prop :=
  ∀ φ : V → ℝ, (∀ v, 0 ≤ φ v) → ∃ μ, 𝒮 μ ∧ μ.ex φ ≤ n * ρ.ex φ

namespace Hits
variable {𝒮 : Law V → Prop} {coins : Law Ω} {ρ : Ω → Law V}

theorem self {μ : Law V} (h : 𝒮 μ) : Hits 1 μ 𝒮 := fun _ _ => ⟨μ, h, (one_mul _).ge⟩

theorem mono {𝒮' : Law V → Prop} {ρ : Law V} (h : Hits n ρ 𝒮) (sub : ∀ μ, 𝒮 μ → 𝒮' μ) : Hits n ρ 𝒮' := fun φ nonneg =>
  (h φ nonneg).imp fun μ h => ⟨sub μ h.1, h.2⟩

theorem comp {𝒮' : Law W → Prop} {ρ : Law V} {κ : V → Law W} (h : Hits n ρ 𝒮) (hn' : 0 ≤ n')
    (h' : ∀ μ, 𝒮 μ → Hits n' (μ.bind κ) 𝒮') : Hits (n' * n) (ρ.bind κ) 𝒮' := fun φ nonneg => by
  obtain ⟨μ, hμ, le⟩ := h (fun v => (κ v).ex φ) fun v => Law.ex_nonneg _ _ nonneg
  exact (h' μ hμ φ nonneg).imp fun _ h => ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left le hn').trans_eq (mul_assoc ..).symm)⟩

/-- It is enough that the coins are good with probability `1 / n`. -/
theorem bind {good : Ω → Prop} (hn : 0 ≤ n) (hn' : 0 ≤ n') (likely : 1 ≤ n * coins.pr good)
    (h : ∀ ω, good ω → Hits n' (ρ ω) 𝒮) : Hits (n' * n) (coins.bind ρ) 𝒮 := fun φ nonneg => by
  classical
  have pos : 0 < coins.pr good := (coins.pr_nonneg _).lt_of_ne fun zero => by rw [← zero] at likely; linarith
  obtain ⟨ω, hω, least⟩ := (coins.support.filter good).exists_min_image (fun ω => (ρ ω).ex φ)
    ((Law.pr_pos_iff.1 pos).imp fun _ => Finset.mem_filter.2)
  obtain ⟨μ, hμ, le⟩ := h ω (Finset.mem_filter.1 hω).2 φ nonneg
  have mean : (coins.ex fun c => if good c then (ρ ω).ex φ else 0) ≤ (coins.bind ρ).ex φ :=
    coins.ex_mono_support fun c hc => by
      split_ifs with g
      exacts [least c (Finset.mem_filter.2 ⟨hc, g⟩), Law.ex_nonneg _ _ nonneg]
  rw [Law.ex_ite, mul_zero, add_zero] at mean
  refine ⟨μ, hμ, le.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [(ρ ω).ex_nonneg φ nonneg]) hn'

/-- By Markov's inequality, we may assume that a cost is at most twice its mean. -/
theorem markov {cost : Ω → ℝ} {c : ℝ} (hn : 0 ≤ n) (nonneg : ∀ ω, 0 ≤ cost ω) (pos : 0 < c) (mean : coins.ex cost ≤ c)
    (h : ∀ ω, cost ω ≤ 2 * c → Hits n (ρ ω) 𝒮) : Hits (n * 2) (coins.bind ρ) 𝒮 := by
  refine bind (good := fun ω => ¬2 * c < cost ω) zero_le_two hn ?_ fun ω le => h ω (not_lt.1 le)
  have tail := coins.pr_gt_le nonneg (c := 2 * c) (by linarith)
  rw [le_div_iff₀ (by linarith)] at tail
  rw [Law.pr_not]
  nlinarith

end Hits

variable [AddCommGroup W] [Finite W] [AddCommGroup X] [Finite X] {𝒟 : Tests}

/-- If two samples that are independent given `v` look uniform together, then the mean square of the advantage given `v` is small. -/
theorem mean_square {ρ : Law V} {κ : V → Law W} (pair : (twice 𝒟).Near ε (ρ.bind fun v => (κ v).prod (κ v)) (unif _))
    {D : (ℕ → F2) → ℝ} (hD : D ∈ 𝒟.attackers) {a : W → ℕ → F2} (ha : Affine a) :
    (ρ.ex fun v => (((κ v).ex fun x => D (a x)) - (unif W).ex fun x => D (a x)) ^ 2) ≤ 3 * ε := by
  have first : Affine fun p : W × W => a p.1 := (AffineIn.refl _).fst.map ha
  have second : Affine fun p : W × W => a p.2 := (AffineIn.refl _).snd.map ha
  have one := pair D (Or.inl hD) _ first
  have two := pair _ (Or.inr ⟨D, hD, D, hD, rfl⟩) (fun p n => if n % 2 = 0 then a p.1 (n / 2) else a p.2 (n / 2)) <|
    .pi fun n => .ite _ (fun _ => first.additive (· (n / 2)) fun _ _ => rfl) fun _ => second.additive (· (n / 2)) fun _ _ => rfl
  have digits (n : ℕ) : 2 * n % 2 = 0 ∧ 2 * n / 2 = n ∧ ¬(2 * n + 1) % 2 = 0 ∧ (2 * n + 1) / 2 = n := by omega
  simp only [digits, ite_true, ite_false, ← unif_prod_unif, Law.ex_bind, Law.ex_prod, Law.ex_const, Law.ex_const_mul,
    Law.ex_mul_const] at one two
  have low : 0 ≤ (unif W).ex fun x => D (a x) := Law.ex_nonneg _ _ fun _ => (𝒟.bounded D hD _).1
  have high : ((unif W).ex fun x => D (a x)) ≤ 1 := Law.ex_le_const _ fun _ => (𝒟.bounded D hD _).2
  have expand (x p : ℝ) : (x - p) ^ 2 = x * x - 2 * p * x + p * p := by ring
  simp only [expand, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const]
  nlinarith [(abs_le.1 one).1, (abs_le.1 two).2, pair.nonneg]

/-- **Our form of Lemma 7.2.** Suppose that two runs of `κ` on one sample of `ρ` look uniform together, as under condition (ii).
Suppose that, with probability `1 / n`, the right choice among the reductions `R i` turns the output into nearly the law `target`; this is
condition (i). Then that law is pseudorandom. -/
theorem estimation [Fintype I] {ρ : Law V} {κ : V → Law W} {R : I → W → Law X} {target : Law X}
    (pair : (twice 𝒟).Near ε (ρ.bind fun v => (κ v).prod (κ v)) (unif _)) (hR : ∀ i, IsReduction (R i))
    (hits : Hits n ρ fun μ => ∃ guess : Law I, Close η (guess.bind fun i => (μ.bind κ).bind (R i)) target)
    (hn : 0 ≤ n) (hδ : 0 ≤ δ) (bound : n * (Fintype.card I * (3 * ε)) ≤ δ ^ 2) : 𝒟.Near (η + δ) target (unif X) := by
  intro D hD a ha
  let φ (i : I) (v : V) : ℝ := (((κ v).bind (R i)).ex fun x => D (a x)) - (unif X).ex fun x => D (a x)
  have small (i : I) : (ρ.ex fun v => φ i v ^ 2) ≤ 3 * ε :=
    mean_square (κ := fun v => (κ v).bind (R i))
      (((hR i).both.near pair).congr (ρ.bind_congr fun v => IsReduction.prod_bind_prod (κ v) (R i)) rfl) hD ha
  obtain ⟨μ, ⟨guess, close⟩, le⟩ := hits (fun v => ∑ i, φ i v ^ 2) fun v => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have each (i : I) : |μ.ex (φ i)| ≤ δ := abs_le.2 <| abs_le_of_sq_le_sq' (calc
    μ.ex (φ i) ^ 2 ≤ μ.ex fun v => ∑ i, φ i v ^ 2 := (μ.ex_sq_le _).trans <| μ.ex_mono fun v =>
      Finset.single_le_sum (f := fun i => φ i v ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ n * ∑ _i : I, 3 * ε := le.trans (mul_le_mul_of_nonneg_left
      ((ρ.ex_sum _ _).trans_le (Finset.sum_le_sum fun i _ => small i)) hn)
    _ ≤ δ ^ 2 := by simpa using bound) hδ
  refine (abs_sub_le _ _ _).trans (add_le_add (near_of_close close.symm D hD a ha) (guess.abs_ex_sub_const_le fun i => ?_))
  simpa only [φ, Law.ex_sub, Law.ex_const, Law.ex_bind] using each i

end MinRankToLPN.Conditioning
