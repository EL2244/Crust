import Mathlib
/-! Finitely supported probability laws, and divergences. -/
open Finset Classical
noncomputable section
namespace Reproofs

/-- a probability law with finite support -/
@[ext] structure Law (α : Type) where
  w : α →₀ ℝ
  nonneg : ∀ a, 0 ≤ w a
  total : Finsupp.linearCombination ℝ (fun _ => (1 : ℝ)) w = 1   -- the weights sum to 1

namespace Law
variable {α β : Type}

/-- expectation: the sum of w a * f a over the support -/
def E (μ : Law α) (f : α → ℝ) : ℝ := ∑ a ∈ μ.w.support, μ.w a * f a

/-- probability of an event -/
def Pr (μ : Law α) (p : α → Prop) : ℝ := μ.E fun a => if p a then 1 else 0

/-- point mass -/
def ret (a : α) : Law α where
  w := Finsupp.single a 1
  nonneg b := by rw [Finsupp.single_apply]; split_ifs <;> norm_num
  total := by simp

/-- draw a from μ, then draw from f a -/
def bind (μ : Law α) (f : α → Law β) : Law β where
  w := ∑ a ∈ μ.w.support, μ.w a • (f a).w
  nonneg b := by
    rw [Finsupp.finsetSum_apply]
    exact sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) ((f a).nonneg b)
  total := by
    have := μ.total
    simp only [map_sum, map_smul, Law.total]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this

instance : Monad Law where
  pure := ret
  bind := bind

/-- law of g a for a drawn from μ -/
def map (μ : Law α) (g : α → β) : Law β := μ.bind fun a => ret (g a)

/-- uniform law on a finite non-empty type -/
def unif (α : Type) [Finite α] [Nonempty α] : Law α where
  w := Finsupp.equivFunOnFinite.symm fun _ => (Nat.card α : ℝ)⁻¹
  nonneg _ := by simp
  total := by
    have := Fintype.ofFinite α
    have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, h]

/-- independent draws, one for each index -/
def pi {ι : Type} [Fintype ι] {γ : ι → Type} (μ : ∀ i, Law (γ i)) : Law (∀ i, γ i) where
  w := Finsupp.onFinset (Fintype.piFinset fun i => (μ i).w.support) (fun x => ∏ i, (μ i).w (x i))
    (fun x hx => by
      simp only [Fintype.mem_piFinset, Finsupp.mem_support_iff]
      exact fun i => prod_ne_zero_iff.mp hx i (mem_univ i))
  nonneg x := prod_nonneg fun i _ => (μ i).nonneg _
  total := by
    rw [Finsupp.linearCombination_apply, Finsupp.onFinset_sum _ (by simp)]
    have h : ∀ i, ∑ a ∈ (μ i).w.support, (μ i).w a = 1 := fun i => by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (μ i).total
    simp only [smul_eq_mul, mul_one]
    rw [← prod_univ_sum]; simp [h]
end Law
open Law
variable {α : Type}

/-- statistical distance: half the sum of |p a - q a| -/
def SD (p q : Law α) : ℝ := (∑ a ∈ p.w.support ∪ q.w.support, |p.w a - q.w a|) / 2

/-- "KL(p ‖ q) ≤ δ" in nats: p vanishes where q does (else KL is infinite) and the sum is ≤ δ -/
def KLle (p q : Law α) (δ : ℝ) : Prop :=
  (∀ a, q.w a = 0 → p.w a = 0) ∧ (p.E fun a => Real.log (p.w a / q.w a)) ≤ δ

/-- chi-square divergence, summed over the support of q -/
def chi2 (p q : Law α) : ℝ := ∑ a ∈ q.w.support, (p.w a - q.w a) ^ 2 / q.w a

/-- advantage: difference of the probabilities of output 1 -/
def adv (p q : Law Bool) : ℝ := |p.w true - q.w true|

/-- An unbounded adversary: its next request (or none, to stop) and its guess are drawn from laws
that depend on the history of requests and answers. -/
structure Adversary (Req Ans : Type) where
  ask : List (Req × Ans) → Law (Option Req)
  guess : List (Req × Ans) → Law Bool

/-- at most Q adaptive requests to the oracle O, then the guess -/
def Adversary.play {Req Ans : Type} (A : Adversary Req Ans) (O : Req → Law Ans) :
    ℕ → List (Req × Ans) → Law Bool
  | 0, hist => A.guess hist
  | Q + 1, hist => (A.ask hist).bind fun o => o.elim (A.guess hist) fun rq =>
      (O rq).bind fun a => A.play O Q ((rq, a) :: hist)
end Reproofs
