import CollisionMemory.Reaction.Kernels
import CollisionMemory.Clusters.Dial

/-!
# The reaction to `k` collisions is part of `G_k` (Lemma 6.7(c))

The vector `g[α]` has a component in which each pair of a matching forms a cluster and all other clusters are single
positions. This component starts at the order `α^k`, with the product of the `k` second differences. In terms of inner
products, we show that the kernel of the dial stays a Gram kernel when the kernel of this component is subtracted.
-/

noncomputable section
namespace CollisionMemory.Reaction
open Finset Filter ComplexConjugate
variable {X Γ : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ]

/-- The second difference `D_{i,y} D_{j,y}`, for the two positions of `p` joining a cluster with the value `y`. -/
def joinDifference {V : Type} [AddCommGroup V] (p : X × X) (y : Γ) (v : (X → Γ) → V) (g : X → Γ) : V :=
  v (raise p.2 y (raise p.1 y g)) - v (raise p.1 y g) - v (raise p.2 y g) + v g

/-- The indicator that both positions of `p` lie in `A`. -/
def both (A : Finset X) (p : X × X) : ℂ := (if p.1 ∈ A then 1 else 0) * if p.2 ∈ A then 1 else 0

theorem hat_joinDifference (p : X × X) (y : Γ) (v : (X → Γ) → ℂ) (a : X → Γ) :
    hat (joinDifference p y v) a = both (exposed a y) p * hat v a := by
  have linear (v₁ v₂ v₃ : (X → Γ) → ℂ) : hat (v₁ - v₂ - v₃ + v) a = hat v₁ a - hat v₂ a - hat v₃ a + hat v a := by simp [hat]
  refine (linear (fun g => v (raise p.2 y (raise p.1 y g))) (fun g => v (raise p.1 y g)) fun g => v (raise p.2 y g)).trans ?_
  rw [hat_raise fun g => v (raise p.2 y g), hat_raise, hat_raise, both]
  split_ifs <;> ring

variable [Nonempty Γ] (c : Clusters Γ)

/-- The reaction of `v` when each pair of `π` joins a cluster, with the values weighted by their rates. -/
def clusterReaction : List (X × X) → ((X → Γ) → ℂ) → ℝ
  | [], v => (unif (X → Γ)).ex fun g => ‖v g‖ ^ 2
  | p :: π, v => ∑ y, c.rate y * clusterReaction π (joinDifference p y v)

/-- The factor `exp (β²σ' + α²σ)`, which is common to all sizes of a cluster. -/
def damping (β α : ℂ) (A' A : Finset X) : ℂ := Complex.exp (β * -(β * A'.card) + α * -(α * A.card))

/-- The kernel of the component in which every cluster is a single position. -/
def singles (β α : ℂ) (a' a : X → Γ) : ℂ :=
  c.prior (a' ⊓ a) * Complex.exp (∑ y, c.rate y * (meanExponent β (exposed a' y) + meanExponent α (exposed a y) +
    damping β α (exposed a' y) (exposed a y) * (exposed a' y ∩ exposed a y).card))

/-- The kernel of one cluster that consists of the pair `p`, divided by `βα`. -/
def double (β α : ℂ) (a' a : X → Γ) (p : X × X) : ℂ :=
  ∑ y, c.rate y * (damping β α (exposed a' y) (exposed a y) * (both (exposed a' y) p * both (exposed a y) p))

/-- The inner product of the components of `v[conj β]` and `v[α]` for the matching `π`, divided by `(βα)^k`. -/
def component (π : List (X × X)) (v : (X → Γ) → ℂ) (β α : ℂ) : ℂ :=
  ∑ a', ∑ a, conj (hat v a') * hat v a * (singles c β α a' a * (π.map (double c β α a' a)).prod)

/-- The leading term of the component is the reaction. -/
theorem component_zero (π : List (X × X)) (v : (X → Γ) → ℂ) : component c π v 0 0 = clusterReaction c π v := by
  induction π generalizing v with
  | nil =>
    have kernel (a' a : X → Γ) : singles c 0 0 a' a = (∑ g, conj (character a' g) * character a g) / Fintype.card (X → Γ) := by
      have real (g : X → Γ) : conj (character a' g) * character a g = character (a' ⊓ a) g := by
        rw [← character_mul, Pi.mul_apply, conj_character]
      simp only [real, ← c.prior_mul_exp, singles, exposed_inf]
      refine congrArg (_ * Complex.exp ·) (sum_congr rfl fun y _ => congrArg (_ * ·) ?_)
      have count := congrArg (Nat.cast (R := ℂ)) (card_union_add_card_inter (exposed a' y) (exposed a y))
      simp only [Nat.cast_add] at count
      simp only [meanExponent, damping, zero_pow two_ne_zero, expSlope_zero_left, zero_mul, add_zero, Complex.exp_zero]
      linear_combination count
    have square (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by rw [Complex.ofReal_pow, Complex.conj_mul']
    rw [clusterReaction, ex_unif, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    have expand (g : X → Γ) : conj (v g) * v g = ∑ a', ∑ a, conj (hat v a' * character a' g) * (hat v a * character a g) := by
      rw [← sum_mul_sum, ← map_sum, sum_hat_mul]
    simp only [square, expand, component, kernel, List.map_nil, List.prod_nil, mul_one, sum_div, mul_sum, map_mul]
    refine Eq.trans (sum_congr rfl fun a' _ => Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun g _ => ?_) sum_comm) sum_comm
    ring
  | cons p π ih =>
    have real (A : Finset X) : conj (both A p) = both A p := by unfold both; split_ifs <;> simp
    simp only [clusterReaction, Complex.ofReal_sum, Complex.ofReal_mul, ← ih, component, mul_sum]
    refine Eq.trans (sum_congr rfl fun a' _ => Eq.trans (sum_congr rfl fun a _ => ?_) sum_comm) sum_comm
    rw [List.map_cons, List.prod_cons, double, sum_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [hat_joinDifference, map_mul, real, damping, zero_mul, add_zero, Complex.exp_zero]
    ring

theorem entire_component (π : List (X × X)) (v : (X → Γ) → ℂ) : Entire fun z : ℂ × ℂ => component c π v z.1 z.2 := by
  have doubles (a' a : X → Γ) : Entire fun z : ℂ × ℂ => (π.map (double c z.1 z.2 a' a)).prod := by
    induction π with
    | nil => exact contDiff_const
    | cons p π ih => exact .mul (by simp only [double, damping]; fun_prop) ih
  refine .sum fun a' _ => .sum fun a _ => contDiff_const.mul (.mul ?_ (doubles a' a))
  simp only [singles, meanExponent, damping]
  fun_prop

/-- **The component is part of `v[α]`.** -/
theorem isGram_pair_sub_component {π : List (X × X)} (matching : IsMatching π) (v : (X → Γ) → ℂ) :
    IsGram fun β α : ℂ =>
      (c.dial X).pair (conj β) α (star v) v - (conj β * α) ^ π.length * component c π v (conj β) α := by
  have settings := IsGram.rankOne fun q : ℂ × (X → Γ) => q.1
  have shared (y : Γ) (j : X) : IsGram fun p q : ℂ × (X → Γ) => if j ∈ exposed p.2 y ∩ exposed q.2 y then 1 else 0 :=
    (IsGram.rankOne fun q : ℂ × (X → Γ) => if j ∈ exposed q.2 y then 1 else 0).congr fun p q => by
      by_cases h : j ∈ exposed p.2 y <;> simp [h]
  have both_inter (A' A : Finset X) (i : X × X) : both A' i * both A i = both (A' ∩ A) i := by
    by_cases h : i.1 ∈ A' <;> by_cases h' : i.2 ∈ A' <;> simp [both, h, h']
  have damped (y : Γ) : IsGram fun p q : ℂ × (X → Γ) => damping (conj p.1) q.1 (exposed p.2 y) (exposed q.2 y) :=
    (IsGram.rankOne fun q : ℂ × (X → Γ) => Complex.exp (q.1 * -(q.1 * (exposed q.2 y).card))).congr fun p q => by
      simp only [damping, Complex.exp_add, ← Complex.exp_conj, map_mul, map_neg, map_natCast]
  have clusters {K : Γ → ℂ × (X → Γ) → ℂ × (X → Γ) → ℂ} (h : ∀ y, IsGram (K y)) :=
    IsGram.sum univ fun y _ => ((damped y).mul (h y)).smul (c.rate_nonneg y)
  have count (A : Finset X) : ∑ j, (if j ∈ A then (1 : ℂ) else 0) = A.card := by simp
  have single : IsGram fun p q : ℂ × (X → Γ) => singles c (conj p.1) q.1 p.2 q.2 := by
    refine (((c.isGram_prior (X := X)).comp Prod.snd).mul
      ((IsGram.rankOne fun q : ℂ × (X → Γ) => Complex.exp (∑ y, c.rate y * meanExponent q.1 (exposed q.2 y))).mul
        (clusters fun y => IsGram.sum univ fun j _ => shared y j).exp)).congr fun p q => ?_
    have real (A : Finset X) : conj (meanExponent p.1 A) = meanExponent (conj p.1) A := by
      by_cases h : p.1 = 0 <;> simp [meanExponent, expSlope, h, ← Complex.exp_conj]
    simp only [singles, count, mul_add, sum_add_distrib, Complex.exp_add, ← Complex.exp_conj, map_sum, map_mul,
      Complex.conj_ofReal, real]
  -- The clusters with other sizes contain one cluster for each pair.
  have others := (isGram_exp_sub_prod (part := fun i (p q : ℂ × (X → Γ)) => conj p.1 * q.1 * double c (conj p.1) q.1 p.2 q.2 i)
    (K := fun p q => ∑ y, c.rate y * (link (conj p.1) q.1 (exposed p.2 y) (exposed q.2 y) -
      damping (conj p.1) q.1 (exposed p.2 y) (exposed q.2 y) * (exposed p.2 y ∩ exposed q.2 y).card))
    (fun i => settings.mul ((clusters fun y => (shared y i.1).mul (shared y i.2)).congr fun p q => by
      simp only [double, both_inter]; rfl)) π (by
      refine ((clusters fun y => isGram_expSlope_sub settings (shared y) matching).add (IsGram.sum univ fun y _ =>
        (IsGram.rankOne fun q : ℂ × (X → Γ) => expSlope q.1 (-(q.1 * (exposed q.2 y).card))).smul
          (c.rate_nonneg y))).congr fun p q => ?_
      have real (x : ℂ) : conj (expSlope p.1 x) = expSlope (conj p.1) (conj x) := by
        by_cases h : p.1 = 0 <;> simp [expSlope, h, ← Complex.exp_conj]
      have swap (F : Γ → X × X → ℂ) (l : List (X × X)) : (l.map fun i => ∑ y, F y i).sum = ∑ y, (l.map (F y)).sum :=
        Multiset.sum_map_sum (m := (l : Multiset (X × X)))
      simp only [double, mul_sum, swap, both_inter, List.sum_map_mul_left]
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      unfold both
      simp only [count, link, mixedSlope, damping, real, map_neg, map_mul, map_natCast]
      ring)).2
  refine ((single.mul others).combination (fun _ : ℂ => hat v) fun α a => (α, a)).congr fun β α => ?_
  simp only [c.pair_eq, component, mul_sum univ _ (_ ^ _), ← sum_sub_distrib, hat_star]
  refine sum_congr rfl fun a' _ => sum_congr rfl fun a _ => ?_
  have whole : c.pairKernel (conj β) α a' a = singles c (conj β) α a' a * Complex.exp (∑ y, c.rate y *
      (link (conj β) α (exposed a' y) (exposed a y) -
        damping (conj β) α (exposed a' y) (exposed a y) * (exposed a' y ∩ exposed a y).card)) := by
    rw [singles, mul_assoc, ← Complex.exp_add, ← sum_add_distrib]
    exact congrArg (_ * Complex.exp ·) (sum_congr rfl fun y _ => by rw [pairExponent]; ring)
  rw [whole, List.prod_map_mul, List.map_const', List.prod_replicate]
  ring

end CollisionMemory.Reaction
