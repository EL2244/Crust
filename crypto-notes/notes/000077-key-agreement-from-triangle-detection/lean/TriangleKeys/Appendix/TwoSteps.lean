import TriangleKeys.Appendix.Laser
import TriangleKeys.Appendix.SumInequality
import Shared.LinearAlgebra.GrowthTactic

/-!
# Two laser steps (the proof of Proposition A.3, for any tensor)

A tensor is graded into components, each component is graded again into parts, and the parts are matrix products. The first
laser step turns a power of the tensor into a direct sum of products of components. The second turns each of these into a
direct sum of products of parts. Each such product is one large matrix product, and Lemma A.1 applies.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Filter Finset Real

variable {V : Type}

/-- Two gradings of a tensor, with a distribution for each. -/
structure Splitting (T : Tensor V) where
  level : V → ℕ
  /-- The second grading, of the component `e`. -/
  sublevel (e : Levels) : V → ℕ
  /-- The distribution on the components. -/
  outer : Law Levels
  /-- The distribution on the parts of the component `e`. -/
  inner (e : Levels) : Law Levels
  /-- The logarithms of the sides of the part `f` of the component `e`. -/
  sides (e f : Levels) : Fin 3 → ℝ
  gibbs_outer : IsGibbs outer
  gibbs_inner : ∀ e, IsGibbs (inner e)
  covers : ∀ v, T v → let e j := level (v j); e ∈ outer.support ∧ (fun j => sublevel e (v j)) ∈ (inner e).support
  products : ∀ e ∈ outer.support, ∀ f ∈ (inner e).support,
    T.HasProduct (fun j v => level v = e j ∧ sublevel e v = f j) (sides e f)

namespace Splitting
variable {T : Tensor V} (S : Splitting T) {η' η'' : ℝ} {ℓ : Fin 3 → ℝ}
  (first : ∀ j, η' ≤ (S.outer.map (· j)).entropy) (second : ∀ j, η'' ≤ S.outer.ex fun e => ((S.inner e).map (· j)).entropy)
include first second

/-- The `N`-th power contains a direct sum of `2 ^ ((η' + η'') N - o(N))` products with the sides `2 ^ (ℓ j N - o(N))`. -/
theorem eventually_yields (long : ∀ j, ℓ j ≤ S.outer.ex fun e => (S.inner e).ex (S.sides e · j)) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (T.pow N).Yields ((η' + η'' - 19 * ε) * N) fun j => (ℓ j - 2 * ε) * N := by
  -- The first step keeps sequences of components that are typical for what the second step will make of them.
  let tests := Sum.elim (fun j (_ : Unit) e => ((S.inner e).map (· j)).entropy) fun j _ e => (S.inner e).ex (S.sides e · j)
  filter_upwards [laser univ (fun _ => S.gibbs_outer) tests pos,
    laser S.outer.support S.gibbs_inner (fun j e f => S.sides e f j) pos] with N firstStep secondStep
  have repeated {x y : ℝ} (le : x ≤ y) : N * x ≤ ∑ _ : Fin N, y := by simpa using mul_le_mul_of_nonneg_left le N.cast_nonneg
  obtain ⟨A, possible, direct, many, typical⟩ := firstStep (fun _ => ()) _ (fun _ => mem_univ _) fun j => repeated (first j)
  choose! A' possible' direct' many' typical' using fun e (mem : e ∈ A) =>
    secondStep e _ (Law.mem_support_pi.1 (possible mem)) fun j => (typical e mem (.inl j)).le_sum (repeated (second j))
  refine ⟨A.sigma A', inferInstance,
    fun s j v => ∀ t, S.level (v t) = s.val.1 t j ∧ S.sublevel (s.val.1 t) (v t) = s.val.2 t j, ?count, ?products, ?direct⟩
  case count =>
    rw [Fintype.card_coe, card_sigma, Nat.cast_sum]
    refine le_trans ?_ (card_nsmul_le_sum _ _ _ many')
    rw [nsmul_eq_mul]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right many (by positivity))
    rw [← rpow_add two_pos]
    exact congrArg _ (by ring)
  case products =>
    rintro ⟨⟨e, f⟩, mem⟩
    obtain ⟨inA, inA'⟩ := mem_sigma.1 mem
    refine (Tensor.HasProduct.pi fun t => S.products _ (Law.mem_support_pi.1 (possible inA) t) _
      (Law.mem_support_pi.1 (possible' e inA inA') t)).mono (fun _ _ => id) fun j => ?_
    exact le_of_eq_of_le (by ring) ((typical' e inA f inA' j).le_sum ((typical e inA (.inr j)).le_sum (repeated (long j))))
  case direct =>
    intro v monomial s kept
    have mem (j : Fin 3) := mem_sigma.1 (s j).2
    let e (t : Fin N) (j : Fin 3) := S.level (v j t)
    let f (t : Fin N) (j : Fin 3) := S.sublevel (e t) (v j t)
    have components : ∀ j, (s j).val.1 = e := direct e (Law.mem_support_pi.2 fun t => (S.covers _ (monomial t)).1) _
      fun j => ⟨(mem j).1, fun t => (kept j t).1⟩
    simp only [components] at mem kept
    have parts : ∀ j, (s j).val.2 = f := direct' e (mem 0).1 f (Law.mem_support_pi.2 fun t => (S.covers _ (monomial t)).2) _
      fun j => ⟨(mem j).2, fun t => (kept j t).2⟩
    exact fun j => Subtype.ext (Sigma.ext (by rw [components, components]) (heq_of_eq (by rw [parts, parts])))

/-- The bound on `ω(a, b, c)` that a splitting gives. -/
theorem le_logb_borderRank [Finite V] {r d : ℕ} (border : T.HasBorderRank r d) (positive : 0 < r) {shape : Fin 3 → ℝ} {g : ℝ}
    (pos : ∀ j, 0 < shape j) (long : ∀ j, shape j * g ≤ S.outer.ex fun e => (S.inner e).ex (S.sides e · j)) :
    η' + η'' + bilinearExponent (shape 0) (shape 1) (shape 2) * g ≤ logb 2 r := by
  set w := bilinearExponent (shape 0) (shape 1) (shape 2)
  obtain ⟨C, large⟩ := Finite.exists_le fun j => 2 / shape j
  have nearly (ε : ℝ) (small : 0 < ε) : η' + η'' + w * g ≤ logb 2 r + (20 + w * C) * ε := by
    have polynomial : ∀ᶠ N : ℕ in atTop, ((d * N + 1) ^ 2 : ℝ) ≤ 2 ^ (ε * N) := by growth
    obtain ⟨N, yields, polynomial, power⟩ :=
      ((S.eventually_yields first second long small).and (polynomial.and (eventually_gt_atTop 0))).exists
    have lower := Tensor.Yields.le_logb_rank (shape := shape) (g := (g - C * ε) * N) (yields.mono fun j => by
      linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (pos j)).1 (large j)) (mul_nonneg small.le N.cast_nonneg)]) pos
    have upper := logb_natCast_le_logb_natCast one_le_two (border.pow N).rank_le
    push_cast at upper
    rw [logb_mul (by positivity) (by positivity), logb_pow _ _ N] at upper
    rw [← logb_le_iff_le_rpow one_lt_two (by positivity)] at polynomial
    exact le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.2 power)
  refine le_of_forall_gt_imp_ge_of_dense fun bound above => ?_
  obtain ⟨ε, small, enough⟩ := exists_pos_mul_lt (sub_pos.2 above) (20 + w * C)
  linarith [nearly ε small]

end TriangleKeys.Appendix.Splitting
