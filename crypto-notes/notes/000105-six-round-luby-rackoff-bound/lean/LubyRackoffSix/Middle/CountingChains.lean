import LubyRackoffSix.Middle.Witnesses

/-!
# The total weight of the chains

There are `zN` collisions at `l`, so with `k` types of step a chain can be continued in about `kzN` ways, each at the price
`1/N`. The paper sums the geometric series. Here the sum over all chains is finite from the start, and we solve the
inequality that it satisfies when the last step is split off. Either way, long chains multiply the weight of the trivial
ones by `1/(1 - kz)`.
-/

noncomputable section
namespace LubyRackoffSix.Words
open Finset
open scoped Pointwise

variable {G H ι : Type} [Fintype ι] (w : Words ι G H) (N : ℕ) (K : Finset StepType)

/-- The paper's `z`: the number of `l`-collisions, divided by `N`. -/
def density : ℝ := (∑ i, classSize w.l i) / N

/-- The factor `1/(1 - kz)`. -/
def gain : ℝ := (1 - K.card * w.density N)⁻¹

/-- A bound on the weight of the chains from the query `i` to the query `v`. -/
def link (i v : ι) : ℝ := 𝟙[w.l i = w.l v] + K.card * w.gain N K / N * (classSize w.l i * classSize w.l v)

theorem density_nonneg : 0 ≤ w.density N := div_nonneg (sum_nonneg fun _ _ => classSize_nonneg _ _) (Nat.cast_nonneg _)

theorem link_comm (i v : ι) : w.link N K i v = w.link N K v i := by
  rw [link, link, ind_congr eq_comm, mul_comm (classSize w.l i)]

section
variable {w N} (sparse : 3 * w.density N < 1)
include sparse

theorem subcritical : K.card * w.density N < 1 :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast K.card_le_univ) (w.density_nonneg N)).trans_lt sparse

theorem gain_pos : 0 < w.gain N K := inv_pos.2 (sub_pos.2 (subcritical K sparse))

theorem gain_eq : w.gain N K = 1 + K.card * w.density N * w.gain N K := by
  have : w.gain N K * _ = 1 := inv_mul_cancel₀ (sub_pos.2 (subcritical K sparse)).ne'
  linarith

theorem le_gain_mul {x c : ℝ} (h : x ≤ c + K.card * w.density N * x) : x ≤ w.gain N K * c :=
  (le_inv_mul_iff₀ (sub_pos.2 (subcritical K sparse))).2 (by linarith)

theorem sum_link (i : ι) : ∑ v, w.link N K i v = w.gain N K * classSize w.l i := by
  simp only [link, sum_add_distrib, ← mul_sum]
  rw [← classSize]
  have := gain_eq K sparse
  rw [density] at this
  linear_combination -classSize w.l i * this

end

variable [Group G] [Fintype G]

/-- The sum of `φ` over the queries in the class of `y`, each with its value. -/
def overClass (φ : ι × G → ℝ) (y : ι × G) : ℝ := ∑ v, 𝟙[w.l y.1 = w.l v] * φ (w.slide y v)

/-- The weighted sum, over all chains from `x`, of `φ` at the point where the chain enters its last class. -/
def overChains (x : ι × G) (φ : ι × G → ℝ) : ℝ := ∑ y, weight N (w.chains K x y) * φ y

variable {w N K} {x : ι × G} {φ ψ : ι × G → ℝ}

theorem overChains_mono (h : ∀ y, φ y ≤ ψ y) : w.overChains N K x φ ≤ w.overChains N K x ψ :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (weight_nonneg _ _)

theorem overChains_const_mul (c : ℝ) : (w.overChains N K x fun y => c * φ y) = c * w.overChains N K x φ := by
  simp only [overChains, mul_sum, mul_left_comm]

theorem overChains_sum {α : Type} (s : Finset α) (φ : α → ι × G → ℝ) :
    (w.overChains N K x fun y => ∑ a ∈ s, φ a y) = ∑ a ∈ s, w.overChains N K x (φ a) := by
  simp only [overChains, mul_sum]
  exact sum_comm

/-- The chain with no steps. -/
theorem le_overChains (nonneg : ∀ y, 0 ≤ φ y) : φ x ≤ w.overChains N K x φ :=
  have trivialChain : 1 ≤ weight N (w.chains K x x) :=
    ((weight_no_steps True).trans ind_true).ge.trans (weight_mono fun _ h => h.2 ▸ Chain.nil)
  (le_mul_of_one_le_left (nonneg x) trivialChain).trans
    (single_le_sum (f := fun y => weight N (w.chains K x y) * φ y) (fun y _ => mul_nonneg (weight_nonneg _ _) (nonneg y))
      (mem_univ x))

/-- A chain has no steps, or it is a shorter chain and one more step. -/
theorem overChains_le (nonneg : ∀ y, 0 ≤ φ y) :
    w.overChains N K x φ ≤ φ x + (∑ σ ∈ K, w.overChains N K x (w.overClass fun y => ∑ i, φ (w.arrive y i σ))) / N := by
  -- The last step `m = (σ, y, u, i)` has the type `σ`, and goes from a query `u` in the class of `y` to the query `i`.
  have last z : weight N (w.chains K x z) ≤ 𝟙[x = z] + ∑ m : K × (ι × G) × ι × ι,
      𝟙[w.arrive (w.slide m.2.1 m.2.2.1) m.2.2.2 m.1 = z] *
        (𝟙[w.l m.2.1.1 = w.l m.2.2.1] * (weight N (w.chains K x m.2.1) / N)) := by
    refine le_trans (weight_mono ?_) (weight_union_le (weight_no_steps (E := Step ι G) (x = z)).le
      ((weight_iUnion_le fun ((σ, y, u, i) : K × (ι × G) × ι × ι) => ⋃ (_ : w.arrive (w.slide y u) i σ = z) (_ : w.l y.1 = w.l u),
        w.chains K x y + {{stepTo (w.slide y u) i σ}}).trans (sum_le_sum fun (σ, y, u, i) _ => ?_)))
    · rintro _ (_ | @⟨y, S, σ, u, i, chain, allowed, same⟩)
      · exact .inl ⟨rfl, rfl⟩
      · rw [← Multiset.singleton_add, add_comm]
        exact .inr (Set.mem_iUnion_of_mem (⟨σ, allowed⟩, y, u, i) (Set.mem_iUnion₂.2 ⟨rfl, same, Set.add_mem_add chain rfl⟩))
    · simp only [weight_provided]
      exact ind_mul_le_ind_mul fun _ => ind_mul_le_ind_mul fun _ =>
        (weight_add_le _ _).trans_eq (by rw [weight_single, div_eq_mul_inv])
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (last z) (nonneg z)).trans_eq ?_
  simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc]
  rw [sum_comm, ← sum_coe_sort K]
  simp only [sum_ind_eq_mul', overChains, overClass, mul_sum, sum_div, Fintype.sum_prod_type]
  congr! 6
  ring

theorem weight_chains_add_le {Q : ι × G → Family (Step ι G)} (h : ∀ y, weight N (Q y) ≤ φ y) :
    weight N (⋃ y, w.chains K x y + Q y) ≤ w.overChains N K x φ :=
  (weight_iUnion_le _).trans ((sum_le_sum fun _ _ => weight_add_le _ _).trans (overChains_mono h))

theorem weight_reaching_le {Q : ι × G → Family (Step ι G)} (h : ∀ y, weight N (Q y) ≤ φ y) :
    weight N (w.reaching K x Q) ≤ w.overChains N K x (w.overClass φ) :=
  weight_chains_add_le fun _ => (weight_iUnion_le _).trans <| sum_le_sum fun _ _ =>
    (weight_provided _ _).trans_le (ind_mul_le_ind_mul fun _ => h _)

/-! ## Functions that ignore the value -/

variable (sparse : 3 * w.density N < 1) {f : ι → ℝ}
include sparse

theorem overChains_query_le (nonneg : ∀ i, 0 ≤ f i) :
    (w.overChains N K x fun y => f y.1) ≤ f x.1 + K.card * w.gain N K / N * classSize w.l x.1 * ∑ i, f i := by
  have step {f : ι → ℝ} (nonneg : ∀ i, 0 ≤ f i) : (w.overChains N K x fun y => f y.1) ≤
      f x.1 + K.card * ((∑ i, f i) / N) * w.overChains N K x fun y => classSize w.l y.1 := by
    have each σ : (w.overClass fun y => ∑ i, f (w.arrive y i σ).1) = fun y => (∑ i, f i) * classSize w.l y.1 :=
      funext fun _ => (sum_mul _ _ (∑ i, f i)).symm.trans (mul_comm _ _)
    refine (overChains_le fun y => nonneg y.1).trans_eq ?_
    simp only [each, overChains_const_mul, sum_const, nsmul_eq_mul]
    ring
  have sizes := le_gain_mul K sparse (step (classSize_nonneg w.l))
  refine (step nonneg).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left sizes ?_).trans_eq (by ring)))
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sum_nonneg fun i _ => nonneg i) (Nat.cast_nonneg _))

theorem sum_overChains_query_le (nonneg : ∀ i, 0 ≤ f i) :
    ∑ t, (w.overChains N K (t, w.r t) fun y => f y.1) ≤ w.gain N K * ∑ i, f i := by
  refine (sum_le_sum fun t _ => overChains_query_le sparse nonneg).trans_eq ?_
  have := gain_eq K sparse
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, density] at this ⊢
  linear_combination -(∑ i, f i) * this

/-- The chains from `x` to the query `v` weigh at most `link x v`. -/
theorem weight_reaching_le_link {Q : ι × G → Family (Step ι G)} (h : ∀ y, weight N (Q y) ≤ f y.1) :
    weight N (w.reaching K x Q) ≤ ∑ v, w.link N K x.1 v * f v := by
  have nonneg v : 0 ≤ f v := (weight_nonneg _ _).trans (h (v, 1))
  have total : ∑ i, ∑ v, 𝟙[w.l i = w.l v] * f v = ∑ v, classSize w.l v * f v :=
    sum_comm.trans (sum_congr rfl fun v _ => by simp only [classSize, sum_mul, eq_comm])
  refine (weight_reaching_le h).trans ((overChains_query_le sparse (f := fun i => ∑ v, 𝟙[w.l i = w.l v] * f v)
    fun _ => sum_nonneg fun v _ => mul_nonneg (ind_nonneg _) (nonneg v)).trans_eq ?_)
  rw [total]
  simp only [link, add_mul, sum_add_distrib, mul_sum, mul_assoc]

end LubyRackoffSix.Words
