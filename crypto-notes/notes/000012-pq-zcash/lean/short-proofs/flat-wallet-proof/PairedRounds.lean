import AlgebraicRounds

/-! Rounds that fold two variables at once. -/
open Polynomial Finset
namespace SampledLists
open Pt
open UniformProbability (Pr Pr_mono Pr_false)
variable {K : Type} [Field K] [Fintype K]
local notation "q" => (Fintype.card K : ℚ)

def bi {e : ℕ} (c : Fin (e + 1) → Fin (e + 1) → K) (x y : K) : K :=
  ∑ a : Fin (e + 1), ∑ b : Fin (e + 1), x ^ (a : ℕ) * y ^ (b : ℕ) * c a b
lemma Pr_bi {e : ℕ} {c : Fin (e + 1) → Fin (e + 1) → K} (h : c ≠ 0) :
    Pr (fun z : K × K => bi c z.2 z.1 = 0) ≤ (2 * e : ℕ) / q := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  refine (Pr_step (fun y : K => ∑ b : Fin (e + 1), y ^ (b : ℕ) * c a b = 0) _ (c := e / q) (by positivity)
    fun y n => le_trans (Pr_mono fun x k => ?_) (Pr_pow (w := e + 1)
      (c := fun a => ∑ b : Fin (e + 1), y ^ (b : ℕ) * c a b) fun z => n (congrFun z a))).trans
    ((add_le_add (Pr_pow ha) le_rfl).trans (le_of_eq (by simp; ring)))
  simpa only [bi, mul_sum, mul_assoc] using k

variable {e : ℕ} (a0 b0 : Fin (e + 1)) (μ : Fin (e + 1) → Fin (e + 1) → K)
/-- V's update; h a0 b0 has coefficient 0, so it is not sent -/
def up2 (h : Fin (e + 1) → Fin (e + 1) → K) (x y v : K) : K :=
  bi h x y + x ^ (a0 : ℕ) * y ^ (b0 : ℕ) * (v - ∑ a, ∑ b, μ a b * h a b)
/-- claim v = Σ μ_ab c_ab + ρ, new claim c(x,y) + x^a0 y^b0 ρ: the error is a nonzero polynomial -/
theorem round2 (hμ : μ a0 b0 = 1) (c h : Fin (e + 1) → Fin (e + 1) → K) (ρ v : K) :
    (v ≠ ∑ a, ∑ b, μ a b * c a b + ρ → ∃ d : Fin (e + 1) → Fin (e + 1) → K, d ≠ 0 ∧ ∀ x y,
      up2 a0 b0 μ h x y v - (bi c x y + x ^ (a0 : ℕ) * y ^ (b0 : ℕ) * ρ) = bi d x y) ∧
    ∀ x y, up2 a0 b0 μ c x y (∑ a, ∑ b, μ a b * c a b + ρ) = bi c x y + x ^ (a0 : ℕ) * y ^ (b0 : ℕ) * ρ := by
  refine ⟨fun n => ⟨fun a b => h a b - c a b + if b = b0 then if a = a0 then
    v - ρ - ∑ a, ∑ b, μ a b * h a b else 0 else 0, fun z => n ?_, fun x y => ?_⟩, fun x y => by simp [up2]⟩
  · have := congrArg (fun d => ∑ a, ∑ b, μ a b * d a b) z
    simp only [mul_add, mul_sub (μ _ _) (h _ _), sum_add_distrib, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq',
      mem_univ, ite_true, hμ, Pi.zero_apply, sum_const_zero] at this
    linear_combination this
  · simp only [up2, bi, mul_add, mul_sub _ (h _ _), sum_add_distrib, sum_sub_distrib, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    ring

/-- a function of degree ≤ e in each variable has coefficients -/
theorem bi_exists (he : e < Fintype.card K) (f : K → K → K)
    (h1 : ∀ y, ∃ g : K[X], g.natDegree ≤ e ∧ ∀ x, f x y = g.eval x)
    (h2 : ∀ x, ∃ g : K[X], g.natDegree ≤ e ∧ ∀ y, f x y = g.eval y) :
    ∃ c : Fin (e + 1) → Fin (e + 1) → K, ∀ x y, f x y = bi c x y := by
  classical
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := e + 1) he
  choose g g1 g2 using h2
  have ev : ∀ (p : K[X]) (x : K), p.natDegree ≤ e → p.eval x = ∑ a : Fin (e + 1), x ^ (a : ℕ) * p.coeff a :=
    fun p x d => by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le d), Finset.sum_range]; simp only [mul_comm]
  refine ⟨fun a b => ∑ s ∈ S, (Lagrange.basis S id s).coeff a * (g s).coeff b, fun x y => ?_⟩
  obtain ⟨p, p1, p2⟩ := h1 y
  rw [p2, Lagrange.eq_interpolate (s := S) (v := id) (f := p) (Set.injOn_id _)
    (degree_le_natDegree.trans_lt (by rw [hS]; exact_mod_cast Nat.lt_succ_of_le p1)), Lagrange.interpolate_apply,
    eval_finsetSum]
  simp only [bi, mul_sum]
  rw [← Fintype.sum_prod_type', sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [eval_mul, eval_C, id, ← p2, g2, ev _ y (g1 s), ev _ x (by
    rw [Lagrange.natDegree_basis (Set.injOn_id _) hs, hS]; simp), mul_comm, sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem S_true {F0 I U : Type} [Field F0] [Algebra F0 K] [Fintype I] [Fintype U] (g : RingAut K)
    (hg : ∀ a, g (algebraMap F0 K a) = algebraMap F0 K a) (b : U → K) (w : I → K) (bit : I → U → F0) :
    ∑ u, b u * g (∑ i, w i * algebraMap F0 K (bit i u)) = ∑ i, g (w i) * ∑ u, bit i u • b u := by
  simp only [map_sum, map_mul, hg, mul_sum, Algebra.smul_def]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end SampledLists
#print axioms SampledLists.S_true
