import CliqueToHypergraph.Forgery.Weights
import Shared.LinearAlgebra.Sums

/-!
# Products of rows (Section 2.1)

A product of rows of clique vertices looks like the row of a new clique vertex, and any other product looks like a
random row. Two different products are independent outside the clique, and hence nearly orthogonal. All of this comes
from one symmetry: the law of the graph is unchanged when one row is multiplied by a fresh random row.
-/

noncomputable section

namespace CliqueToHypergraph.Forgery

open Finset

variable {C : Type} {t n : ℕ} {Y : Finset (Fin n)} {YB : Fin t → Finset (Fin n)} {YC S S' : Finset C}

/-! ## Random rows -/

/-- A row that is +1 on `Y` and random elsewhere. -/
def cliqueRow (Y : Finset (Fin n)) : Law (Fin n → ℝ) := Law.pi fun q => (randomSign (if q ∈ Y then 1 else 0)).map sgn

/-- The row of a new clique vertex on all the parts `B i`. -/
def cliqueRows (YB : Fin t → Finset (Fin n)) : Law (Fin t → Fin n → ℝ) := Law.pi fun i => cliqueRow (YB i)

theorem isRow_of_mem_cliqueRows {w : Fin t → Fin n → ℝ} (h : w ∈ (cliqueRows YB).support) (i : Fin t) :
    IsRow (YB i) (w i) := by
  choose x hx e using fun q => Law.mem_support_map.1 (Law.mem_support_pi.1 (Law.mem_support_pi.1 h i) q)
  refine ⟨fun q => by rw [← e, abs_sgn], fun q hq => ?_⟩
  rw [← e, show x q = true by simpa [hq, randomSign_one, Law.support_pure] using hx q, sgn_true]

theorem ex_cliqueRows_mul {w : Fin t → Fin n → ℝ} (hw : ∀ i, IsRow (YB i) (w i)) (F : (Fin t → Fin n → ℝ) → ℝ) :
    ((cliqueRows YB).ex fun z => F fun i q => z i q * w i q) = (cliqueRows YB).ex F := by
  have one (i : Fin t) : ((cliqueRow (YB i)).map fun z q => z q * w i q) = cliqueRow (YB i) :=
    (Law.pi_map _ fun q x => x * w i q).symm.trans (congrArg _ (funext fun q => Law.ext' ((hw i).ex_sgn_mul q)))
  exact congrArg (·.ex F)
    ((Law.pi_map _ fun i (z : Fin n → ℝ) q => z q * w i q).symm.trans (congrArg Law.pi (funext one)))

/-- A random row is nearly orthogonal to any fixed vector of signs. -/
theorem ex_abs_inner_le (sparse : Y.card ≤ 2 * √n) {a : Fin n → ℝ} (ha : ∀ q, |a q| = 1) :
    ((cliqueRow Y).ex fun z => |∑ q, a q * z q|) ≤ 3 * √n := by
  have mean : |(cliqueRow Y).ex fun z => ∑ q, a q * z q| ≤ 2 * √n := by
    rw [cliqueRow, Law.ex_pi_sum _ univ fun q (x : ℝ) => a q * x]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) sparse)
    simp only [Law.ex_map, Law.ex_const_mul, ex_randomSign_sgn]
    simp [ha, apply_ite clip, apply_ite abs, clip_of_abs_le abs_one.le]
  have variance : ((cliqueRow Y).variance fun z => ∑ q, a q * z q) ≤ n := by
    rw [cliqueRow, Law.variance_pi_sum _ univ fun q (x : ℝ) => a q * x]
    exact (sum_le_sum fun q _ => Law.ex_sub_ex_sq_le (randomSign _) (u := fun x => a q * sgn x)
      fun x => by rw [abs_mul, ha, abs_sgn, mul_one]).trans (by simp)
  refine (Law.ex_abs_le_sqrt_ex_sq _ _).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  have mean := pow_le_pow_left₀ (abs_nonneg _) mean 2
  rw [sq_abs] at mean
  rw [Law.variance_eq] at variance
  linarith [Real.sq_sqrt n.cast_nonneg, n.cast_nonneg (α := ℝ)]

/-- The square of a sub-Gaussian variable has a bounded exponential moment. -/
theorem ex_exp_sq_le {Ω : Type} {μ : Law Ω} {X : Ω → ℝ} {v : ℝ} (hv : 0 < v) (narrow : μ.SubGaussian X v)
    (centered : μ.ex X = 0) : (μ.ex fun ω => Real.exp (X ω ^ 2 / (4 * v))) ≤ 12 := by
  classical
  let level (ω : Ω) : ℕ := ⌊X ω ^ 2 / (4 * v)⌋₊
  have tail (j : ℕ) : μ.pr (level · = j) ≤ 2 * Real.exp (-(2 * j)) := by
    refine le_trans (μ.pr_mono fun ω e => ?_) ((narrow.abs (Real.sqrt_nonneg (j * (4 * v)))).trans_eq ?_)
    · rw [centered, sub_zero, ← Real.sqrt_sq_eq_abs, ← e]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity)))
    · rw [Real.sq_sqrt (by positivity), show j * (4 * v) / (2 * v) = 2 * j by field_simp; ring]
  calc _ ≤ μ.ex fun ω => ∑ j ∈ μ.support.image level, if level ω = j then Real.exp (j + 1) else 0 :=
        μ.ex_mono_support fun ω hω => by
          rw [sum_ite_eq, ite_eq_left (mem_image_of_mem _ hω)]; exact Real.exp_le_exp.2 (Nat.lt_floor_add_one _).le
    _ ≤ 2 * Real.exp 1 * ∑ j ∈ μ.support.image level, Real.exp (-1) ^ j := by
        rw [μ.ex_sum, mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [μ.ex_ite, mul_zero, add_zero]
        refine (mul_le_mul_of_nonneg_right (tail j) (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        exact congrArg (2 * Real.exp ·) (by ring)
    _ ≤ 2 * Real.exp 1 * (2 * Real.exp (-1) ^ 0) := mul_le_mul_of_nonneg_left
        (Real.sum_pow_le_two_mul_pow (Real.exp_pos _).le Real.exp_neg_one_lt_half.le fun _ _ => Nat.zero_le _)
        (by positivity)
    _ ≤ 12 := by rw [pow_zero]; linarith [Real.exp_one_lt_three]

/-! ## Products -/

/-- The product of the rows of the vertices `S`, on all the parts `B i`. -/
def products (cb : CrossEdges t n C) (S : Finset C) (i : Fin t) : Fin n → ℝ := rowProduct cb i S

theorem abs_products (cb : CrossEdges t n C) (S : Finset C) (i : Fin t) (q : Fin n) : |products cb S i q| = 1 := by
  simp only [products, rowProduct, abs_prod, abs_sgn, prod_const_one]

variable [Fintype C]

theorem isRow_products (inside : S ⊆ YC) {cb : CrossEdges t n C} (h : cb ∈ (crossEdges YC YB).support) (i : Fin t) :
    IsRow (YB i) (products cb S i) := by
  refine ⟨abs_products cb S i, fun q hq => prod_eq_one fun c hc => ?_⟩
  have edge : cb ((i, c), q) = true := by
    simpa [inside hc, hq, randomSign_one, Law.support_pure] using Law.mem_support_pi.1 h ((i, c), q)
  rw [edge, sgn_true]

/-- Multiply the row of a vertex `c` by a fresh row that is +1 wherever the row of `c` must be. This changes a product
that contains `c`, and not one that does not. -/
theorem ex_products_refresh {c : C} (hS : c ∈ S) (hS' : c ∉ S') (D : Fin t → Finset (Fin n))
    (forced : c ∈ YC → ∀ i, YB i ⊆ D i) (F : (Fin t → Fin n → ℝ) → (Fin t → Fin n → ℝ) → ℝ) :
    ((crossEdges YC YB).ex fun cb => F (products cb S) (products cb S')) = (crossEdges YC YB).ex fun cb =>
      (cliqueRows D).ex fun z => F (fun i q => z i q * products cb S i q) (products cb S') := by
  classical
  rw [Law.ex_comm]
  refine ((cliqueRows D).ex_const _).symm.trans (Law.ex_congr_support _ fun z hz => ?_)
  have hz := isRow_of_mem_cliqueRows hz
  let flip (x : (Fin t × C) × Fin n) (b : Bool) : Bool := if x.1.2 = c ∧ z x.1.1 x.2 ≠ 1 then !b else b
  have invariant : ((crossEdges YC YB).map fun cb x => flip x (cb x)) = crossEdges YC YB := by
    refine (Law.pi_map _ flip).symm.trans (congrArg _ (funext fun x => Law.ext' fun φ => ?_))
    by_cases flipped : x.1.2 = c ∧ z x.1.1 x.2 ≠ 1
    · have free : ¬ (x.1.2 ∈ YC ∧ x.2 ∈ YB x.1.1) := fun h =>
        flipped.2 ((hz _).clique _ (forced (flipped.1 ▸ h.1) _ h.2))
      simp only [flip, ite_eq_left flipped, ite_eq_right free, Law.ex_map]
      simp [ex_randomSign, add_comm]
    · simp only [flip, ite_eq_right flipped, Law.ex_map]
  have effect (cb : CrossEdges t n C) (S : Finset C) : products (fun x => flip x (cb x)) S
      = fun i q => (if c ∈ S then z i q else 1) * products cb S i q := by
    funext i q
    rw [← prod_ite_eq' S c fun _ => z i q, products, products, rowProduct, rowProduct, ← prod_mul_distrib]
    refine prod_congr rfl fun c' _ => ?_
    rcases (abs_eq zero_le_one).1 ((hz i).sign q) with h | h <;> by_cases hc : c' = c <;> norm_num [flip, h, hc]
  conv_lhs => rw [← invariant]
  simp only [Law.ex_map, effect, ite_eq_left hS, ite_eq_right hS', one_mul]

private theorem ex_mul_of_mem {c : C} (hS : c ∈ S) (hS' : c ∉ S') (inside : S ⊆ YC) (F G : (Fin t → Fin n → ℝ) → ℝ) :
    ((crossEdges YC YB).ex fun cb => F (products cb S) * G (products cb S'))
      = (cliqueRows YB).ex F * (crossEdges YC YB).ex fun cb => G (products cb S') := by
  rw [ex_products_refresh hS hS' YB (fun _ _ => Subset.rfl) fun w w' => F w * G w', ← Law.ex_const_mul]
  exact Law.ex_congr_support _ fun cb h => by rw [Law.ex_mul_const, ex_cliqueRows_mul (isRow_products inside h)]

/-- A product of rows of clique vertices is distributed as the row of a new clique vertex. -/
theorem ex_products (nonempty : S.Nonempty) (inside : S ⊆ YC) (F : (Fin t → Fin n → ℝ) → ℝ) :
    ((crossEdges YC YB).ex fun cb => F (products cb S)) = (cliqueRows YB).ex F := by
  obtain ⟨c, hc⟩ := nonempty
  simpa only [Law.ex_const, mul_one] using ex_mul_of_mem (YB := YB) hc (notMem_empty c) inside F fun _ => 1

/-- Two different such products are independent. -/
theorem ex_products_mul (ne : S ≠ S') (nonempty : S.Nonempty) (nonempty' : S'.Nonempty) (inside : S ⊆ YC)
    (inside' : S' ⊆ YC) (F : (Fin t → Fin n → ℝ) → ℝ) :
    ((crossEdges YC YB).ex fun cb => F (products cb S) * F (products cb S')) = (cliqueRows YB).ex F ^ 2 := by
  obtain ⟨c, hc⟩ := not_forall.1 (mt Finset.ext ne)
  by_cases hS : c ∈ S
  · rw [ex_mul_of_mem hS (by tauto) inside, ex_products nonempty' inside', pow_two]
  · rw [Law.ex_congr _ fun _ => mul_comm _ _, ex_mul_of_mem (by tauto) hS inside', ex_products nonempty inside, pow_two]

private theorem ex_exp_sq_of_mem {c : C} (hS : c ∈ S) (hS' : c ∉ S') (D : Fin t → Finset (Fin n))
    (forced : c ∈ YC → ∀ i, YB i ⊆ D i) (i : Fin t) {T : Finset (Fin n)} (free : ∀ q ∈ T, q ∉ D i) {v : ℝ} (hv : 0 < v)
    (few : T.card ≤ v) : ((crossEdges YC YB).ex fun cb =>
      Real.exp ((∑ q ∈ T, products cb S i q * products cb S' i q) ^ 2 / (4 * v))) ≤ 12 := by
  rw [ex_products_refresh hS hS' D forced fun w w' => Real.exp ((∑ q ∈ T, w i q * w' i q) ^ 2 / (4 * v))]
  refine Law.ex_le_const _ fun cb => ?_
  let X (q : Fin n) (x : ℝ) : ℝ := x * products cb S i q * products cb S' i q
  refine (Law.ex_pi_apply (fun i => cliqueRow (D i)) i fun z => Real.exp ((∑ q ∈ T, X q (z q)) ^ 2 / (4 * v))).trans_le
    (ex_exp_sq_le hv ((Law.SubGaussian.pi_sum (X := X) fun q _ => Law.subGaussian_of_abs_le (c := 1) ?_).mono ?_) ?_)
  · intro x hx
    obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 hx
    simp only [X, abs_mul, abs_sgn, abs_products, mul_one, le_rfl]
  · simpa using few
  · refine (Law.ex_pi_sum _ T X).trans (sum_eq_zero fun q hq => ?_)
    simp only [X, Law.ex_map, Law.ex_mul_const, ite_eq_right (free q hq), ex_randomSign_sgn, clip_zero, zero_mul]

/-- Different products are nearly orthogonal outside the clique. -/
theorem ex_exp_overlap_le (ne : S ≠ S') (hn : 0 < n) (i : Fin t) : ((crossEdges YC YB).ex fun cb =>
    Real.exp ((∑ q ∈ (YB i)ᶜ, products cb S i q * products cb S' i q) ^ 2 / (4 * n))) ≤ 12 := by
  obtain ⟨c, hc⟩ := not_forall.1 (mt Finset.ext ne)
  wlog hS : c ∈ S generalizing S S'
  · simpa only [mul_comm (products _ S' _ _)] using this ne.symm (by tauto) (by tauto)
  exact ex_exp_sq_of_mem hS (by tauto) YB (fun _ _ => Subset.rfl) i (fun _ => mem_compl.1) (Nat.cast_pos.2 hn)
    (Nat.cast_le.2 (card_finset_fin_le _))

/-- A product that involves a vertex outside the clique is nearly balanced on every set. -/
theorem ex_exp_balance_le (outside : ¬ S ⊆ YC) (i : Fin t) {T : Finset (Fin n)} {v : ℝ} (hv : 0 < v)
    (few : T.card ≤ v) :
    ((crossEdges YC YB).ex fun cb => Real.exp ((∑ q ∈ T, products cb S i q) ^ 2 / (4 * v))) ≤ 12 := by
  obtain ⟨c, hS, hc⟩ := not_subset.1 outside
  simpa only [products, rowProduct, prod_empty, mul_one] using
    ex_exp_sq_of_mem (YB := YB) hS (notMem_empty c) (fun _ => ∅) (absurd · hc) i (fun q _ => notMem_empty q) hv few

end CliqueToHypergraph.Forgery
