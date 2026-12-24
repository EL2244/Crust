import LatticeGap.Simulation.Spread
import LatticeGap.Smoothing.RankSum
/-!
# The coefficients span (Lemma 11.1, the abort)

The paper bounds the probability of a hyperplane through the covering radius. Here the bound comes from the smoothing
theorem itself: the tuples on one line are among those that its sum counts.
-/
noncomputable section
namespace LatticeGap
open Matrix Submodule

variable {n k q : ℕ} [Fact q.Prime] {E : Type} [Fintype E] {f : (Fin n → ZMod q) → ℝ} {χ : Law E}
  {μ : Law ((Fin n → ZMod q) × E)}

/-- Every vector is a combination of the rows of `V`. -/
def Spans (V : Matrix (Fin k) (Fin n) (ZMod q)) : Prop := Function.Surjective (· ᵥ* V)

/-- The tuples on one line have rank at most 1. -/
theorem line_le_rankSum (hf : ∀ y, 0 ≤ f y) {y : Fin n → ZMod q} (hy : y ≠ 0) :
    ((∑ i : ZMod q, f (i • y)) ^ 2 / q) ^ k ≤ rankSum k f := by
  classical
  have one_le : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (NeZero.pos q)
  have nonneg (Y : Matrix (Fin k ⊕ Fin k) (Fin n) (ZMod q)) : 0 ≤ ∏ a, f (Y a) := Finset.prod_nonneg fun _ _ => hf _
  have injective : Function.Injective fun c : Fin k ⊕ Fin k → ZMod q => vecMulVec c y := fun c d h =>
    let ⟨j, hj⟩ := Function.ne_iff.1 hy
    funext fun a => mul_right_cancel₀ hj (congrFun (congrFun h a) j)
  calc _ = (∏ _a : Fin k ⊕ Fin k, ∑ i : ZMod q, f (i • y)) / (q : ℝ) ^ k := by
        simp [div_pow, ← pow_mul, two_mul]
    _ = ∑ c : Fin k ⊕ Fin k → ZMod q, (∏ a, f (vecMulVec c y a)) / (q : ℝ) ^ k := by
      rw [Fintype.prod_sum, Finset.sum_div]
      rfl
    _ ≤ ∑ Y ∈ Finset.univ.map ⟨_, injective⟩, (∏ a, f (Y a)) / (q : ℝ) ^ (k * Y.rank) := by
      rw [Finset.sum_map]
      exact Finset.sum_le_sum fun c _ => div_le_div_of_nonneg_left (nonneg _) (by positivity)
        (pow_le_pow_right₀ one_le (mul_le_of_le_one_right k.zero_le (rank_vecMulVec_le c y)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun Y _ _ =>
      div_nonneg (nonneg Y) (by positivity)

theorem IsSpread.pr_hyperplane_le (h : IsSpread μ f χ) (hk : k ≠ 0) (small : rankSum k f ≤ 4) {y : Fin n → ZMod q}
    (hy : y ≠ 0) : (μ.pr fun x => y ⬝ᵥ x.1 = 0) ≤ 2 / √q := by
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have line : (∑ i : ZMod q, f (i • y)) ^ 2 / q ≤ 4 := by
    refine (le_total _ 1).elim (fun le => le.trans (by norm_num)) fun ge => ?_
    exact (le_self_pow₀ ge hk).trans ((line_le_rankSum h.nonneg hy).trans small)
  have square := (pow_le_pow_left₀ (mul_nonneg pos.le (μ.pr_nonneg _)) (h.mul_pr_hyperplane_le y) 2).trans
    ((div_le_iff₀ pos).1 line)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, Real.sq_sqrt pos.le, le_div_iff₀ pos]
  exact le_of_mul_le_mul_right (by linarith) pos

/-- Vectors that avoid every hyperplane stay independent until they span. -/
theorem pr_dependent_le (ν : Law (Fin n → ZMod q)) {p : ℝ} (hp : 0 ≤ p) (avoids : ∀ y ≠ 0, ν.pr (y ⬝ᵥ · = 0) ≤ p) :
    ∀ k : ℕ, ((ν.iid (Fin k)).pr fun V => span (ZMod q) (Set.range V) ≠ ⊤ ∧ ¬ LinearIndependent (ZMod q) V) ≤ k * p
  | 0 => by simp [linearIndependent_empty_type]
  | k + 1 => by
    let stuck (V : Fin k → Fin n → ZMod q) (v) := span (ZMod q) (Set.range V) ≠ ⊤ ∧ v ∈ span (ZMod q) (Set.range V)
    have rare (V) : ν.pr (stuck V) ≤ p := by
      by_cases full : span (ZMod q) (Set.range V) = ⊤
      · simpa [stuck, full] using hp
      obtain ⟨v, hv⟩ := not_forall.1 (eq_top_iff'.not.1 full)
      obtain ⟨y, normal, one⟩ := exists_mem_perp_dotProduct_eq_one hv
      exact (ν.pr_mono fun u hu => mem_perp'.1 normal u hu.2).trans (avoids y (by rintro rfl; simp at one))
    rw [Law.iid, Law.pi_finCons, Nat.cast_succ, add_mul, one_mul]
    refine ((ν.prod (ν.iid (Fin k))).pr_le_add
      (E := fun x => span (ZMod q) (Set.range (Fin.cons x.1 x.2 : Fin (k + 1) → Fin n → ZMod q)) ≠ ⊤ ∧
        ¬ LinearIndependent (ZMod q) (Fin.cons x.1 x.2 : Fin (k + 1) → Fin n → ZMod q))
      (F := fun x => span (ZMod q) (Set.range x.2) ≠ ⊤ ∧ ¬ LinearIndependent (ZMod q) x.2)
      (G := fun x => stuck x.2 x.1) fun x ⟨proper, dependent⟩ => ?_).trans (add_le_add ?_ ?_)
    · have smaller : span (ZMod q) (Set.range x.2) ≠ ⊤ := ne_top_of_le_ne_top proper
        (span_mono fun _ ⟨i, hi⟩ => ⟨i.succ, by simpa using hi⟩)
      rw [linearIndependent_finCons] at dependent
      tauto
    · simpa only [Law.pr_prod, Law.ex_const] using pr_dependent_le ν hp avoids k
    · exact (Law.ex_prod' _ _ _).trans_le (Law.ex_le_const _ rare)

theorem IsSpread.pr_not_spans_le (h : IsSpread μ f χ) (hk : k ≠ 0) (enough : n ≤ k) (small : rankSum k f ≤ 4) :
    ((μ.iid (Fin k)).pr fun X => ¬ Spans (.of fun i => (X i).1)) ≤ k * (2 / √q) := by
  have bound := pr_dependent_le (μ.map Prod.fst) (by positivity) (fun y hy => h.pr_hyperplane_le hk small hy) k
  rw [Law.iid, Law.pi_map, Law.pr_map] at bound
  refine (Law.pr_mono _ fun X fails => ?_).trans bound
  have proper : span (ZMod q) (Set.range fun i => (X i).1) ≠ ⊤ := fun full => fails fun v => by
    obtain ⟨b, rfl⟩ := (mem_span_range_iff_exists_fun (ZMod q)).1 (eq_top_iff'.1 full v)
    exact ⟨b, funext fun j => by simp [vecMul, dotProduct]⟩
  refine ⟨proper, fun independent => proper (eq_top_of_finrank_eq (le_antisymm (finrank_le _) ?_))⟩
  simpa [finrank_span_eq_card independent] using enough

end LatticeGap
