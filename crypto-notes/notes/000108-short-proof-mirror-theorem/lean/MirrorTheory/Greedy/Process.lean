import Shared.Probability.Basic
/-!
# The greedy process (Section 4.1)

Independent random sets are placed one after another, each conditioned to avoid the earlier ones, and are never moved again.

The paper's symmetry is needed only to compute the first forecasts, so the files in this folder do without it. They assume only
that no point is much more likely to be covered than a uniform point would be.
-/
noncomputable section
open Finset

namespace MirrorTheory

/-- The union bound for a random set to meet `U`. -/
theorem le_pr_disjoint {Ω : Type} {ν : Law (Finset Ω)} {p : ℝ} (h : ∀ x, ν.pr (x ∈ ·) ≤ p) (U : Finset Ω) :
    1 - #U * p ≤ ν.pr (Disjoint · U) := by
  have meets : (ν.pr fun B => ¬Disjoint B U) ≤ ν.pr fun B => ∃ x ∈ U, x ∈ B :=
    Law.pr_mono _ fun B h => (not_disjoint_iff.1 h).imp fun _ => And.symm
  linarith [ν.pr_not (Disjoint · U), ν.pr_exists_mem_le_card_mul U fun x _ => h x]

/-- Random subsets `B₀, …, B_k` of `Ω` with distributions `μ j` and sizes `n j`. Apart from `B₀`, the largest come first. -/
structure Greedy (Ω : Type) [DecidableEq Ω] where
  N : ℝ
  k : ℕ
  μ : ℕ → Law (Finset Ω)
  n : ℕ → ℕ
  w : ℕ → ℝ
  N_pos : 0 < N
  card_eq : ∀ j ≤ k, ∀ B ∈ (μ j).support, #B = n j
  point_le : ∀ j ≤ k, ∀ x, (μ j).pr (x ∈ ·) ≤ n j / N
  large : ∀ j ∈ Icc 1 k, 2 ≤ n j ∧ 2 ≤ w j
  n_sorted : ∀ i ≤ k, ∀ j ∈ Ico 1 i, n i ≤ n j
  w_sorted : ∀ i ≤ k, ∀ j < i, w i ≤ w j
  intersection : ∀ i ≤ k, ∀ j ∈ Ico 1 i, ∀ S ∈ (μ i).support, ∀ B ∈ (μ j).support, #(S ∩ B) ≤ w i
  codegree : ∀ i ∈ Icc 1 k, ∀ x y, x ≠ y → ((μ i).pr fun B => x ∈ B ∧ y ∈ B) ≤ w i / N
  small : (∑ j ∈ range (k + 1), w j * (n j : ℝ) ^ 2) / N ≤ 1 / 8

namespace Greedy
variable {Ω : Type} [DecidableEq Ω] (P : Greedy Ω) {i j : ℕ} {U B : Finset Ω}

/-- Conditioning a set to avoid the earlier ones raises no probability by more than this factor. -/
scoped notation "θ" => (16 / 15 : ℝ)

/-! ## The parameters -/

/-- For `w = n`, the sum of the cubes of the sizes, over `N`. -/
def s : ℝ := (∑ j ∈ range (P.k + 1), P.w j * (P.n j : ℝ) ^ 2) / P.N

/-- Twice the head start. -/
def m : ℝ := (∑ j ∈ Icc 1 P.k, (P.n j : ℝ) * (P.n j - 1)) / P.N

/-- The mean number of collisions between two sets beyond the first. -/
def repeats (i j : ℕ) : ℝ := (P.μ i).ex fun S => (P.μ j).ex fun B => (#(S ∩ B) - 1 : ℕ)

/-- The gain from repeats. -/
def γ : ℝ := ∑ i ∈ Icc 1 P.k, ∑ j ∈ range i, P.repeats i j

/-- The square of a size, over `N`. -/
def load (j : ℕ) : ℝ := (P.n j : ℝ) ^ 2 / P.N

/-- The total load. -/
def κ : ℝ := ∑ j ∈ range (P.k + 1), P.load j

/-- The total load without `B₀`. -/
def κ' : ℝ := ∑ j ∈ Icc 1 P.k, P.load j

/-- The number of points that are covered before step `i`. -/
def σ (i : ℕ) : ℕ := ∑ j ∈ range i, P.n j

theorem σ_succ (i : ℕ) : P.σ (i + 1) = P.σ i + P.n i := sum_range_succ _ _

theorem s_le : P.s ≤ 1 / 8 := P.small

theorem load_nonneg (j : ℕ) : 0 ≤ P.load j := div_nonneg (sq_nonneg _) P.N_pos.le

theorem κ'_nonneg : 0 ≤ P.κ' := sum_nonneg fun j _ => P.load_nonneg j

theorem repeats_nonneg (i j : ℕ) : 0 ≤ P.repeats i j :=
  Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _

theorem γ_nonneg : 0 ≤ P.γ := sum_nonneg fun i _ => sum_nonneg fun j _ => P.repeats_nonneg i j

theorem two_le_w (hk : 1 ≤ P.k) (hj : j ≤ P.k) : 2 ≤ P.w j := by
  obtain rfl | lt := hj.eq_or_lt
  · exact (P.large _ (mem_Icc.2 ⟨hk, le_rfl⟩)).2
  · exact (P.large _ (mem_Icc.2 ⟨hk, le_rfl⟩)).2.trans (P.w_sorted _ le_rfl _ lt)

theorem κ_le (hk : 1 ≤ P.k) : P.κ ≤ P.s / 2 := by
  rw [κ, s, sum_div, sum_div]
  refine sum_le_sum fun j hj => ?_
  have := mul_le_mul_of_nonneg_right (P.two_le_w hk (Nat.le_of_lt_succ (mem_range.1 hj))) (P.load_nonneg j)
  rw [mul_div_assoc, ← load]
  linarith

theorem κ'_le_κ : P.κ' ≤ P.κ :=
  sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hj).2)) fun j _ _ => P.load_nonneg j

theorem s_nonneg (hk : 1 ≤ P.k) : 0 ≤ P.s := by linarith [P.κ'_nonneg, P.κ'_le_κ, P.κ_le hk]

theorem κ'_le : P.κ' ≤ 1 / 16 := by
  obtain hk | hk := Nat.eq_zero_or_pos P.k
  · simp [κ', hk]
  · linarith [P.κ'_le_κ, P.κ_le hk, P.s_le]

theorem κ'_le_m : P.κ' ≤ 2 * P.m := by
  rw [κ', m, sum_div, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have : (2 : ℝ) ≤ P.n j := by exact_mod_cast (P.large j hj).1
  rw [load, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith) P.N_pos.le

theorem m_nonneg : 0 ≤ P.m := by linarith [P.κ'_le_m, P.κ'_nonneg]

/-- Inequality (4.1). Since the largest sets go first, a set is unlikely to meet the earlier ones. -/
theorem crowding_le (hi : i ≤ P.k) : P.n i * P.σ i / P.N ≤ 1 / 16 := by
  obtain _ | i := i
  · simp [σ]
  have earlier : ∑ j ∈ range i, (P.n (i + 1) : ℝ) * P.n (j + 1) ≤ ∑ j ∈ range i, (P.n (j + 1) : ℝ) ^ 2 :=
    sum_le_sum fun j hj => by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul_right _ (P.n_sorted _ hi (j + 1) (by simpa using hj))
  calc P.n (i + 1) * P.σ (i + 1) / P.N ≤ (∑ j ∈ range (i + 2), (P.n j : ℝ) ^ 2) / P.N := by
        refine div_le_div_of_nonneg_right ?_ P.N_pos.le
        rw [sum_range_succ, σ, Nat.cast_sum, mul_sum, sum_range_succ', sum_range_succ']
        linarith [sq_nonneg ((P.n 0 : ℝ) - P.n (i + 1)), sq_nonneg (P.n 0 : ℝ), sq_nonneg (P.n (i + 1) : ℝ)]
    _ ≤ P.κ := by
        rw [sum_div]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => P.load_nonneg j
    _ ≤ 1 / 16 := by linarith [P.κ_le (by omega), P.s_le]

/-! ## One step -/

/-- The paper's `a_j(U)`: the fraction of the positions of set `j` that are free when `U` is covered. -/
def free (j : ℕ) (U : Finset Ω) : ℝ := (P.μ j).pr (Disjoint · U)

/-- A random free position of set `j`. -/
def draw (j : ℕ) (U : Finset Ω) : Law (Finset Ω) := (P.μ j).cond (Disjoint · U)

theorem free_ge (hj : j ≤ P.k) (hU : #U ≤ P.σ j) : 15 / 16 ≤ P.free j U := by
  have := P.N_pos
  calc 15 / 16 ≤ 1 - P.n j * P.σ j / P.N := by linarith [P.crowding_le hj]
    _ = 1 - P.σ j * (P.n j / P.N) := by ring
    _ ≤ 1 - #U * (P.n j / P.N) := by gcongr
    _ ≤ P.free j U := le_pr_disjoint (P.point_le j hj) U

theorem free_pos (hj : j ≤ P.k) (hU : #U ≤ P.σ j) : 0 < P.free j U := by linarith [P.free_ge hj hU]

theorem card_draw (hj : j ≤ P.k) (hB : B ∈ (P.draw j U).support) : #B = P.n j :=
  P.card_eq j hj B (Law.support_cond_subset _ _ hB)

theorem card_union_draw (hj : j ≤ P.k) (hU : #U ≤ P.σ j) (hB : B ∈ (P.draw j U).support) : #(U ∪ B) ≤ P.σ (j + 1) := by
  rw [σ_succ, ← P.card_draw hj hB]
  exact (card_union_le _ _).trans (by omega)

/-- No position is more than `θ` times as likely as it was before the conditioning. -/
theorem ex_draw_le (hj : j ≤ P.k) (hU : #U ≤ P.σ j) {φ : Finset Ω → ℝ} (hφ : ∀ B, 0 ≤ φ B) :
    (P.draw j U).ex φ ≤ θ * (P.μ j).ex φ := by
  have : P.free j U * (P.draw j U).ex φ ≤ (P.μ j).ex φ :=
    (Law.pr_mul_ex_cond _ _ _).trans_le (Law.ex_mono _ fun B => by split_ifs; exacts [le_rfl, hφ B])
  linarith [mul_le_mul_of_nonneg_right (P.free_ge hj hU) ((P.draw j U).ex_nonneg φ hφ)]

/-- No free position is less likely than it was before the conditioning. -/
theorem le_ex_draw (j : ℕ) (U : Finset Ω) {φ : Finset Ω → ℝ} (hφ : ∀ B, 0 ≤ φ B) :
    ((P.μ j).ex fun B => if Disjoint B U then φ B else 0) ≤ (P.draw j U).ex φ :=
  (Law.pr_mul_ex_cond _ _ _).ge.trans (mul_le_of_le_one_left (Law.ex_nonneg _ φ hφ) (Law.pr_le_one _ _))

/-! ## The whole run -/

/-- `P.run j U i` is the set that is covered before step `i`, if `U` is covered before step `j`. -/
def run (j : ℕ) (U : Finset Ω) : ℕ → Law (Finset Ω)
  | 0 => .pure U
  | i + 1 => if j ≤ i then (run j U i).bind fun U' => (P.draw i U').map (U' ∪ ·) else .pure U

/-- The set that is covered before step `i`. -/
def covered (i : ℕ) : Law (Finset Ω) := P.run 0 ∅ i

@[simp] theorem run_self (j : ℕ) (U : Finset Ω) : P.run j U j = .pure U := by cases j <;> simp [run]

@[simp] theorem covered_zero : P.covered 0 = .pure ∅ := rfl

theorem covered_succ (i : ℕ) : P.covered (i + 1) = (P.covered i).bind fun U => (P.draw i U).map (U ∪ ·) := by
  rw [covered, covered, run, ite_eq_left i.zero_le]

/-- A run begins with its first step. In other words, forecasts are martingales. -/
theorem run_eq_bind (h : j < i) (U : Finset Ω) : P.run j U i = (P.draw j U).bind fun B => P.run (j + 1) (U ∪ B) i := by
  induction i, h using Nat.le_induction with
  | base => simp only [Nat.succ_eq_add_one, run_self]; rw [run, ite_eq_left le_rfl, run_self]; rfl
  | succ i h ih => simp only [run, ite_eq_left (show j ≤ i by omega), ite_eq_left (show j + 1 ≤ i from h), ih, Law.bind_bind]

theorem covered_bind_run (h : j ≤ i) : ((P.covered j).bind fun U => P.run j U i) = P.covered i := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [← ih (by omega), covered_succ, Law.bind_bind, Law.map_bind, P.run_eq_bind h]

theorem card_covered (hi : i ≤ P.k) (hU : U ∈ (P.covered i).support) : #U ≤ P.σ i := by
  induction i generalizing U with
  | zero => simp_all
  | succ i ih =>
    simp only [covered_succ, Law.mem_support_bind, Law.mem_support_map] at hU
    obtain ⟨U, hU, B, hB, rfl⟩ := hU
    exact P.card_union_draw (by omega) (ih (by omega) hU) hB

theorem pr_mem_covered_le (hi : i ≤ P.k) (x : Ω) : (P.covered i).pr (x ∈ ·) ≤ θ * (P.σ i / P.N) := by
  induction i with
  | zero => simp [Law.pr_pure, σ]
  | succ i ih =>
    have hi : i ≤ P.k := by omega
    calc (P.covered (i + 1)).pr (x ∈ ·)
        ≤ (P.covered i).ex fun U => (if x ∈ U then 1 else 0) + θ * (P.n i / P.N) := by
          rw [covered_succ, Law.pr_bind]
          refine Law.ex_mono_support _ fun U hU => ?_
          have new := P.ex_draw_le hi (P.card_covered hi hU) (φ := fun B => if x ∈ B then 1 else 0) fun _ => by positivity
          rw [← Law.pr_eq, ← Law.pr_eq] at new
          have := (P.draw i U).pr_le_add fun B => (mem_union (a := x) (s := U) (t := B)).1
          rw [Law.pr_eq _ fun _ => x ∈ U, Law.ex_const] at this
          rw [Law.pr_map]
          linarith [P.point_le i hi x]
      _ ≤ _ := by
          rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, σ_succ, Nat.cast_add, add_div]
          linarith [ih hi]

/-- The mean number of covered points in a position of set `i`, when that set has its turn. -/
theorem sum_pr_mem_covered_le (hi : i ≤ P.k) (hB : B ∈ (P.μ i).support) : ∑ x ∈ B, (P.covered i).pr (x ∈ ·) ≤ 1 / 15 := by
  refine (sum_le_sum fun x _ => P.pr_mem_covered_le hi x).trans ?_
  have := P.crowding_le hi
  rw [mul_div_assoc] at this
  rw [sum_const, nsmul_eq_mul, P.card_eq i hi B hB]
  linarith

end Greedy
end MirrorTheory
