import StatisticalDifference.LowerBound.Instances

/-!
# No difference of two entropies decides the problem with few queries

On the hard instances, the average of such a difference is almost the same whether the answer is yes or no. To open a constant
margin between the two takes `2 ^ Ω(R)` queries.
-/

noncomputable section
namespace StatisticalDifference.LowerBound
open Complexity Cryptography Real

variable {m q : ℕ} {α β ε N low high : ℝ} {v : FunctionPair m → ℝ}

/-- `v C` is the difference between the output entropies of two algorithms with `q` queries to `C` and at most `N + 1` bits of
output. -/
def IsEntropyDifference (q : ℕ) (N : ℝ) (v : FunctionPair m → ℝ) : Prop :=
  ∃ (Y Y' : Type) (_ : Fintype Y) (_ : Fintype Y') (X : Law (QueryAlg _ _ Y)) (X' : Law (QueryAlg _ _ Y')),
    FewQueries X q ∧ FewQueries X' q ∧ logb 2 (Fintype.card Y) ≤ N + 1 ∧ logb 2 (Fintype.card Y') ≤ N + 1 ∧
      ∀ C, v C = outputEntropy X C - outputEntropy X' C

/-- `v` is at least `high` on yes-instances, and at most `low` on no-instances. -/
def Decides (α β high low : ℝ) (v : FunctionPair m → ℝ) : Prop :=
  ∀ C : FunctionPair m, (α ≤ C.distance → high ≤ v C) ∧ (C.distance ≤ β → v C ≤ low)

namespace IsEntropyDifference

theorem abs_le (h : IsEntropyDifference q N v) (C : FunctionPair m) : |v C| ≤ N + 1 := by
  obtain ⟨Y, Y', _, _, X, X', -, -, short, short', eq⟩ := h
  rw [eq, outputEntropy, outputEntropy, abs_sub_le_iff]
  exact ⟨by linarith [(X.map (·.run C)).entropy_le_logb_card, (X'.map (·.run C)).entropy_nonneg],
    by linarith [(X'.map (·.run C)).entropy_le_logb_card, (X.map (·.run C)).entropy_nonneg]⟩

/-- There are pairs at distance 0 and pairs at distance 1, so at least one query is needed. -/
theorem one_le_queries (h : IsEntropyDifference q N v) (decides : Decides α β high low v) (m0 : 0 < m) (β0 : 0 ≤ β) (α1 : α ≤ 1)
    (margin : low < high) : 1 ≤ q := by
  refine Nat.one_le_iff_ne_zero.2 fun zero => ?_
  obtain ⟨Y, Y', _, _, X, X', few, few', -, -, eq⟩ := zero ▸ h
  let equal : FunctionPair m := fun _ _ => 0
  let disjoint : FunctionPair m := fun z _ => z.1
  have blind {Y : Type} {X : Law (QueryAlg _ _ Y)} (few : FewQueries X 0) : outputEntropy X disjoint = outputEntropy X equal :=
    congrArg Law.entropy <| X.map_congr_support fun A hA =>
      A.run_congr fun z asked => absurd (List.length_pos_of_mem asked) (not_lt.2 (few A hA equal))
  have near : equal.distance = 0 := statDist_eq_zero_iff.2 rfl
  have far : 1 ≤ disjoint.distance := le_trans (by simp [FunctionPair.output, disjoint, Law.pr_pure])
    (close_statDist (disjoint.output 0) (disjoint.output 1) (· ⟨0, m0⟩ = 0))
  linarith [(decides disjoint).1 (α1.trans far), (decides equal).2 (near.trans_le β0), eq disjoint, eq equal,
    blind few, blind few']

/-- On hard instances, each query adds at most `2 ε` to the margin. -/
theorem margin_le (h : IsEntropyDifference q N v) (decides : Decides α β high low v) {yes no : Law (FunctionPair m)}
    (hard : HardInstances α β ε N yes no) (two : 2 ≤ N) (le : q ≤ N) (high1 : high ≤ 1) (low1 : -1 ≤ low) :
    high - low ≤ 2 * (q * ε) + 44 / N := by
  have N0 : 0 < N := by linarith
  -- The pairs that break the promise are too rare to move the average.
  have average (D : Law (FunctionPair m)) {bad : FunctionPair m → Prop} (f : FunctionPair m → ℝ) (rare : D.pr bad ≤ 6 / N ^ 2)
      (good : ∀ C, ¬bad C → f C ≤ 0) (always : ∀ C, f C ≤ 2 * N) : D.ex f ≤ 12 / N := by
    classical
    calc D.ex f ≤ D.ex fun C => if bad C then 2 * N else 0 := D.ex_mono fun C => by split_ifs with h; exacts [always C, good C h]
      _ ≤ 6 / N ^ 2 * (2 * N) := by rw [Law.ex_ite, mul_zero, add_zero]; exact mul_le_mul_of_nonneg_right rare (by linarith)
      _ = 12 / N := by field_simp; norm_num
  have far := average yes (high - v ·) hard.far (fun C good => sub_nonpos.2 ((decides C).1 (not_lt.1 good)))
    fun C => by linarith [neg_le_of_abs_le (h.abs_le C)]
  have near := average no (v · - low) hard.near (fun C good => sub_nonpos.2 ((decides C).2 (not_lt.1 good)))
    fun C => by linarith [le_of_abs_le (h.abs_le C)]
  obtain ⟨Y, Y', _, _, X, X', few, few', short, short', eq⟩ := h
  simp only [eq, Law.ex_sub, Law.ex_const] at far near
  linarith [le_of_abs_le (hard.alike few le short), neg_le_of_abs_le (hard.alike few' le short'),
    show 44 / N = 2 * (12 / N) + 2 * (10 / N) by ring]

/-- An entropy difference that decides Statistical Difference with a constant margin needs `2 ^ Ω(R)` queries. -/
theorem many_queries (h : IsEntropyDifference q N v) (decides : Decides α β high low v) (long : 224 ≤ m)
    (hN : N = 2 ^ (m / 16 : ℝ)) (β0 : 0 ≤ β) (α1 : α ≤ 1) (gap : 1 / N ≤ α - β) (high1 : high ≤ 1) (low1 : -1 ≤ low)
    (margin : 1 / 100 ≤ high - low) : min (2 ^ (R α β / 128) * ((high - low) / 4)) N ≤ q := by
  rcases le_total N q with many | few
  · exact min_le_of_right_le many
  refine min_le_of_left_le ?_
  have pos : (0 : ℝ) < 2 ^ (R α β / 128) := by positivity
  rcases le_total (R α β) 16 with small | large
  · have one : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (h.one_le_queries decides (by omega) β0 α1 (by linarith))
    have two : (2 : ℝ) ^ (R α β / 128) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (rpow_one 2)
    linarith [mul_le_mul_of_nonneg_left (by linarith : high - low ≤ 2) pos.le]
  have size : N ^ 16 = 2 ^ m := by
    rw [hN, ← rpow_natCast, ← rpow_mul zero_le_two, ← rpow_natCast 2 m]
    exact congrArg _ (by push_cast; ring)
  have big : 2 ^ 14 ≤ N := by
    rw [hN, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ (by norm_num)).2 (by exact_mod_cast long))
  obtain ⟨yes, no, hard⟩ := exists_hardInstances (by linarith) size β0 α1 gap large
  have bound := h.margin_le decides hard (by linarith) few high1 low1
  have error : 44 / N ≤ 1 / 200 := (div_le_iff₀ (by linarith)).2 (by linarith)
  rw [mul_one_div] at bound
  exact (le_div_iff₀' pos).1 (by linarith)

end IsEntropyDifference

end StatisticalDifference.LowerBound
