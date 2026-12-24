import BackdooredHashes.Information.Erasures

/-!
# Summing over the answers

An answer may make the read bits of `x` far from uniform. But it is only one bit. So the law `X` after the answer is at
most `k` times the law `X₀` before it, where `k` is `2` on average. This is inequality (8.4), and such a bound persists
while positions are fixed.
-/

noncomputable section
namespace BackdooredHashes

variable {I : Type} {η k : ℝ} {X X₀ : Source I} {j : I}

/-- The law `X` is at most `k` times the law `X₀`. -/
def Dominated (X X₀ : Source I) (k : ℝ) : Prop := ∀ φ : (I → Bit) → ℝ, (∀ x, 0 ≤ φ x) → X.ex φ ≤ k * X₀.ex φ

theorem Dominated.one_le (h : Dominated X X₀ k) : 1 ≤ k := by simpa using h (fun _ => 1) fun _ => zero_le_one

theorem dominated_cond {E : (I → Bit) → Prop} (pos : 0 < X.pr E) : Dominated (X.cond E) X (X.pr E)⁻¹ := by
  intro φ nonneg
  classical
  rw [Law.ex_cond pos, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (X.ex_mono fun x => by split_ifs; exacts [le_rfl, nonneg x]) (inv_nonneg.2 pos.le)

/-- There are only two answers. -/
theorem ex_inv_pr_answer_le (X : Source I) (f : (I → Bit) → Bit) : (X.ex fun x => (X.pr (f · = f x))⁻¹) ≤ 2 := by
  refine ((X.map f).ex_eq_sum fun v => ((X.map f).pr (· = v))⁻¹).trans_le ?_
  rw [sum_bit]
  exact (add_le_add mul_inv_le_one mul_inv_le_one).trans_eq one_add_one_eq_two

/-- What the factor `k` becomes when both laws are restricted at `j`. -/
def factor (X X₀ : Source I) (k : ℝ) (j : I) : Option Bit → ℝ
  | none => k
  | some u => k * chance X₀ j u / chance X j u

theorem Dominated.reveal (h : Dominated X X₀ k) {x : I → Bit} (hx : x ∈ X.support) :
    Dominated (restrict X j (some (x j))) (restrict X₀ j (some (x j))) (factor X X₀ k j (some (x j))) := by
  intro φ nonneg
  have part := h (fun x' => if x' j = x j then φ x' else 0) fun x' => by split_ifs; exacts [nonneg x', le_rfl]
  rw [← X.pr_mul_ex_cond (· j = x j), ← X₀.pr_mul_ex_cond (· j = x j)] at part
  have pos : 0 < chance X j (x j) := Law.pr_pos_iff.2 ⟨x, hx, rfl⟩
  rw [factor, div_mul_eq_mul_div, le_div_iff₀ pos, mul_comm, mul_assoc]
  exact part

theorem Dominated.fix (h : Dominated X X₀ k) {u : Option Bit} (hu : u ∈ (symbol η X j).support) :
    Dominated (restrict X j u) (restrict X₀ j u) (factor X X₀ k j u) := by
  obtain ⟨x, hx, hu⟩ := Law.mem_support_bind.1 hu
  obtain ⟨_ | _, -, rfl⟩ := Law.mem_support_map.1 hu
  exacts [h.reveal hx, h]

/-- Weighted by the new factor, a mean over `X` is at most `k` times a mean over `X₀`. -/
theorem ex_factor_reveal (hk : 0 ≤ k) {φ : Bit → ℝ} (nonneg : ∀ u, 0 ≤ φ u) :
    (X.ex fun x => factor X X₀ k j (some (x j)) * φ (x j)) ≤ k * X₀.ex fun x => φ (x j) := by
  rw [ex_bit X j fun u => factor X X₀ k j (some u) * φ u, ex_bit, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases never : chance X j u = 0
  · simpa [never] using mul_nonneg hk (mul_nonneg (chance_nonneg X₀ j u) (nonneg u))
  · exact le_of_eq (by rw [factor]; field_simp)

theorem ex_factor_fix (h0 : 0 ≤ η) (h1 : η ≤ 1) (hk : 0 ≤ k) {φ : Option Bit → ℝ} (nonneg : ∀ u, 0 ≤ φ u) :
    ((symbol η X j).ex fun u => factor X X₀ k j u * φ u) ≤ k * (symbol η X₀ j).ex φ := by
  have kept := ex_factor_reveal (X := X) (X₀ := X₀) (j := j) hk fun u => nonneg (some u)
  rw [ex_symbol _ _ h0 h1, ex_symbol _ _ h0 h1, factor]
  linarith [mul_le_mul_of_nonneg_left kept (sub_nonneg.2 h1)]

end BackdooredHashes
