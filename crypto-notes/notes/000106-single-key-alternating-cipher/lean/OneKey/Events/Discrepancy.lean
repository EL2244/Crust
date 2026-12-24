import OneKey.Events.MatrixAzuma

/-!
# A sum of matrices over the known entries

Attach a matrix to each possible entry of a permutation, in such a way that the matrices have small norm and that their
average over either side of the entry is flat. The sum over the known entries is then a flat part plus a martingale, so it
cannot put much weight on any rectangle `V × U`. This is the sum-capture theorem, before the matrices are chosen.
-/

noncomputable section
namespace OneKey.Events
open Cryptography Finset Matrix Real

variable {ι X α : Type}

/-- The weight that a matrix puts on the rectangle `V × U`. -/
def total (V U : Finset X) (B : Matrix X X ℝ) : ℝ := ∑ a ∈ V, ∑ b ∈ U, B a b

variable [DecidableEq ι] [DecidableEq X]

/-- The entry of `σ` that is learnt from a query to `σ` or to its inverse. -/
def learnt (σ : Letter ι) (s : Step ι X) : X × X := if s.letter = σ then (s.query, s.answer) else (s.answer, s.query)

theorem table_cons_subset (σ : Letter ι) (s : Step ι X) (past : History ι X) :
    table (s :: past) σ ⊆ (if s.letter.1 = σ.1 then {learnt σ s} else ∅) ∪ table past σ := fun e he => by
  rw [mem_table, List.mem_cons, List.mem_cons] at he
  rw [mem_union, mem_table]
  rcases he with (rfl | old) | (rfl | old)
  · simp [learnt]
  · exact .inr (.inl old)
  · simp [learnt, σ.inv_ne]
  · exact .inr (.inr old)

variable [Fintype X]

theorem total_le_opNorm (V U : Finset X) (B : Matrix X X ℝ) : total V U B ≤ B.opNorm * √(#V) * √(#U) := by
  have length (T : Finset X) : l2Norm (fun a => if a ∈ T then (1 : ℝ) else 0) = √(#T) := by simp [l2Norm_real]
  rw [← length V, ← length U]
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (abs_dotProduct_mulVec_le _ B _))
  simp [total, dotProduct, mulVec]

/-- Nonnegative matrices of norm at most `μ`, one for each entry, whose sums over all inputs and over all outputs have no
coefficient above `μ`. -/
structure Flat (A : X × X → Matrix X X ℝ) (μ : ℝ) : Prop where
  nonneg : ∀ e a b, 0 ≤ A e a b
  norm : ∀ e, (A e).opNorm ≤ μ
  outputs : ∀ u a b, ∑ v, A (u, v) a b ≤ μ
  inputs : ∀ v a b, ∑ u, A (u, v) a b ≤ μ

variable (A : X × X → Matrix X X ℝ) (σ : Letter ι)

/-- The matrix that the query `x` to `τ` is expected to bring. -/
def expected (past : History ι X) (τ : Letter ι) (x : X) : Matrix X X ℝ :=
  (#(free past τ) : ℝ)⁻¹ • ∑ y ∈ free past τ, A (learnt σ ⟨τ, x, y⟩)

/-- What a step brings beyond what was expected. -/
def surprise (past : History ι X) (s : Step ι X) : Matrix X X ℝ :=
  if s.letter.1 = σ.1 then A (learnt σ s) - expected A σ past s.letter s.query else 0

variable {A} {μ : ℝ}

theorem Flat.increments (hA : Flat A μ) (hμ : 0 ≤ μ) : Increments (surprise A σ) σ.1 (2 * μ) where
  silent _ _ other := ite_eq_right other
  centred past τ x := by
    rcases (free past τ).eq_empty_or_nonempty with none | ne
    · rw [none, sum_empty]
    by_cases same : τ.1 = σ.1
    · simp only [surprise, ite_eq_left same, sum_sub_distrib, sum_const]
      rw [expected, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_pos.2 ne.card_pos).ne', one_smul,
        sub_self]
    · exact sum_eq_zero fun _ _ => ite_eq_right same
  bounded past s := by
    have mean : (expected A σ past s.letter s.query).opNorm ≤ μ := by
      rw [expected, opNorm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
      refine div_le_of_le_mul₀ (by positivity) hμ ((opNorm_sum_le _ _).trans ?_)
      exact (sum_le_sum fun y _ => hA.norm _).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
    unfold surprise
    split_ifs
    · linarith [opNorm_sub_le (A (learnt σ s)) (expected A σ past s.letter s.query), hA.norm (learnt σ s)]
    · rw [opNorm_zero]
      positivity

/-- While at least `N'` answers are possible, no coefficient of the expected matrix exceeds `μ / N'`. -/
theorem Flat.expected_le (hA : Flat A μ) (hμ : 0 ≤ μ) {past : History ι X} {τ : Letter ι} {N' : ℝ} (pos : 0 < N')
    (room : N' ≤ #(free past τ)) (x a b : X) : expected A σ past τ x a b ≤ μ / N' := by
  rw [expected, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, inv_mul_eq_div]
  refine div_le_div₀ hμ ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hA.nonneg _ a b).trans ?_) pos room
  by_cases same : τ = σ
  · simpa only [learnt, ite_eq_left same] using hA.outputs x a b
  · simpa only [learnt, ite_eq_right same] using hA.inputs x a b

/-- The weight of the known entries on a rectangle is at most a flat part plus the weight of the surprises. -/
theorem Flat.sum_total_le (hA : Flat A μ) (hμ : 0 ≤ μ) (V U : Finset X) {N' : ℝ} (pos : 0 < N') (h : History ι X)
    (room : N' + used h σ.1 ≤ Fintype.card X) :
    ∑ e ∈ table h σ, total V U (A e) ≤ used h σ.1 * (#V * (#U * (μ / N'))) + total V U (sumAlong (surprise A σ) h) := by
  induction h with
  | nil => simp [sumAlong, used, total]
  | cons s past ih =>
    have nonneg (e : X × X) : 0 ≤ total V U (A e) := sum_nonneg fun a _ => sum_nonneg fun b _ => hA.nonneg e a b
    have split := (sum_le_sum_of_subset_of_nonneg (table_cons_subset σ s past) fun e _ _ => nonneg e).trans
      ((le_add_of_nonneg_right (sum_nonneg fun e _ => nonneg e)).trans_eq sum_union_inter)
    rw [used_cons] at room ⊢
    rw [sumAlong, surprise]
    split_ifs at room split ⊢ with same
    · have known : (#(OneKey.outputs (table past s.letter)) : ℝ) ≤ used past σ.1 :=
        Nat.cast_le.2 (card_image_le.trans (same ▸ card_table_le_used past s.letter))
      push_cast at room ⊢
      have many : N' ≤ #(free past s.letter) := by
        rw [free, card_compl, Nat.cast_sub (card_le_univ _)]
        linarith
      have flat := sum_le_sum (s := V) fun a _ => sum_le_sum (s := U) fun b _ => hA.expected_le σ hμ pos many s.query a b
      have before := ih (by linarith)
      simp only [total, sum_singleton, Matrix.add_apply, Matrix.sub_apply, sum_add_distrib, sum_sub_distrib, sum_const,
        nsmul_eq_mul] at flat split before ⊢
      linarith
    · rw [sum_empty, zero_add] at split
      rw [zero_add]
      exact split.trans (ih room)

/-- With high probability, the bound holds for all rectangles at once. -/
theorem Flat.discrepancy [Fintype ι] (hA : Flat A μ) (hμ : 0 ≤ μ) {D : QueryAlg (ι × Bool × X) X α} {budget : ι → ℕ}
    (hD : Within D budget) {N' t : ℝ} (pos : 0 < N') (room : N' + budget σ.1 ≤ Fintype.card X) (ht : 0 < t) :
    ((unif (World ι X)).pr fun ω => ∃ V U : Finset X,
      μ * (budget σ.1 * #V * #U / N' + 2 * t * √(budget σ.1) * √(#V) * √(#U)) <
        ∑ e ∈ table (history D ω) σ, total V U (A e)) ≤ 2 * Fintype.card X * exp (-t ^ 2 / 2) := by
  refine le_trans (Law.pr_mono _ fun ω ⟨V, U, heavy⟩ => ?_) ((hA.increments σ hμ).azuma hD (by positivity) ht)
  refine not_le.1 fun small => not_le.2 heavy ?_
  have few : (used (history D ω) σ.1 : ℝ) ≤ budget σ.1 := Nat.cast_le.2 (hD.used_le ω σ.1)
  calc _ ≤ _ := hA.sum_total_le σ hμ V U pos (history D ω) (by linarith)
    _ ≤ budget σ.1 * (#V * (#U * (μ / N'))) + 2 * μ * √(budget σ.1) * t * √(#V) * √(#U) :=
      add_le_add (mul_le_mul_of_nonneg_right few (by positivity)) ((total_le_opNorm V U _).trans (by gcongr))
    _ = _ := by ring

end OneKey.Events
