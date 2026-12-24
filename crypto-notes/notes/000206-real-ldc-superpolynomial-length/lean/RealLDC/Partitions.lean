import RealLDC.Partitions.Entropy

/-!
# Cutting the edges into blocks that expand (Section 5)

Each set `I` of queries gets a partition `P I` of the edges. One minimization of entropies makes the blocks of the
larger sets small enough to expand, and leaves most blocks of the single queries large. The vectors play no part.

Here `v i σ` is the `i`th vertex of the edge `σ`. The empty set of queries gets a partition too, which is never used.
-/

noncomputable section

namespace RealLDC

open Finset Real
open scoped BigOperators

variable {E V : Type} [Fintype E] {q : ℕ} {κ : ℝ} {v : Fin q → E → V} {P : Finset (Fin q) → Setoid E}

/-- Lemma 5.1(a). Larger sets have coarser partitions, and a block of the query `i` has a common `i`th vertex. -/
structure IsNested (v : Fin q → E → V) (P : Finset (Fin q) → Setoid E) : Prop where
  mono : Monotone P
  vertex : ∀ i, ConstOnBlocks (P {i}) (v i)

/-- Lemma 5.1(c). The partitions `P` and `P'` refine `Q`, and in each block of `Q` the bipartite graph between their
blocks expands: two small sets of vertices cannot keep most of their edges between themselves. -/
structure Expands (κ : ℝ) (P P' Q : Setoid E) : Prop where
  le_left : P ≤ Q
  le_right : P' ≤ Q
  pr_and_le : ∀ σ (X X' : E → Prop), ConstOnBlocks P X → ConstOnBlocks P' X' →
    ((blockLaw Q σ).pr fun τ => X τ ∧ X' τ) ^ (2 - κ) ≤ exp 2 * (blockLaw Q σ).pr X * (blockLaw Q σ).pr X'

theorem Expands.symm {P P' Q : Setoid E} (h : Expands κ P P' Q) : Expands κ P' P Q :=
  ⟨h.le_right, h.le_left, fun σ X X' hX hX' => by
    rw [Law.pr_congr _ fun _ => and_comm, mul_right_comm]
    exact h.pr_and_le σ X' X hX' hX⟩

/-- The function to be minimized. It rewards cutting the blocks of the larger sets, and penalizes loss of degree. -/
def Φ (κ : ℝ) (P : Finset (Fin q) → Setoid E) : ℝ :=
  ∑ i, entropy (P {i}) - q * κ * ∑ K with 2 ≤ #K, entropy (P K)

/-- A system of partitions that minimizes `Φ`. -/
structure MinimizesΦ (κ : ℝ) (v : Fin q → E → V) (P : Finset (Fin q) → Setoid E) : Prop extends IsNested v P where
  le : ∀ P', IsNested v P' → Φ κ P ≤ Φ κ P'

omit [Fintype E] in
/-- The system in which the single queries have their coarsest possible partitions. -/
theorem isNested_sup (v : Fin q → E → V) : IsNested v fun I => I.sup fun i => Setoid.ker (v i) :=
  ⟨fun _ _ h => sup_mono h, fun i => by simp only [sup_singleton]; exact fun _ _ h => h⟩

theorem exists_minimizesΦ (κ : ℝ) (v : Fin q → E → V) : ∃ P, MinimizesΦ κ v P := by
  obtain ⟨P, nested, min⟩ := Set.exists_min_image {P | IsNested v P} (Φ κ) (Set.toFinite _) ⟨_, isNested_sup v⟩
  exact ⟨P, nested, min⟩

variable [Nonempty E]

namespace MinimizesΦ

/-! ## Most degrees stay large -/

/-- On average, the logarithms of the degrees drop by no more than the greatest possible reward. -/
theorem expect_loss_le (h : MinimizesΦ κ v P) (hκ : 0 ≤ κ) :
    𝔼 σ, ∑ i, log (#(block (Setoid.ker (v i)) σ) / #(block (P {i}) σ)) ≤ q * κ * (2 ^ q * log (Fintype.card E)) := by
  have weight : 0 ≤ q * κ := by positivity
  have reward : ∑ K with 2 ≤ #K, entropy (P K) ≤ 2 ^ q * log (Fintype.card E) :=
    calc _ ≤ ∑ K, entropy (P K) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => entropy_nonneg _
      _ ≤ ∑ _ : Finset (Fin q), log (Fintype.card E) := sum_le_sum fun _ _ => entropy_le _
      _ = _ := by simp
  have compare := (h.le _ (isNested_sup v)).trans
    (sub_le_self _ (mul_nonneg weight (sum_nonneg fun _ _ => entropy_nonneg _)))
  simp only [Φ, sup_singleton] at compare
  simp only [expect_sum_comm, ← entropy_sub, sum_sub_distrib]
  linarith [mul_le_mul_of_nonneg_left reward weight]

theorem large [Fintype V] (h : MinimizesΦ κ v P) (hκ : 0 ≤ κ) {Δ : ℝ} (hΔ : 1 < Δ) (hq : 10 * q ≤ √√Δ)
    (degree : Δ * Fintype.card V ≤ Fintype.card E) (small : q * κ * (2 ^ q * log (Fintype.card E)) ≤ log Δ / 40) :
    8 / 10 ≤ ℙ σ : E, ∀ i, √Δ ≤ #(block (P {i}) σ) := by
  obtain ⟨δ, hδ, hq, root, rfl⟩ : ∃ δ : ℝ, 1 < δ ∧ 10 * q ≤ δ ∧ √Δ = δ ^ 2 ∧ Δ = δ ^ 4 :=
    ⟨√√Δ, lt_sqrt_of_sq_lt (lt_sqrt_of_sq_lt (by simpa)), hq, (sq_sqrt (sqrt_nonneg _)).symm, by
      rw [pow_mul _ 2 2, sq_sqrt (sqrt_nonneg _), sq_sqrt (by linarith)]⟩
  have pos : 0 < δ := by linarith
  have nonneg (σ i) := log_card_block_div_nonneg (show P {i} ≤ Setoid.ker (v i) from h.vertex i) σ
  -- Few edges lose a factor `δ` of a degree.
  have loses : (ℙ σ : E, log δ ≤ ∑ i, log (#(block (Setoid.ker (v i)) σ) / #(block (P {i}) σ))) ≤ 1 / 10 := by
    refine (Law.pr_ge_le _ (fun σ => sum_nonneg fun i _ => nonneg σ i) (log_pos hδ)).trans ?_
    rw [ex_unif_eq_expect, div_le_iff₀ (log_pos hδ)]
    rw [log_pow] at small
    push_cast at small
    linarith [h.expect_loss_le hκ]
  -- Few edges have a vertex of degree below `δ³` to begin with.
  have low : (ℙ σ : E, ∃ i, #(block (Setoid.ker (v i)) σ) < δ ^ 3) ≤ 1 / 10 := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / δ) fun i => ?_).trans ?_
    · refine (pr_card_block_lt_le (v i) (by positivity)).trans ?_
      rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) pos]
      linarith
    · rw [Fintype.card_fin, mul_one_div, div_le_iff₀ pos]
      linarith
  suffices (ℙ σ : E, ¬∀ i, √(δ ^ 4) ≤ #(block (P {i}) σ)) ≤ 1 / 10 + 1 / 10 by rw [Law.pr_not] at this; linarith
  refine (Law.pr_le_add _ fun σ bad => ?_).trans (add_le_add loses low)
  obtain ⟨i, hi⟩ := not_forall.1 bad
  refine (le_or_gt (δ ^ 3) #(block (Setoid.ker (v i)) σ)).imp (fun high => ?_) fun h => ⟨i, h⟩
  refine le_trans (log_le_log pos ?_) (single_le_sum (fun i _ => nonneg σ i) (mem_univ i))
  rw [le_div_iff₀ (card_block_pos _ _)]
  linarith [mul_le_mul_of_nonneg_left (root ▸ (not_le.1 hi).le) pos.le]

/-! ## The blocks expand -/

/-- Cut a set `Z` off, in the partition of `K` and in all finer ones. The reward is at most the penalty. -/
theorem reward_le_penalty (h : MinimizesΦ κ v P) (hκ : 0 ≤ κ) {K : Finset (Fin q)} (hK : 2 ≤ #K) (Z : Finset E) :
    q * κ * (entropy (split (P K) Z) - entropy (P K)) ≤ ∑ i ∈ K, (entropy (split (P {i}) Z) - entropy (P {i})) := by
  let P' (L : Finset (Fin q)) := if L ⊆ K then split (P L) Z else P L
  have finer (L) : P' L ≤ P L := by simp only [P']; split_ifs; exacts [split_le _ _, le_rfl]
  have nested : IsNested v P' := by
    refine ⟨fun L M le => ?_, fun i => (h.vertex i).mono (finer _)⟩
    by_cases hM : M ⊆ K
    · simpa only [P', ite_eq_left hM, ite_eq_left (Subset.trans le hM)] using split_mono (h.mono le) Z
    · exact (finer L).trans ((h.mono le).trans_eq (ite_eq_right hM).symm)
  have reward : entropy (P' K) - entropy (P K) ≤ ∑ L with 2 ≤ #L, (entropy (P' L) - entropy (P L)) :=
    single_le_sum (fun L _ => sub_nonneg.2 (entropy_anti (finer L))) (by simpa)
  have penalty : ∑ i ∈ K, (entropy (split (P {i}) Z) - entropy (P {i})) = ∑ i, (entropy (P' {i}) - entropy (P {i})) := by
    rw [← sum_subset (subset_univ K) fun i _ hi => by simp [P', hi]]
    exact sum_congr rfl fun i hi => by simp [P', hi]
  have compare := h.le P' nested
  rw [show P' K = split (P K) Z from ite_eq_left Subset.rfl, sum_sub_distrib] at reward
  rw [Φ, Φ] at compare
  rw [penalty, sum_sub_distrib]
  linarith [mul_le_mul_of_nonneg_left reward (show 0 ≤ q * κ by positivity)]

/-- Expansion in logarithmic form: cut off the edges `Z` between `X` and `X'`. -/
theorem log_le (h : MinimizesΦ κ v P) (hκ : 0 ≤ κ) {I J : Finset (Fin q)} (hK : 2 ≤ #(I ∪ J)) {X X' Z : Finset E} {σ : E}
    (hX : ∀ σ ∈ X, block (P I) σ ⊆ X) (hX' : ∀ σ ∈ X', block (P J) σ ⊆ X')
    (ne : Z.Nonempty) (hZ : Z ⊆ X) (hZ' : Z ⊆ X') (hβ : Z ⊆ block (P (I ∪ J)) σ) :
    κ * log (#(block (P (I ∪ J)) σ) / #Z) ≤ 2 + log (#X / #Z) + log (#X' / #Z) := by
  have z : (0 : ℝ) < #Z := Nat.cast_pos.2 (card_pos.2 ne)
  have p : (0 : ℝ) < #Z / Fintype.card E := div_pos z (Nat.cast_pos.2 Fintype.card_pos)
  have hq : #(I ∪ J) ≤ q := by simpa using card_le_univ (I ∪ J)
  have q0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have nonneg {X} (hZ : Z ⊆ X) : 0 ≤ log (#X / #Z) := log_nonneg ((one_le_div z).2 (Nat.cast_le.2 (card_le_card hZ)))
  have penalty (i) (hi : i ∈ I ∪ J) : entropy (split (P {i}) Z) - entropy (P {i}) ≤
      #Z / Fintype.card E * (2 + log (#X / #Z) + log (#X' / #Z)) := by
    have sub {L} (hi : i ∈ L) := block_mono (h.mono (singleton_subset_iff.2 hi))
    rcases mem_union.1 hi with hi | hi
    · exact (entropy_split_sub_le (fun τ hτ => (sub hi τ).trans (hX τ hτ)) hZ ne).trans
        (mul_le_mul_of_nonneg_left (by linarith [nonneg hZ']) p.le)
    · exact (entropy_split_sub_le (fun τ hτ => (sub hi τ).trans (hX' τ hτ)) hZ' ne).trans
        (mul_le_mul_of_nonneg_left (by linarith [nonneg hZ]) p.le)
  refine le_of_mul_le_mul_left ?_ (mul_pos q0 p)
  calc _ = q * κ * (#Z / Fintype.card E * log (#(block (P (I ∪ J)) σ) / #Z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_entropy_split_sub hβ) (mul_nonneg q0.le hκ)
    _ ≤ _ := h.reward_le_penalty hκ hK Z
    _ ≤ _ := sum_le_card_nsmul _ _ _ penalty
    _ ≤ _ := by
      rw [nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hq) (mul_nonneg p.le (by linarith [nonneg hZ, nonneg hZ']))

private theorem rpow_le_of_log_le {b x x' z : ℝ} (hb : 0 < b) (hx : 0 < x) (hx' : 0 < x') (hz : 0 < z)
    (h : κ * log (b / z) ≤ 2 + log (x / z) + log (x' / z)) : (z / b) ^ (2 - κ) ≤ exp 2 * (x / b) * (x' / b) := by
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp]
  simp (disch := positivity) only [log_div] at h ⊢
  linarith

theorem expands (h : MinimizesΦ κ v P) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) {I J : Finset (Fin q)} (hK : 2 ≤ #(I ∪ J)) :
    Expands κ (P I) (P J) (P (I ∪ J)) := by
  classical
  refine ⟨h.mono subset_union_left, h.mono subset_union_right, fun σ X X' hX hX' => ?_⟩
  have closed {L} (hL : L ⊆ I ∪ J) {X : E → Prop} (hX : ConstOnBlocks (P L) X) :
      ∀ τ ∈ (block (P (I ∪ J)) σ).filter X, block (P L) τ ⊆ (block (P (I ∪ J)) σ).filter X := fun τ hτ x hx => by
    simp only [mem_filter, mem_block] at hτ hx ⊢
    exact ⟨Setoid.trans' _ (h.mono hL hx) hτ.1, hX hx ▸ hτ.2⟩
  rcases eq_empty_or_nonempty {τ ∈ block (P (I ∪ J)) σ | X τ ∧ X' τ} with empty | ne
  · refine le_trans ?_ (mul_nonneg (mul_nonneg (exp_pos 2).le (Law.pr_nonneg _ _)) (Law.pr_nonneg _ _))
    rw [blockLaw, pr_unifOn, empty, card_empty, Nat.cast_zero, zero_div, zero_rpow (by linarith)]
  · have left : {τ ∈ block (P (I ∪ J)) σ | X τ ∧ X' τ} ⊆ (block (P (I ∪ J)) σ).filter X := fun _ => by simp +contextual
    have right : {τ ∈ block (P (I ∪ J)) σ | X τ ∧ X' τ} ⊆ (block (P (I ∪ J)) σ).filter X' := fun _ => by simp +contextual
    have pos {s : Finset E} (h : s.Nonempty) : (0 : ℝ) < #s := Nat.cast_pos.2 (card_pos.2 h)
    rw [blockLaw, pr_unifOn, pr_unifOn, pr_unifOn]
    exact rpow_le_of_log_le (card_block_pos _ _) (pos (ne.mono left)) (pos (ne.mono right)) (pos ne)
      (h.log_le hκ hK (closed subset_union_left hX) (closed subset_union_right hX') ne left right (filter_subset _ _))

end MinimizesΦ

/-- **Lemma 5.1.** A hypergraph with `Δ` edges for each vertex has nested partitions whose blocks expand, and in which
the vertices of most edges keep a degree of `√Δ`. -/
theorem exists_partitions [Fintype V] (v : Fin q → E → V) {Δ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (hΔ : 1 < Δ)
    (hq : 10 * q ≤ √√Δ) (degree : Δ * Fintype.card V ≤ Fintype.card E)
    (small : q * κ * (2 ^ q * log (Fintype.card E)) ≤ log Δ / 40) :
    ∃ P, IsNested v P ∧ (8 / 10 ≤ ℙ σ : E, ∀ i, √Δ ≤ #(block (P {i}) σ)) ∧
      ∀ I J, 2 ≤ #(I ∪ J) → Expands κ (P I) (P J) (P (I ∪ J)) := by
  obtain ⟨P, h⟩ := exists_minimizesΦ κ v
  exact ⟨P, h.toIsNested, h.large hκ hΔ hq degree small, fun _ _ => h.expands hκ hκ'⟩

end RealLDC
