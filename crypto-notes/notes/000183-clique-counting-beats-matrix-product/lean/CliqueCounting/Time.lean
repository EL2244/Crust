import CliqueCounting.Counting
import CliqueCounting.Model.FastMultiplication

/-!
# Theorem 1.1 and the `k`-clique hypothesis

The paper deals with the rational coefficients of the bilinear algorithm by computing modulo a suitable number. We stay with the
integers: we clear the denominators, and divide them out of each product.
-/

namespace CliqueCounting

open Complexity.WordRAM Filter Finset Model

/-- A word RAM can compute with integer constants. -/
theorem wordRAM_hasConstants (α : ℝ) (Input : ℕ → Type) [∀ n, Stored (Input n)] {d : ℕ} (pos : 0 < d) :
    (wordRAM α Input).HasConstants (fun _ => Int.castRingHom _) d where
  coefficients c _ hk := wordRAM_has.2 <| Lookup.self.map_short hk.weaken fun hk h => by
    refine hk.prod _ ?_ (univ.sup fun p : _ × _ => (c p.1 p.2).natAbs) fun _ _ =>
      le_sup (f := fun p : _ × _ => (c p.1 p.2).natAbs) (mem_univ (_, _))
    exact .app (fun _ j => c _ (_, j)) _ (.app (fun _ i j => c _ (i, j)) _ (.app (fun _ t i j => c t (i, j)) _
      (.lamConst fun _ => .lamConst fun _ => .lamConst fun _ => .const _) (by fast)) (by fast)) (by fast)
  divide hk _ h := wordRAM_has.2 <| ((wordRAM_has.1 h).pair (.const (hk.fast_pow d).weaken)).map fun h =>
    fast_exactQuotient h.snd (h.fst.congr fun _ => by rw [Nat.cast_pow]; rfl) fun _ => Nat.pow_pos pos

theorem two_le_ω : 2 ≤ ω := Shared.two_le_matMulExponent ℚ

/-- A word RAM multiplies integer matrices with every exponent above `ω`. -/
theorem onGraphs_multiplies (α : ℝ) {τ : ℝ} (h : ω < τ) : (onGraphs α).Multiplies τ := by
  obtain ⟨b, r, A, one, hb, hr, few⟩ := exists_bilinear h
  obtain ⟨A, d, pos, scale⟩ := A.exists_int one
  exact multiplies_of_bilinear A (scale ▸ wordRAM_hasConstants α _ pos) hb hr (two_le_ω.trans_lt h) few

/-- The saving `ε` in the proof of Theorem 1.1. -/
noncomputable def saving (δ : ℚ) : ℝ := Grid.η δ * (ω - 2) / 2

section
variable {δ : ℚ} (hδ : 0 < δ) (half : δ ≤ (ω - 2) / 2)
include hδ half

private theorem lt_one : δ < 1 := by
  have : ω ≤ 3 := Shared.matMulExponent_le_three ℚ
  exact_mod_cast show (δ : ℝ) < 1 by linarith

theorem saving_pos : 0 < saving δ :=
  half_pos (mul_pos (Grid.η_pos hδ) (by linarith [(Rat.cast_pos (K := ℝ)).2 hδ]))

private theorem saving_le : saving δ ≤ (ω - 2) / 4 := by
  have := mul_le_mul_of_nonneg_right (Grid.η_lt_half hδ (lt_one hδ half)).le (sub_nonneg.2 two_le_ω)
  rw [saving]
  linarith

/-- The clique sum, before logarithmic factors are counted. A part of the saving pays for taking `τ` a little above `ω`. -/
theorem sums_below {K j : ℕ} (hK : 2 ≤ K) (hj : 1 ≤ j) (r : ℕ) :
    ∃ α, (onGraphs α).Sums (3 * K * j + r) ∧ 2 ≤ α ∧ α < j * (K * ω - saving δ) + r := by
  have pos := saving_pos hδ half
  have two : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have one : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨τ, above, close⟩ : ∃ τ, ω < τ ∧ K * τ = K * ω + saving δ / 2 :=
    ⟨ω + saving δ / 2 / K, lt_add_of_pos_right _ (div_pos (half_pos pos) (by linarith)),
      by rw [mul_add, mul_div_cancel₀ _ (by linarith)]⟩
  have twice : Grid.η δ * (ω - 2) = 2 * saving δ := by rw [saving]; ring
  have large : 2 ≤ K * τ - 2 * saving δ := by
    linarith [mul_le_mul_of_nonneg_right two (zero_le_two.trans two_le_ω), saving_le hδ half, two_le_ω]
  refine ⟨j * (K * τ - 2 * saving δ) + r,
    saves hδ (lt_one hδ half) half (onGraphs_multiplies _ above) (by linarith) hK j r (by rw [twice]), ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right one (zero_le_two.trans large), r.cast_nonneg (α := ℝ)]
  · linarith [mul_lt_mul_of_pos_left (show K * τ - 2 * saving δ < K * ω - saving δ by linarith) (one_pos.trans_le one)]

/-- The same for all large `k`. -/
theorem sums_large_below : ∀ᶠ k : ℕ in atTop, ∃ α, (onGraphs α).Sums k ∧ 2 ≤ α ∧ α < (ω / 3 - saving δ / 7) * k := by
  have pos := saving_pos hδ half
  filter_upwards [eventually_grouped (a := 2 * ω - saving δ) (s := saving δ / 42)
    (by linarith [saving_le hδ half, two_le_ω]) (by linarith)] with k ⟨groups, cost⟩
  obtain ⟨α, sums, two, lt⟩ := sums_below hδ half le_rfl groups (k % 6)
  rw [Nat.div_add_mod k 6] at sums
  rw [Nat.cast_ofNat] at lt
  exact ⟨α, sums, two, by linarith⟩

/-- **Theorem 1.1 and Remark 5.1 with the saving of the proof.** The theorem is the case `j = 1`, `r = 0`, and the remark is the
case `K = 2`, `r ≤ 5`. -/
theorem countsCliques_saving {K j : ℕ} (hK : 2 ≤ K) (hj : 1 ≤ j) (r : ℕ) :
    CountsCliques (3 * K * j + r) (j * (K * ω - saving δ) + r) :=
  let ⟨_, sums, two, lt⟩ := sums_below hδ half hK hj r
  sums.countsCliques two lt

/-- The last bound of **Remark 5.1**. -/
theorem countsCliques_saving_large : ∀ᶠ k : ℕ in atTop, CountsCliques k ((ω / 3 - saving δ / 7) * k) :=
  (sums_large_below hδ half).mono fun _ ⟨_, sums, two, lt⟩ => sums.countsCliques two lt

end

/-- **Theorem 1.1.** -/
theorem faster_than_one_product : FasterThanOneProduct := fun hω =>
  let ⟨_, hδ, _, half⟩ := exists_parameter (sub_pos.2 hω)
  ⟨_, saving_pos hδ half, fun K hK => by simpa using countsCliques_saving hδ half hK le_rfl 0⟩

/-- **Remark 5.1.** -/
theorem saving_grows_linearly : SavingGrowsLinearly := fun hω =>
  let ⟨_, hδ, _, half⟩ := exists_parameter (sub_pos.2 hω)
  ⟨_, by linarith [saving_pos hδ half], countsCliques_saving_large hδ half⟩

/-- **The `k`-clique hypothesis can hold only if `ω = 2`.** -/
theorem hypothesis_needs_omega_two : HypothesisNeedsOmegaTwo := by
  refine ⟨fun K hK hard => ?_, fun hard => ?_⟩ <;> refine le_antisymm (le_of_not_gt fun hω => ?_) two_le_ω <;>
    obtain ⟨δ, hδ, -, half⟩ := exists_parameter (sub_pos.2 hω) <;> have pos := saving_pos hδ half
  · obtain ⟨_, sums, two, lt⟩ := sums_below hδ half hK le_rfl 0
    rw [mul_one, add_zero] at sums
    exact hard (K * ω - saving δ) (by push_cast; linarith) (sums.detectsCliques two (by simpa using lt))
  · exact hard ⟨_, by linarith, (sums_large_below hδ half).mono fun _ ⟨_, sums, two, lt⟩ => sums.detectsCliques two lt⟩

end CliqueCounting
