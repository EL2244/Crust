import SearchToDecision.Labels.SmallRank
import SearchToDecision.Labels.LargeRank
import SearchToDecision.Invariants.Eventually

/-!
# Random codes are rigid

A code is *rigid* if the scalars are its only automorphisms, in a strong sense: even if we allow sparse matrices in place of
monomial ones, and ignore a few columns. This is the sufficient condition in the proof of Lemma 8.1(a). It concerns all sparse
patterns at once, so it applies to candidates that depend on the code.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

section
variable {F ρ ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

/-- No two columns of `Y` are proportional, and only scalars have the effect of sparse column operations. -/
structure Rigid (g : ℕ) (Y : Matrix ρ ι F) : Prop where
  columns : ∀ i j (c : F), (∀ r, Y r i = Y r j * c) → i = j
  scalar : ∀ S : Matrix ρ ρ F, (∀ c : F, ∃ Z, SparseAction g Y (S - c • 1) Z) → ∃ c : F, S = c • 1

omit [DecidableEq F] in
theorem pr_proportional_columns_le :
    ℙ[Y : Matrix ρ ι F, ∃ x : ι × ι × F, x.1 ≠ x.2.1 ∧ ∀ r, Y r x.1 = Y r x.2.1 * x.2.2] ≤
      card ι ^ 2 * (card F : ℝ) ^ ((1 : ℕ) + -card ρ : ℤ) := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / (card F : ℝ) ^ card ρ) ?_).trans_eq ?_
  · rintro ⟨i, j, c⟩
    by_cases same : i = j
    · rw [Law.pr_eq_zero _ fun _ h => h.1 same]
      positivity
    have nonzero : (Pi.single i 1 - Pi.single j c : ι → F) ≠ 0 := fun zero => by simpa [same] using congrFun zero i
    refine le_trans (Law.pr_mono _ fun Y h => ?_) ((pr_unif_comp (law_mulVec (m := ρ) nonzero) (· = 0)).trans ?_).le
    · funext r
      simp only [mulVec, dotProduct_sub, dotProduct_single, mul_one, Pi.zero_apply]
      exact sub_eq_zero.2 (h.2 r)
    · rw [pr_unif_eq, Fintype.card_fun, Nat.cast_pow]
  · simp only [card_zpow_add, _root_.zpow_neg, zpow_natCast, Fintype.card_prod, Nat.cast_mul]
    ring

theorem pr_not_rigid_le {g m t : ℕ} (few : lowWeightCount F ι g ≤ card F ^ m) (dimension : 2 * t + 3 * m + 2 ≤ card ρ)
    (redundancy : card ρ + 4 * t + 4 * m ≤ card ι) (room : t * card ρ + m * card ι + m * t + m ≤ t * card ι) :
    ℙ[Y : Matrix ρ ι F, ¬Rigid g Y] ≤ 3 * (card ι + 1) ^ 2 / (card F : ℝ) ^ m := by
  have proportional := pr_proportional_columns_le (F := F) (ρ := ρ) (ι := ι)
  grw [card_zpow_mono (F := F) (show ((1 : ℕ) + -card ρ : ℤ) ≤ -m by omega)] at proportional
  have acts := (Law.pr_or_le _ _ _).trans (add_le_add (pr_small_rank few dimension redundancy) (pr_large_rank few room))
  refine le_trans (Law.pr_le_add _ fun Y => ?_) ((add_le_add proportional acts).trans ?_)
  · refine not_imp_comm.1 fun none => ⟨fun i j c same => ?_, fun S sparse => ?_⟩
    · by_contra ne
      exact none (.inl ⟨(i, j, c), ne, same⟩)
    · have near : ¬FarFromScalar (2 * t) S := fun far =>
        let ⟨Z, action⟩ := sparse 0
        none (.inr (.inr ⟨S, Z, by simpa using action, far⟩))
      obtain ⟨c, small⟩ := not_forall.1 near
      obtain ⟨Z, action⟩ := sparse c
      exact ⟨c, by_contra fun ne => none (.inr (.inl ⟨_, Z, action, sub_ne_zero.2 ne, not_lt.1 small⟩))⟩
  · rw [← add_mul, ← add_mul, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv]
    gcongr
    nlinarith only [(card ι).cast_nonneg (α := ℝ)]

/-- The parameters for a rate between `1/a` and `1 - 1/a`. -/
theorem pr_not_rigid_le_of_rate {g m a : ℕ} (few : lowWeightCount F ι g ≤ 2 ^ m) (m_pos : 1 ≤ m) (a_pos : 1 ≤ a)
    (rate_ge : card ι ≤ a * card ρ) (rate_le : a * card ρ + card ι ≤ a * card ι) (long : m * (16 * a ^ 2) ≤ card ι) :
    ℙ[Y : Matrix ρ ι F, ¬Rigid g Y] ≤ 3 * (card ι + 1) ^ 2 / 2 ^ m := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left (le_self_add.trans rate_le) a_pos)
  have redundancy : card ι ≤ a * n := by linarith [congrArg (a * ·) hn]
  have k_large : 16 * (a * m) ≤ card ρ := Nat.le_of_mul_le_mul_left (c := a) (by linarith) a_pos
  have n_large : 16 * (a * m) ≤ n := Nat.le_of_mul_le_mul_left (c := a) (by linarith) a_pos
  have m_le : m ≤ a * m := Nat.le_mul_of_pos_left m a_pos
  refine (pr_not_rigid_le (t := 2 * (a * m)) (few.trans (Nat.pow_le_pow_left Fintype.one_lt_card m)) (by omega) (by omega)
    ?_).trans (by grw [← two_le_card_field (F := F)])
  linarith [congrArg (a * m * ·) hn, Nat.mul_le_mul_left m redundancy, Nat.mul_le_mul m_le (show 2 * (a * m) + 1 ≤ n by omega)]

end

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [Bits F] (A : ℕ)

/-- At a constant rate, most codes are rigid. -/
theorem large_rigid : ∃ g > 0, ∀ᶠ X in large F A, ℙ[Y : X.Mat, ¬Rigid g Y] ≤ 1 / 8 := by
  let b := 16 * (A + 1) ^ 2
  have b_pos : 0 < b := by positivity
  obtain ⟨g, few, g_pos⟩ := ((lowWeightCount_pow_le F (2 * b)).and (eventually_gt_atTop 0)).exists
  have vanishes := (tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).const_mul (12 * (b : ℝ) ^ 2)
  obtain ⟨m₀, tiny⟩ := eventually_atTop.1 (vanishes.eventually_le_const (u := 1 / 8) (by norm_num))
  refine ⟨g, g_pos, ?_⟩
  filter_upwards [large_isLarge F A ((m₀ + 1) * b), large_dimension F A 0] with X hX dimension
  let m := X.N / b
  have m_large : m₀ + 1 ≤ m := (Nat.le_div_iff_mul_le b_pos).2 hX.length_ge
  have length : X.N + 1 ≤ m * (2 * b) := by
    linarith [show X.N < b * (m + 1) from Nat.lt_mul_div_succ X.N b_pos, Nat.mul_le_mul_left b (show 1 ≤ m by omega)]
  have count : lowWeightCount F X.Col g ≤ 2 ^ m := (Nat.pow_le_pow_iff_left (by positivity)).1 <|
    calc lowWeightCount F X.Col g ^ (2 * b) ≤ 2 ^ X.N := few X.Col
      _ ≤ 2 ^ (m * (2 * b)) := Nat.pow_le_pow_right two_pos (by omega)
      _ = (2 ^ m) ^ (2 * b) := pow_mul ..
  calc ℙ[Y : X.Mat, ¬Rigid g Y]
      ≤ 3 * (X.N + 1) ^ 2 / 2 ^ m := pr_not_rigid_le_of_rate (a := A + 1) count (by omega) (by omega)
        (by linarith [hX.rate_ge, dimension.1]) (by linarith [hX.rate_le, dimension.2]) (Nat.div_mul_le_self _ _)
    _ ≤ 3 * (m * (2 * b) : ℝ) ^ 2 / 2 ^ m := by gcongr; exact_mod_cast length
    _ = 12 * (b : ℝ) ^ 2 * (m ^ 2 / 2 ^ m) := by ring
    _ ≤ 1 / 8 := tiny m (by omega)

end SearchToDecision
