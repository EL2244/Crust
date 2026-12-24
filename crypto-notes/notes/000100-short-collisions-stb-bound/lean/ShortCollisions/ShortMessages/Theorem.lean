import ShortCollisions.Statements
import ShortCollisions.ShortMessages.Ancestors
import ShortCollisions.MerkleDamgard.FromTrees

/-!
# Very short messages

Ignore powers of `Λ = N ^ η`. After about `S` deletions every vertex has few ancestors. Then only about `S` vertices lead to a deleted
edge or to a ready-made collision, and the online run has `T` tries at them. The selection lemma is not needed.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype MD MD.Short

/-- The bound, for any exponents that satisfy the paper's inequalities. -/
theorem MD.Short.Regime.advantage_le {N M S T B : ℕ} [NeZero N] [NeZero M] {β η : ℝ} (reg : Regime N B β η)
    (adm : Admissible N S T B) : (mdGame N M B).advantage S T ≤ (N : ℝ) ^ (75 * η) * (S * T / N) + 2 ^ 21 * (T ^ 2 / N) := by
  have hN : (0 : ℝ) < N := by linarith [reg.large]
  have hT : 1 ≤ 3 * T := by have := adm.blocks_pos; have := adm.blocks_le; omega
  have ancestors := reg.few_ancestors (V := Fin N) (Block := Fin N × Fin N) (by simp) (by simp [sq]) adm.advice_pos hT
  have hΛ := reg.four_le_scale
  have log_le := reg.log_le_scale
  rw [show 75 * η = η * (75 : ℕ) by push_cast; ring, ← reg.rpow_pow]
  generalize (N : ℝ) ^ η = Λ at *
  have hS : (1 : ℝ) ≤ S := Nat.one_le_cast.2 adm.advice_pos
  have hu : (0 : ℝ) ≤ S * T / N := by positivity
  have hv : (0 : ℝ) ≤ T ^ 2 / N := by positivity
  have one (j : ℕ) : 1 ≤ Λ ^ j := one_le_pow₀ (by linarith)
  -- We may assume that the bound is less than one.
  rcases le_or_gt 1 (Λ ^ 75 * (S * T / N) + 2 ^ 21 * (T ^ 2 / N)) with trivial | small
  · exact (Game.advantage_le_one _ _ _).trans trivial
  have birthday : 360 * (T ^ 2 / N : ℝ) ≤ 1 := by linarith [mul_le_mul_of_nonneg_right (one 75) hu]
  have sparse : 3 * (Λ ^ 44 * (S * T / N)) ≤ 1 := by linarith [mul_le_mul_of_nonneg_right (absorb hΛ 31 44 75) hu]
  -- By the ancestor lemma, `S Λ³⁸` deletions remove the funnels.
  have tame : Overwhelmingly (Fin N) (Fin N × Fin N) S (3 * T) fun H G => ∃ X, count X ≤ S * Λ ^ 38 ∧
      Tame H (fun e => G e ∧ ¬X e) B (3 * T) (fun _ => True) (Λ ^ 21) (Λ ^ 21 * (2 * (3 * T : ℕ) * Λ ^ 21)) :=
    (ancestors ((div_le_one hN).1 (le_trans (le_of_eq (by push_cast; ring)) birthday))
      ((div_le_one hN).1 (le_trans (le_of_eq (by push_cast; ring)) sparse))).imp fun _ _ ⟨X, size, few⟩ => ⟨X, size, few.tame⟩
  -- Then there are few closing edges, so all but `S Λ⁶⁴` vertices are good.
  have trees := trees_of_tame (concerned := fun _ _ _ => True) (n := S * Λ ^ 43) (by have := adm.sixteen_le; simp; omega)
    (by simp [sq]) adm.advice_pos hT (by positivity) (by
      rw [card_fin]
      calc _ = S * (7 * lg N * (1 + Λ ^ 38) + Λ ^ 42 * (72 * (T ^ 2 / N))) := by push_cast; ring
        _ ≤ S * (7 * Λ * (1 + Λ ^ 38) + Λ ^ 42 * 1) := by gcongr; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (by linarith [absorb hΛ 42 1 43, absorb hΛ 4 39 43, absorb hΛ 1 42 43, one 43]) (by linarith)) tame
  have crowded : Λ ^ 42 * (S * T / N) ≤ 1 := by linarith [mul_le_mul_of_nonneg_right (absorb hΛ 2 42 44) hu]
  -- The online run has `T` tries at the others, and the birthday attack.
  calc _ ≤ _ := advantage_le_of_good_vertices adm (one 21)
        (one_le_mul_of_one_le_of_one_le (one 21) (one_le_mul_of_one_le_of_one_le hS (one 43))) trees
    _ = 2 ^ 20 * (1 + Λ ^ 64) * (S * T / N) + 2 ^ 20 * (1 + Λ ^ 42 * (S * T / N)) * (T ^ 2 / N) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by linarith [absorb hΛ 11 64 75, one 64]) hu)
        (mul_le_mul_of_nonneg_right (by linarith) hv)

/-- **The bound for very short messages.** It remains to check the inequalities for the paper's `β` and `η`. -/
theorem short_message_bound : ShortMessageBound := by
  refine ⟨2 ^ 21, fun N M S T B _ _ adm short => ?_⟩
  intro β η
  have large : (16 : ℝ) ≤ N := by exact_mod_cast adm.sixteen_le
  have hℓ := Short.four_le_lg large
  have hB : (1 : ℝ) ≤ B := Nat.one_le_cast.2 adm.blocks_pos
  have four : 4 ≤ B * lg N := by nlinarith only [hℓ, hB]
  have product : β * lg N = lg (B * lg N) := div_mul_cancel₀ _ (by linarith)
  have one : 1 ≤ lg (B * lg N) := one_le_logb one_lt_two (by linarith)
  have base : (N : ℝ) ^ β = B * lg N := by rw [← two_rpow_mul_logb (by linarith), ← lg, product, two_rpow_logb (by linarith)]
  have pos : 0 < β := div_pos (by linarith) (by linarith)
  have le_one : β ≤ 1 := (div_le_one (by linarith)).2 (logb_two_le_logb_two (by linarith) short)
  have two : 2 ≤ 2 / β := (le_div_iff₀ pos).2 (by linarith)
  have stages : 1 ≤ lg (2 / β) := one_le_logb one_lt_two two
  have square : η ^ 2 = β * lg (2 / β) := sq_sqrt (by positivity)
  have le_sq : β ≤ η ^ 2 := square ▸ le_mul_of_one_le_right pos.le stages
  have hη : 0 ≤ η := sqrt_nonneg _
  have reg : Regime N B β η := ⟨large, by rw [base]; nlinarith only [hℓ, hB], by rw [base]; nlinarith only [hℓ, hB], pos,
    by rwa [product], by nlinarith only [le_sq, le_one, hη, pos], le_sq, by
      rw [square, mul_div_cancel_left₀ _ pos.ne']
      exact (exp_log (by linarith)).ge.trans (exp_le_exp.2 (log_le_logb_two (by linarith)))⟩
  exact (reg.advantage_le adm).trans
    (add_le_add (mul_le_mul_of_nonneg_right (reg.rpow_le (by linarith)) (by positivity)) le_rfl)

/-- **The conjecture for `B = N ^ o(1)`**, up to a factor `N ^ o(1)`. Take `η = min 1 (ε / 75)` and `β = η⁴ / 8`. -/
theorem conjecture_for_short_messages : ConjectureForShortMessages := by
  refine ⟨2 ^ 21, fun ε hε => ?_⟩
  obtain ⟨η, hη, le_one, small⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε / 75 :=
    ⟨min 1 (ε / 75), lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨β, hβ, fourth⟩ : ∃ β : ℝ, 0 < β ∧ η ^ 4 = 8 * β := ⟨η ^ 4 / 8, by positivity, by ring⟩
  refine ⟨β, hβ, ⌈exp (8 / β ^ 2)⌉₊, fun N M S T B _ _ adm big short => ?_⟩
  have large : (16 : ℝ) ≤ N := by exact_mod_cast adm.sixteen_le
  have quadratic {x : ℝ} (h : 0 ≤ x) : (x / 2) ^ 2 ≤ exp x := by nlinarith only [h, quadratic_le_exp_of_nonneg h]
  have big : 8 ≤ log N * β ^ 2 := (div_le_iff₀ (by positivity)).1 ((le_log_iff_exp_le (by linarith)).2 (Nat.ceil_le.1 big))
  have nonneg : 0 ≤ log N := log_nonneg (by linarith)
  have le_sq : β ≤ η ^ 2 := by linarith [pow_le_pow_of_le_one hη.le le_one (by norm_num : 2 ≤ 4)]
  have le : β ≤ η := by nlinarith only [le_sq, le_one, hη]
  have reg : Regime N B β η := by
    refine ⟨large, short, ?_, hβ, ?_, le, le_sq, le_trans (le_of_eq ?_) (quadratic (by positivity))⟩
    · rw [rpow_def_of_pos (by linarith)]
      exact (logb_two_le_two_mul_log (by linarith)).trans
        (le_trans (by linarith [mul_le_mul_of_nonneg_left big nonneg]) (quadratic (by positivity)))
    · linarith [mul_le_mul_of_nonneg_left (log_le_logb_two (by linarith : (1 : ℝ) ≤ N)) hβ.le,
        mul_le_mul_of_nonneg_left (le.trans le_one) (mul_nonneg nonneg hβ.le)]
    · rw [show (η ^ 2 / β / 2) ^ 2 = η ^ 4 / β ^ 2 / 4 by ring, fourth]
      field_simp
      norm_num
  exact (reg.advantage_le adm).trans
    (add_le_add (mul_le_mul_of_nonneg_right (reg.rpow_le (by linarith)) (by positivity)) le_rfl)

end ShortCollisions
