import ShortCollisions.Statements
import ShortCollisions.Attack.StoredEnds
import Shared.Probability.Part

/-!
# The conjectured bound is attained

The two known attacks, as the paper's introduction describes them: the birthday attack for `T² / N`, and the chains of Akshima, Cash,
Drucker and Wee for `S T B / N`. No upper bound depends on this folder. It is a test of the definitions.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

namespace Attack
variable {N M S T B : ℕ} [NeZero N]

/-- `w` blocks are unlikely to lead from a given vertex to `w` different ones. -/
theorem pr_row_injective {w : ℕ} (le : w ≤ M) (v : Fin N) :
    ((unif (Fin N × Fin M → Fin N)).pr fun H => Function.Injective fun i => H (v, Fin.castLE le i)) ≤
      exp (-(w * (w - 1) / 2 / N)) := by
  have row : (law fun (H : Fin N × Fin M → Fin N) i => H (v, Fin.castLE le i)) = unif (Fin w → Fin N) :=
    law_restrict ((Prod.mk_right_injective v).comp (Fin.castLE_injective le))
  rw [pr_unif_comp row Function.Injective]
  simpa only [card_fin, Nat.cast_choose_two] using pr_unif_injective_le_exp (ι := Fin w) (α := Fin N)

/-- **The birthday attack** tries `w` blocks at the salt. -/
theorem birthday [NeZero M] {w : ℕ} (time : w ≤ T) (blocks : w ≤ M) (hB : 1 ≤ B) :
    1 - exp (-(w * (w - 1) / 2 / N)) ≤ (mdGame N M B).advantage S T := by
  refine le_trans ?_ ((mdGame N M B).knows_le_advantage (fun _ => ()) (by simpa using Nat.one_le_two_pow)
    fun a => Strategy.fixed fun i => (a, Fin.ofNat M i))
  refine le_trans (Law.const_le_ex _ fun a => ?_) (Law.ex_comm (unif (Fin N)) (unif (Fin N × Fin M → Fin N)) _).le
  refine (sub_le_sub_left (pr_row_injective blocks a) 1).trans ((Law.pr_not _ _).ge.trans (Law.pr_mono _ fun H collision => ?_))
  obtain ⟨i, j, same, ne⟩ := Function.not_injective_iff.1 collision
  refine ⟨([Fin.castLE blocks i], [Fin.castLE blocks j]), fun H' _ agree => ⟨by simpa using ne, ⟨le_rfl, hB⟩, ⟨le_rfl, hB⟩, ?_⟩⟩
  have known (i : Fin w) : H' (a, Fin.castLE blocks i) = H (a, Fin.castLE blocks i) := by
    rw [← (Fin.ext (Nat.mod_eq_of_lt (i.2.trans_le blocks)) : Fin.ofNat M i = Fin.castLE blocks i)]
    exact agree _ (Strategy.asks_fixed (fun i => (a, Fin.ofNat M i)) (i.2.trans_le time))
  exact (known i).trans (same.trans (known j).symm)

/-- **The birthday term**, with `min T N` blocks. -/
theorem birthday_term [NeZero M] (adm : Admissible N S T B) (hB : 2 ≤ B) (le : N ≤ M) :
    min 1 ((T : ℝ) ^ 2 / N) / 8 ≤ (mdGame N M B).advantage S T := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨w, time, blocks, two, enough⟩ : ∃ w, w ≤ T ∧ w ≤ M ∧ 2 ≤ w ∧ min 1 ((T : ℝ) ^ 2 / N) ≤ w ^ 2 / N := by
    obtain h | h := le_total T N
    · exact ⟨T, le_rfl, h.trans le, hB.trans adm.blocks_le, min_le_right _ _⟩
    · exact ⟨N, h, le, le_trans (by omega) adm.sixteen_le,
        (min_le_left _ _).trans ((one_le_div pos).2 (le_self_pow₀ (Nat.one_le_cast.2 (NeZero.pos N)) two_ne_zero))⟩
  have hw : (2 : ℝ) ≤ w := by exact_mod_cast two
  have pairs : min 1 ((T : ℝ) ^ 2 / N) / 4 ≤ w * (w - 1) / 2 / N := by linear_combination enough / 4 + (w : ℝ) / N / 4 * hw
  have := exp_neg_le_one_sub_half (x := min 1 ((T : ℝ) ^ 2 / N) / 4) (by positivity) (by linarith [min_le_left 1 ((T : ℝ) ^ 2 / N)])
  linarith [birthday (N := N) (S := S) time blocks adm.blocks_pos, exp_le_exp.2 (neg_le_neg pairs)]

/-- Almost surely there is a collision to store at every vertex. -/
theorem pr_no_collision_le (large : 2 ^ 10 ≤ N) (le : N ≤ M) :
    ((unif (Fin N × Fin M → Fin N)).pr fun H => ∃ v, Function.Injective fun i => H (v, Fin.castLE le i)) ≤ 1 / N / 4 := by
  have hN : (2 : ℝ) ^ 10 ≤ N := by exact_mod_cast large
  have pos : (0 : ℝ) < N := by linarith
  refine (Law.pr_exists_le_card_mul_const _ (pr_row_injective le)).trans ?_
  have cube : (((N : ℝ) - 1) / 2) ^ 3 / 6 ≤ exp ((N - 1) / 2) := pow_div_factorial_le_exp _ (by linarith) 3
  rw [card_fin, mul_div_assoc, mul_div_cancel_left₀ _ pos.ne', exp_neg, ← div_eq_mul_inv, div_div 1,
    div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hN (sq_nonneg (N : ℝ)), le_self_pow₀ (by linarith : (1 : ℝ) ≤ N) two_ne_zero]

/-- **The term for the table.** With each of the `k` ends, store two blocks that collide there. -/
theorem table_term [NeZero M] (hB : 2 ≤ B) (hBT : B ≤ T) (le : N ≤ M) (slow : 2 ^ 10 * T ^ 2 ≤ N) {k : ℕ}
    (space : (N ^ 3) ^ k ≤ 2 ^ S) : min 1 (k * T * B / N : ℝ) / 2 ^ 10 - 1 / N / 4 ≤ (mdGame N M B).advantage S T := by
  have hT := Nat.one_le_pow 2 T (by omega)
  obtain ⟨ends, online, found⟩ := (nearlyUniform_unif (X := Fin N × Fin M) (V := Fin N)).findsStored hB hBT
    (by rw [card_fin]; omega) (by rw [card_fin]; omega) k
  rw [card_fin] at found
  choose pair collides distinct using fun (H : Fin N × Fin M → Fin N) v => exists_best_pair fun i => H (v, Fin.castLE le i)
  refine le_trans ?_ ((mdGame N M B).knows_le_advantage (fun H j => (ends H j, pair H (ends H j)))
    (by simpa [pow_succ', mul_assoc] using space) online)
  refine le_trans (Law.const_le_ex _ fun a => ?_) (Law.ex_comm (unif (Fin N)) (unif (Fin N × Fin M → Fin N)) _).le
  refine sub_le_iff_le_add.2 ((found a).trans ((Law.pr_le_add _ ?_).trans (add_le_add le_rfl (pr_no_collision_le (by omega) le))))
  -- A walk to a stored end, followed by either of the two stored blocks, is a collision.
  rintro H ⟨j, m, short, walk, arrives⟩
  refine or_iff_not_imp_right.2 fun everywhere => ?_
  have ne := distinct H (ends H j) fun h => everywhere ⟨_, h⟩
  have fits (c : Fin M) : 1 ≤ (m ++ [c]).length ∧ (m ++ [c]).length ≤ B := by simp; omega
  refine ⟨(m ++ [Fin.castLE le (pair H (ends H j)).1], m ++ [Fin.castLE le (pair H (ends H j)).2]), fun H' stored agree =>
    ⟨by simpa using ne, fits _, fits _, ?_⟩⟩
  obtain ⟨same_end, same_pair⟩ := Prod.mk.inj (congrFun stored j)
  simp only [MD.mdHash_append, MD.mdHash_cons, MD.mdHash_nil, (walk.congr (H' := H') agree).2, arrives]
  rw [← same_pair, ← same_end]
  exact collides H' _

end Attack

/-- **The known attacks achieve the conjectured bound, up to a logarithm.** -/
theorem attack_matches : AttackMatches := by
  refine ⟨2 ^ 20, by norm_num, fun N M S T B _ adm hB le => ?_⟩
  have large := adm.sixteen_le
  have : NeZero M := ⟨by omega⟩
  rw [stb, add_div]
  refine Attack.le_of_birthday_of_table adm.blocks_le (NeZero.pos N) le_rfl (by omega) ?_ (fun slow k space => ?_)
    (adm.blocks_pos.trans adm.blocks_le)
  · linarith [Attack.birthday_term adm hB le, show 0 ≤ min 1 (T ^ 2 / N : ℝ) by positivity]
  · linarith [Attack.table_term hB adm.blocks_le le slow space, show 0 ≤ min 1 (k * T * B / N : ℝ) by positivity,
      show (0 : ℝ) ≤ 1 / N by positivity]

end ShortCollisions
