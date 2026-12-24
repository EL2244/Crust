import Vrf.Symmetric.Ideal.Proof.Ascon
/-! # The 128-bit form as a mode -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vrf.Ascon Qrom Function Fintype
set_option exponentiation.threshold 600
theorem short_holds : Short := by
  intro In Z V E M
  have N : card M.Key = 2 ^ 128 := by simp [M, Ascon.Key, Lane]
  have out : Injective M.out := fun a b h => by
    have : Ascon.put 3 a = Ascon.put 3 b := by
      rw [← unlin_lin (Ascon.put 3 a), show lin (Ascon.put 3 a) = lin (Ascon.put 3 b) from h, unlin_lin]
    exact Prod.ext (congrFun this 3) (congrFun this 4)
  refine ⟨⟨fun a b h => Prod.ext (congrFun h 1) (congrFun h 2), fun pk => ⟨fun x y h => (Prod.mk.inj (Sum.inr.inj h)).2,
    fun _ h => nomatch h⟩, fun _ => ⟨rfl, PMF.map_id _⟩, fun _ _ => ⟨rfl, PMF.map_id _⟩, fun _ => ⟨trivial, trivial⟩,
    fun g s k => (Equiv.subRight (M.out k)).bijective, fun g P s k r h => congrArg PMF.pure (sub_eq_iff_eq_add.1 h).symm⟩,
    ⟨by norm_num, by rw [N]; norm_num, ?_⟩, fun g => ?_, ?_, fun n W => ?_⟩
  · rw [N, (AddMonoidHom.ker_eq_bot_iff _).2 out]; norm_num
  · exact (Modes.set_le _ (k := 1) (by simp [M])).trans (by rw [N]; norm_num)
  · rw [Ideal.Mode.fat, Env.Pr, LawfulMonad.bind_assoc, Ideal.law_sample_true]
    refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun pk _ => ?_)))
    show Env.law _ (pure _) True ≤ 0
    rw [Env.law_pure, ← mean_ind_true, mean_pure, ind_neg]
    rintro ⟨x, hx⟩
    exact absurd ((Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb => out (sub_right_injective (ha.trans hb.symm))) (not_le.2 hx)
  · have r : (Nat.card M.out.range : ℝ) ≤ 2 ^ 128 := by
      have := Nat.card_le_card_of_surjective _ M.out.rangeRestrict_surjective
      rw [Nat.card_eq_fintype_card (α := M.Key), N] at this
      exact_mod_cast this
    rw [Ideal.Mode.rare, N, show card M.X = 2 ^ 320 from card_block]
    refine add_le_add (add_le_add ?_ (le_of_eq ?_)) (le_of_eq (by norm_num))
    · rw [div_eq_mul_one_div (n.choose 2 : ℝ)]
      generalize (Nat.card M.out.range : ℝ) = c at r ⊢
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right r (by positivity)).trans (by norm_num)) (Nat.cast_nonneg _)
    · push_cast; ring
end Vrf.Symmetric.AsconVrf
