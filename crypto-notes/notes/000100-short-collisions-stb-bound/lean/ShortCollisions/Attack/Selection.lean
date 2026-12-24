import ShortCollisions.Statements
import ShortCollisions.Attack.Knowing
import ShortCollisions.Attack.Tries

/-!
# The selection lemma is tight

The earlier computation queries the first `S T` inputs. The two selectors are the first two of the paper's selection game.
-/

noncomputable section
namespace ShortCollisions
open Fintype Cryptography

namespace Attack
variable {N M S T D : ℕ}

/-- An algorithm that queries the first `n` inputs. -/
theorem exists_asks_first (N : ℕ) {n : ℕ} (le : n ≤ M) :
    ∃ A : QueryAlg (Fin M) (Fin N) Unit, A.AtMost n ∧ ∀ f (x : Fin M), x < n → x ∈ A.asked f := by
  induction n with
  | zero => exact ⟨.ret (), trivial, by simp⟩
  | succ n ih =>
    obtain ⟨A, few, asks⟩ := ih (by omega)
    exact ⟨.ask ⟨n, le⟩ fun _ => A, fun _ => few, fun f x lt =>
      List.mem_cons.2 ((Nat.le_of_lt_succ lt).eq_or_lt.imp Fin.ext (asks f x))⟩

variable [NeZero N] {earlier : QueryAlg (Fin M) (Fin N) Unit}

/-- **Guess** that the first target is one of the `n` earlier answers. -/
theorem guess {n : ℕ} (le : n ≤ M) (asks : ∀ f (x : Fin M), x < n → x ∈ earlier.asked f) (hD : 1 ≤ D) :
    min 1 (n / N : ℝ) / 2 ≤ (selectionGame (unif _) earlier D).advantage S T := by
  refine le_trans ?_ ((selectionGame _ earlier D).le_advantage (fun _ => ()) (by simpa using Nat.one_le_two_pow)
    (fun _ _ _ => ⟨0, hD⟩) fun _ _ => .const _)
  refine le_trans (Law.const_le_ex _ fun y => ?_) (Law.ex_comm (unif (Fin D → Fin N)) (unif (Fin M → Fin N)) _).le
  have tries := le_pr_some_mem le {y ⟨0, hD⟩}
  rw [Finset.card_singleton, Nat.cast_one, mul_one_div, card_fin] at tries
  exact tries.trans (Law.pr_mono _ fun f ⟨i, hit⟩ => ⟨Fin.castLE le i, asks f _ i.2, Finset.mem_singleton.1 hit⟩)

/-- **Repeat `T` earlier queries**, and compare their answers with `k` targets. These are few enough to be distinct half of the
time. -/
theorem repeat_and_compare [NeZero M] [NeZero D] (le : T ≤ M) (asks : ∀ f (x : Fin M), x < T → x ∈ earlier.asked f) {k : ℕ}
    (targets : k ≤ D) (few : 2 * k ^ 2 ≤ N) : min 1 (T * (k / N) : ℝ) / 4 ≤ (selectionGame (unif _) earlier D).advantage S T := by
  have nonneg : 0 ≤ min 1 (T * (k / N) : ℝ) / 2 := by positivity
  have repeated := pr_not_injective (ι := Fin k) (α := Fin N)
  rw [Law.pr_not, ← pr_unif_comp (law_restrict (Fin.castLE_injective targets)), card_fin, card_fin] at repeated
  have half : (k ^ 2 / N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos N)) two_pos, one_mul, mul_comm]; exact_mod_cast few
  refine le_trans ?_ ((selectionGame _ earlier D).knows_le_advantage (fun _ => ()) (by simpa using Nat.one_le_two_pow)
    fun _ => Strategy.fixed (Fin.ofNat M))
  refine le_trans ?_ (Law.ex_comm (unif (Fin D → Fin N)) (unif (Fin M → Fin N)) _).le
  calc _ ≤ (unif (Fin D → Fin N)).ex fun y =>
          ind (Function.Injective fun d => y (Fin.castLE targets d)) * (min 1 (T * (k / N) : ℝ) / 2) := by
        rw [Law.ex_mul_const, ex_ind]
        linarith [mul_le_mul_of_nonneg_right (repeated.trans half) nonneg]
    _ ≤ _ := Law.ex_mono _ fun y => le_trans (ind_mul_le_ind_mul fun distinct => by
        have tries := le_pr_some_mem le (Finset.univ.image fun d => y (Fin.castLE targets d))
        rw [Finset.card_image_of_injective _ distinct, Finset.card_univ, card_fin, card_fin] at tries
        refine tries.trans (Law.pr_mono _ fun f ⟨i, hit⟩ => ?_)
        obtain ⟨d, -, same⟩ := Finset.mem_image.1 hit
        refine ⟨Fin.castLE targets d, fun f' _ agree => ⟨Fin.castLE le i, asks f' _ i.2, (agree _ ?_).trans same.symm⟩⟩
        rw [← (Fin.ext (Nat.mod_eq_of_lt (i.2.trans_le le)) : Fin.ofNat M i = Fin.castLE le i)]
        exact Strategy.asks_fixed _ i.2) (ind_mul_le _ (Law.pr_nonneg _ _))

end Attack

/-- **The better of the two selectors attains the bound of the selection lemma.** -/
theorem simple_selectors_match : SimpleSelectorsMatch := by
  refine ⟨32, by norm_num, fun N M S T D _ ⟨large, hS, hD, hDT⟩ inputs => ?_⟩
  obtain ⟨earlier, few, asks⟩ := Attack.exists_asks_first N inputs
  refine ⟨earlier, few, ?_⟩
  have once : T ≤ S * T := Nat.le_mul_of_pos_left T hS
  have : NeZero M := ⟨by omega⟩
  have : NeZero D := ⟨by omega⟩
  have guess := Attack.guess (S := S) (T := T) inputs asks hD
  have compare {k} := Attack.repeat_and_compare (S := S) (D := D) (k := k) (once.trans inputs)
    fun f x lt => asks f x (lt.trans_le once)
  have le_one := min_le_left 1 ((S + D) * T / N : ℝ)
  have root := Nat.sqrt_le' (N / 2)
  obtain all | some := le_or_gt D (N / 2).sqrt
  · have compare := compare le_rfl (by have := Nat.pow_le_pow_left all 2; omega)
    have le_sum : min 1 ((S + D) * T / N : ℝ) ≤ (S * T : ℕ) / N + T * (D / N) :=
      (min_le_right _ _).trans (le_of_eq (by push_cast; ring))
    have : (0 : ℝ) ≤ (S * T : ℕ) / N := by positivity
    obtain e | e := min_choice 1 ((S * T : ℕ) / N : ℝ) <;> obtain e' | e' := min_choice 1 (T * (D / N) : ℝ) <;> linarith
  · -- Already `√(N / 2)` of the targets give a constant probability.
    have next := Nat.sqrt_le_add (N / 2)
    have enough : N ≤ 8 * (T * (N / 2).sqrt) := by
      have := Nat.mul_le_mul_right (N / 2).sqrt (some.trans_le hDT)
      rw [Nat.succ_mul] at this
      omega
    have : 1 / 8 ≤ min 1 (T * ((N / 2).sqrt / N) : ℝ) := le_min (by norm_num) (by
      rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.2 (NeZero.pos N)), one_mul, mul_comm]; exact_mod_cast enough)
    linarith [compare some.le (by omega)]

end ShortCollisions
