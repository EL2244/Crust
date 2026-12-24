import OneKey.Game.Advantage
import Shared.Probability.Concentration.CountingEvents

/-!
# From any key distribution to a short list of keys
-/

namespace OneKey
open Equiv Finset

variable {ι X K T : Type} [Finite ι] [DecidableEq ι] [Finite X] [Fintype T]

/-- Suppose that each of the guesses `guess t` about the key is right with probability at most `δ`. Draw `m ≤ 1 / δ` keys,
show them to the distinguisher, and use one of them. Almost certainly no guess is right for more than `n` keys on the list. -/
theorem Adv_le_of_lists {key : Law K} {cipher : K → (ι → Perm X) → Perm X} {qe qp m n : ℕ} [NeZero m] {δ ε : ℝ}
    (guess : T → K → Prop) [∀ t, DecidablePred (guess t)] (rare : ∀ t, key.pr (guess t) ≤ δ) (hm : m * δ ≤ 1) (hε : 0 ≤ ε)
    (h : ∀ list : Fin m → K, (∀ t, #{j | guess t (list j)} ≤ n) → Adv (unif (Fin m)) (fun j => cipher (list j)) qe qp ≤ ε) :
    Adv key cipher qe qp ≤ ε + Fintype.card T / n.factorial := by
  have listed : key = (key.iid (Fin m)).bind fun list => (unif (Fin m)).map list := Law.ext' fun φ => by
    simp only [Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    simp only [Law.ex_pi_apply (fun _ : Fin m => key), Law.ex_const]
  have crowded (t : T) : ((key.iid (Fin m)).pr fun list => n < #{j | guess t (list j)}) ≤ 1 / n.factorial :=
    calc _ ≤ (key.iid (Fin m)).pr fun list => n ≤ #{j | guess t (list j)} := Law.pr_mono _ fun _ => le_of_lt
      _ ≤ (m * key.pr (guess t)) ^ n / n.factorial := by
          simpa using Law.pr_le_card_le_pow_div_factorial (fun _ : Fin m => key) univ (fun _ => guess t) n
      _ ≤ _ := by
          have nonneg := key.pr_nonneg (guess t)
          gcongr
          exact pow_le_one₀ (by positivity) (by grw [rare t, hm])
  calc _ ≤ (key.iid (Fin m)).ex fun list => Adv ((unif (Fin m)).map list) cipher qe qp := by
        conv_lhs => rw [listed]
        exact Adv_bind_le _ _
    _ ≤ ε + (key.iid (Fin m)).pr fun list => ∃ t, n < #{j | guess t (list j)} :=
        Law.ex_le_add_pr _ hε (fun _ => Adv_le_one) fun list good => h list fun t => not_lt.1 fun bad => good ⟨t, bad⟩
    _ ≤ _ := add_le_add le_rfl ((Law.pr_exists_le_card_mul_const _ crowded).trans_eq (mul_one_div _ _))

end OneKey
