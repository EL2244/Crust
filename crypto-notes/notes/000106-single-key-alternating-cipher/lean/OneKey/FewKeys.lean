import OneKey.Events.Typical
import OneKey.Counting.Induction
import OneKey.Numerics

/-!
# No distinguisher can spread its chains over many keys

The ideal world is almost always typical (`Events`), and in a typical world few keys have many chains (`Counting`).
-/

namespace OneKey
open Cryptography Equiv Finset

variable {ι K X α : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]

/-- **The main estimate** (4.1). In the ideal world, whatever the distinguisher asks, all but about `M` keys have at most
`q ^ ℓ / M ^ (ℓ - 1)` chains of length `ℓ = j - i`, up to a power of `n`. The word may repeat its letters. -/
theorem few_keys_have_many_chains {r n qmax i j : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hX : Fintype.card X = 2 ^ n)
    (hK : Fintype.card K ≤ 2 ^ n) {D : QueryAlg (ι × Bool × X) X α} {budget : ι → ℕ} (hD : Within D budget)
    (hq : ∀ a, 1 ≤ budget a ∧ budget a ≤ qmax) (w : Word ι K X) (hw : ∀ t, Multiplicity (w.link t) n)
    (lt : i < j) (short : j ≤ i + (r + 1)) (recur : EndsRecur (fun t => budget (w.letter t).1) i (j - 1))
    {M : ℝ} (large : loss r n ^ r * qmax ≤ M) :
    ((unif (World ι X)).ex fun ω =>
      #{k | loss r n ^ (j - i).choose 2 * (∏ t ∈ Ico i j, (budget (w.letter t).1 : ℝ)) / M ^ (j - i - 1) <
        w.chains (history D ω) k i j}) ≤ 2 * M := by
  have all (keys : Finset K) : (#keys : ℝ) ≤ 2 ^ n := by exact_mod_cast (card_le_univ keys).trans hK
  have pos : (0 : ℝ) < 2 ^ n := by positivity
  rcases le_total (2 ^ n) M with idle | small
  · exact Law.ex_le_const _ fun ω => (all _).trans (by linarith)
  -- `M` outweighs all the small losses, and so the block is long and the queries are few.
  have one : 1 ≤ loss r n := le_trans (by norm_num) (le_loss hr hn)
  have some : (1 : ℝ) ≤ qmax := Nat.one_le_cast.2 ((hq (w.letter 0).1).1.trans (hq _).2)
  have ample : 2 ^ 18 * ((r * n) ^ 3 * qmax) ≤ M :=
    le_trans (le_of_eq (by rw [loss]; ring))
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one hr) qmax.cast_nonneg).trans large)
  have cube : (n : ℝ) ^ 3 ≤ (r * n) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n hr) 3
  have cube_pos : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ (Nat.one_le_cast.2 hn)
  have few : (4 : ℝ) * qmax ≤ 2 ^ n := by nlinarith
  have slack : 18 * (n : ℝ) ^ 3 ≤ M := by nlinarith
  obtain ⟨long, hrn⟩ := large_of_loss_pow_le hr hn
    (((le_mul_of_one_le_right (pow_nonneg (by linarith) r) some).trans large).trans small)
  obtain ⟨last, rfl⟩ : ∃ last, j = last + 1 := ⟨j - 1, by omega⟩
  have rare := Events.pr_not_typical (first := i) (last := last) hr long hrn hX hK hD (fun a => (hq a).2)
    (by exact_mod_cast few) hw (by omega)
  -- In a typical world we lose the keys that were given up and `M` more, and in the others at most all keys.
  rw [← div_le_div_iff_of_pos_right pos, ← Law.ex_div_const]
  refine (Law.ex_le_add_pr _ (c := 3 / 2 * M / 2 ^ n) (div_nonneg (by linarith) pos.le) (fun ω => (div_le_one pos).2 (all _))
    fun ω good => ?_).trans ((add_le_add le_rfl rare).trans ?_)
  · obtain ⟨lost, card_lost, typical⟩ := not_not.1 good
    have card_lost : (#lost : ℝ) ≤ 8 * (r * n) ^ 3 * qmax := by exact_mod_cast card_lost
    have count := typical.few_keys hr hn (by omega) (by omega) (fun t => hq _) recur
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega)) qmax.cast_nonneg).trans large) small
    refine div_le_div_of_nonneg_right (le_trans ?_ ((add_le_add card_lost count).trans (by linarith))) pos.le
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun k hk => mem_union.2 (or_iff_not_imp_left.2 fun kept => ?_)) (card_union_le _ _)
    have many := (mem_filter.1 hk).2.trans_le (Nat.cast_le.2 (w.chains_le_count (consistent_history D ω) k i (last + 1)))
    rw [Ico_add_one_right_eq_Icc, show last + 1 - i = last - i + 1 by omega, Nat.add_sub_cancel] at many
    exact mem_filter.2 ⟨mem_compl.2 kept, many⟩
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) pos.le

end OneKey
