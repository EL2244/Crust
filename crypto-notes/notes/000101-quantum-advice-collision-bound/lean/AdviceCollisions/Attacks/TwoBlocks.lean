import AdviceCollisions.Attacks.Classical

/-!
# The classical attack with two blocks (Section 2)

This is the quantum attack without Grover's search. The table holds `T` targets from the queries, or `S / lg N` targets from the
advice, and the adversary tries `T` edges out of the salt where Grover's search would try `T²`.
-/

noncomputable section
namespace AdviceCollisions
open Finset Cryptography

namespace Attacks
variable {V Block : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype Block] {S T s : ℕ}

/-- One of `T` random values hits one of `s` targets with probability about `s T / N`. -/
theorem le_pr_hits (target : Fin s ↪ V) (small : s * T ≤ Fintype.card V) :
    s * T / (2 * Fintype.card V) ≤ (unif (Fin T → V)).pr fun values => ∃ j i, target i = values j := by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have misses := Law.pr_iid_forall (ι := Fin T) (unif V) (· ∉ univ.image target)
  rw [Law.pr_not, pr_unif_mem, card_image_of_injective _ target.injective, card_univ, Fintype.card_fin, Fintype.card_fin] at misses
  have rare := Real.one_sub_pow_le_one_sub_half (n := T) (div_nonneg s.cast_nonneg pos.le)
    (by rw [← mul_div_assoc, div_le_one pos, mul_comm]; exact_mod_cast small)
  calc _ = T * (s / Fintype.card V : ℝ) / 2 := by ring
    _ ≤ (unif (Fin T → V)).pr fun values => ¬∀ j, values j ∉ univ.image target := by rw [Law.pr_not, unif_fun, misses]; linarith
    _ = _ := Law.pr_congr _ fun values => by simp

/-- **Akshima, Cash, Drucker and Wee** record a pair for each of `s` vertices, and try `T` edges from the salt to reach one. -/
theorem try_stored_targets (hN : 16 ≤ Fintype.card V) (hM : Fintype.card V ≤ Fintype.card Block) (hs : 1 ≤ s) (hT : 1 ≤ T)
    (small : s * T ≤ Fintype.card V) (fits : (Fintype.card V ^ 3) ^ s ≤ 2 ^ S) :
    ClassicalSucceeds V Block S T 2 (s * T / (4 * Fintype.card V)) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  obtain ⟨block⟩ := Function.Embedding.nonempty_of_card_le hM
  obtain ⟨target⟩ := Function.Embedding.nonempty_of_card_le (α := Fin s) (β := V)
    (by simpa using (Nat.le_mul_of_pos_right s hT).trans small)
  obtain ⟨edge⟩ := Function.Embedding.nonempty_of_card_le (α := Fin T) (β := Block)
    (by simpa using ((Nat.le_mul_of_pos_left T hs).trans small).trans hM)
  let output (table : Table V s) (ends : Fin T → V) :=
    let j := Classical.epsilon fun j => ∃ i, target i = ends j
    finish block table [edge j] (ends j)
  refine .of_algorithm (card_table.trans_le fits) (fun H => storePairs block H target)
    (fun table salt => ((HasQueries.pi fun j => .query (salt, edge j)).map (output table)).mono (by simp)) ?_
  have reaches : s * T / (2 * Fintype.card V) ≤
      (unif (V × Block → V)).ex fun H => (unif V).pr fun salt => ∃ j i, target i = H (salt, edge j) := by
    rw [ex_pr_swap]
    exact Law.const_le_ex _ fun salt => (le_pr_hits target small).trans_eq
      (pr_unif_comp (law_restrict ((Prod.mk_right_injective salt).comp edge.injective)) _).symm
  have finds (H : V × Block → V) (pairs : HasPairs block H) (salt : V) (hit : ∃ j i, target i = H (salt, edge j)) :
      IsCollision 2 H salt (output (storePairs block H target) fun j => H (salt, edge j)) :=
    isCollision_finish block pairs (Classical.epsilon_spec hit) one_lt_two rfl
  have success := ex_le_of_hasPairs block hN (fun _ => unif V) finds
  have loss : (1 / (32 * Fintype.card V) : ℝ) ≤ 8 * (s * T) / (32 * Fintype.card V) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_pos (by decide : 0 < 8) (Nat.mul_pos hs hT)) (by positivity)
  linear_combination reaches + success + loss

theorem two_blocks_succeed (hN : 16 ≤ Fintype.card V) (hM : Fintype.card V ≤ Fintype.card Block) (S : ℕ) (hT : 2 ≤ T) :
    ClassicalSucceeds V Block S T 2 (1 / 8192 * min 1 ((T + S / Real.logb 2 (Fintype.card V)) * T / Fintype.card V)) := by
  obtain ⟨s, fits, full⟩ := exists_room (N := Fintype.card V) (by omega) S
  have birthday := birthday_succeeds (S := S) hN hM hT one_le_two
  have stored {s' : ℕ} (pos : 1 ≤ s') (le : s' ≤ s) (small : s' * T ≤ Fintype.card V) :=
    try_stored_targets hN hM pos (by omega) small (fits s' le)
  generalize Fintype.card V = N at hN full birthday stored
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have T_ge : (2 : ℝ) ≤ T := by exact_mod_cast hT
  -- The birthday attack will do if the advice holds at most `T` targets, or if `T ≥ N`.
  rcases le_total s T with few | many
  · refine birthday.mono ?_
    rw [sq, ← mul_assoc]
    gcongr _ * min 1 (?_ * _ / _)
    linarith [(Nat.cast_le.2 few : (s : ℝ) ≤ T)]
  rcases le_total N T with long | short
  · refine birthday.mono (mul_le_mul_of_nonneg_left (le_min (min_le_left _ _) ((min_le_left _ _).trans ?_)) (by norm_num))
    exact (one_le_div N_pos).2 (by exact_mod_cast (by linarith [Nat.le_self_pow (n := 2) (by decide) T] : N ≤ 16 * T ^ 2))
  rcases le_total (s * T) N with small | large
  · refine (stored (by omega) le_rfl small).mono ((le_div_iff₀ (by positivity)).2 ?_)
    have targets : T + S / Real.logb 2 N ≤ 2048 * s := by linarith [(Nat.cast_le.2 many : (T : ℝ) ≤ s)]
    linarith [(le_div_iff₀ N_pos).1 (min_le_right 1 ((T + S / Real.logb 2 N) * T / N)),
      mul_le_mul_of_nonneg_right targets T.cast_nonneg]
  -- More than `N / T` targets are of no use.
  have pos : 0 < N / T := Nat.div_pos short (by omega)
  have enough : (N : ℝ) ≤ 2 * ((N / T : ℕ) * T) := by
    exact_mod_cast (by linarith [Nat.lt_mul_div_succ N (by omega : 0 < T), Nat.mul_le_mul_left T pos] : N ≤ 2 * (N / T * T))
  refine (stored pos (Nat.div_le_of_le_mul (mul_comm s T ▸ large)) (Nat.div_mul_le_self N T)).mono
    ((le_div_iff₀ (by positivity)).2 ?_)
  linarith [mul_le_mul_of_nonneg_right (min_le_left 1 ((T + S / Real.logb 2 N) * T / N)) N_pos.le]

end Attacks

theorem classical_two_block_attack : ClassicalTwoBlockAttack := by
  refine ⟨1 / 8192, by norm_num, fun N M S T _ hN hM hT => ?_⟩
  have attack := Attacks.two_blocks_succeed (V := ZMod N) (Block := Fin M) (T := T)
  rw [ZMod.card, Fintype.card_fin] at attack
  exact attack hN hM S hT

end AdviceCollisions
