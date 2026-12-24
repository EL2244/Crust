import CoinFlipping.Background.Blocks
import CoinFlipping.Background.IteratedLog
import CoinFlipping.Rounds.FirstRound

/-!
# Induction on the number of rounds (Section 10.3)

A protocol for `n` players tolerates only a slightly larger fraction than the best protocol for `(log n) ^ (1/4)`
players with one round fewer.
-/

namespace CoinFlipping

open Finset

/-- **Definition 10.3.** In every `r`-round protocol for `n` players with outputs in `Out`, some fraction `α` of the
players has power `1 - η` over some output. -/
def Force (Out : Type) (r n : ℕ) (α η : ℝ) : Prop :=
  ∀ (Msg : Type) (P : Protocol n r Msg Out), ∃ (b : Out) (Q : Finset (Fin n)), Q.card ≤ α * n ∧ 1 - η ≤ P.power Q (· = b)

variable {Out : Type} {r n N : ℕ} {α α' η η' : ℝ}

theorem Force.mono (h : Force Out r n α η) (hα : α ≤ α') (hη : η ≤ η') : Force Out r n α' η' := fun Msg P =>
  let ⟨b, Q, small, strong⟩ := h Msg P
  ⟨b, Q, small.trans (mul_le_mul_of_nonneg_right hα n.cast_nonneg), by linarith⟩

/-! ## Base cases -/

theorem force_all_players (Out : Type) (r n : ℕ) : Force Out r n 1 0 := fun _ P =>
  P.exists_power_univ.imp fun _ h => ⟨univ, by simp, by simpa using h⟩

/-- A protocol with no rounds has a constant output. -/
theorem force_no_rounds (Out : Type) (n : ℕ) : Force Out 0 n 0 0 := fun _ P =>
  ⟨P.output [], ∅, by simp, by simp [Protocol.power, Game.value, Protocol.game]⟩

/-- Theorem 1.2. -/
theorem force_one_round (hn : 2 ≤ n) (hη : 0 < η) (hη' : η < 1 / 2) :
    Force Bool 1 n (10 ^ 8 / η ^ 4 / Real.logb 2 n ^ 2) η := by
  intro Msg P
  obtain ⟨b, Q, small, steers⟩ := steer_two_values hn hη hη' (P.message []) fun x => P.output [x]
  have := Protocol.le_power_succ (E := (· = b)) (Subset.refl Q) steers
    (fun y hy => by simp [Protocol.power, Game.value, Protocol.game, Protocol.after, hy]) le_rfl
  exact ⟨b, Q, small.trans_eq (by ring), by linarith⟩

/-! ## Adding rounds -/

variable [Fintype Out]

/-- Equation (10.3): one more round costs one exponential in the number of players. -/
theorem Force.succ (h : Force Out r N α η) (hη : 0 ≤ η) (hN : 512 ≤ N) (hOut : 2 * Fintype.card Out ≤ 2 ^ N)
    (hn : 2 ^ N ^ 4 ≤ n) : Force Out (r + 1) n (α + 4 / N) (η + 4 / N) := by
  intro Msg P
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨block, -, size⟩ := exists_blocks n (N := N) (by omega)
  -- After each first round `x`, a few blocks `B x` can force an output `b x`.
  choose b B few strong using fun x => h _ ((P.after x).inBlocks block)
  -- Scattered players `Q` force the pair `(B x, b x)` to take a fixed value.
  obtain ⟨⟨⟨B₀, few₀⟩, b₀⟩, Q, small, steers⟩ := steer_many_values (V := {B : Finset (Fin N) // B.card ≤ α * N} × Out) hN hn
    (by rw [Fintype.card_prod, mul_left_comm, two_mul N, pow_add]
        exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans (by simp)) hOut)
    (P.message []) fun x => (⟨B x, few x⟩, b x)
  refine ⟨b₀, Q ∪ univ.filter (block · ∈ B₀), ?_, ?_⟩
  · have square : (N : ℝ) ≤ n / N := (le_div_iff₀ N0).2 <| by
      have : N ^ 2 ≤ n := ((Nat.pow_le_pow_right (by omega) (by omega)).trans Nat.lt_two_pow_self.le).trans hn
      rw [← sq]; exact_mod_cast this
    have all : (B₀.card : ℝ) ≤ N := by simpa using card_le_univ B₀
    calc _ ≤ (Q.card : ℝ) + #{i | block i ∈ B₀} := by exact_mod_cast card_union_le _ _
      _ ≤ 3 / N * n + (α * N * (n / N) + n / N) := by
        linarith [size B₀, mul_le_mul_of_nonneg_right few₀ (N0.le.trans square)]
      _ = (α + 4 / N) * n := by field_simp; ring
  · refine le_trans ?_ (Protocol.le_power_succ (p := 1 - η) subset_union_left steers (fun x hx => ?_) (by linarith))
    · linarith [div_le_div_of_nonneg_right (show (2 : ℝ) ≤ 4 by norm_num) N0.le]
    · obtain ⟨rfl, rfl⟩ : B x = B₀ ∧ b x = b₀ := by simpa using hx
      exact (strong x).trans (Protocol.power_inBlocks_le fun i hi => by simp [hi])

/-- **Proposition 10.4.** -/
theorem Force.add {k : ℕ} (h : Force Out r N α η) (hη : 0 ≤ η) (hN : 512 ≤ N) (hOut : 2 * Fintype.card Out ≤ 2 ^ N)
    (hk : 1 ≤ k) (hn : 5 * N ^ 4 ≤ iterLog k n) : Force Out (r + k) n (α + 5 / N) (η + 5 / N) := by
  have undo {N k : ℕ} (hN : 512 ≤ N) (hn : 5 * N ^ 4 ≤ iterLog (k + 1) n) : 2 ^ (5 * N ^ 4) ≤ iterLog k n :=
    (natCast_le_iterLog_succ (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))).1 (by exact_mod_cast hn)
  induction k, hk using Nat.le_induction generalizing r N α η with
  | base =>
    have large : (2 : ℝ) ^ (5 * N ^ 4) ≤ n := undo hN hn
    have slack := div_le_div_of_nonneg_right (show (4 : ℝ) ≤ 5 by norm_num) N.cast_nonneg
    refine (h.succ hη hN hOut ?_).mono (by linarith) (by linarith)
    exact (Nat.pow_le_pow_right two_pos (by omega : N ^ 4 ≤ 5 * N ^ 4)).trans (by exact_mod_cast large)
  | succ k _ ih =>
    -- Add one round, going from `N` to `N' = 2 ^ N⁴` players, and then the other `k`.
    obtain ⟨N', hN'⟩ : ∃ N', N' = 2 ^ N ^ 4 := ⟨_, rfl⟩
    have grows : 5 * N ≤ N' := calc
      5 * N ≤ N ^ 3 * N := Nat.mul_le_mul_right N (le_trans (by omega) (Nat.le_self_pow (by omega) N))
      _ ≤ N' := hN' ▸ Nat.lt_two_pow_self.le
    have enough : 5 * N' ^ 4 ≤ 2 ^ (5 * N ^ 4) := by
      rw [pow_mul', ← hN', pow_succ' N' 4]
      exact Nat.mul_le_mul_right _ (by omega)
    have slack : (4 / N + 5 / N' : ℝ) ≤ 5 / N := by
      have : (5 / N' : ℝ) ≤ 1 / N := by
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), one_mul]
        exact_mod_cast grows
      linarith [show (5 / N : ℝ) = 4 / N + 1 / N by ring]
    rw [← add_assoc, Nat.add_right_comm]
    exact (ih (h.succ hη hN hOut hN'.ge) (by positivity) (by omega) (hOut.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (le_trans (by exact_mod_cast enough) (undo hN hn))).mono (by linarith) (by linarith)

/-- **Corollary 10.5.** -/
theorem force_of_le_iterLog (hN : 512 ≤ N) (hOut : 2 * Fintype.card Out ≤ 2 ^ N) (hr : 1 ≤ r)
    (hn : 5 * N ^ 4 ≤ iterLog r n) : Force Out r n (5 / N) (5 / N) := by
  simpa using (force_no_rounds Out N).add le_rfl hN hOut hr hn

end CoinFlipping
