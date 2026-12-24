import OneKey.Statements
import OneKey.Cipher
import OneKey.FewKeys
import OneKey.ThreeRounds.ExplicitBound

/-!
# Few keys can be tested

A chain that tests a key goes once around the cycle. For `M` slightly above `q ^ ((r + 1) / r)`, the main estimate says that
all but about `M` keys have less than one such chain. For three rounds, the count behind the explicit bound gives figures.
-/

namespace OneKey
open Cryptography Equiv Finset

theorem Learns.mem_table {ι X : Type} [DecidableEq ι] [DecidableEq X] {D : QueryAlg (Query ι X) X Bool}
    {ω : World (Option ι) X} {i : Option ι} {u v : X} (h : Learns D ω.answers i u v) :
    (u, v) ∈ table (history D ω) (i, true) := by
  have start : Consistent ω [] := by simp [Consistent]
  obtain ⟨asked, rfl⟩ | ⟨asked, rfl⟩ := h
  · exact start.mem_table_extend asked
  · exact (mem_table_inv (σ := (i, true))).1 (start.mem_table_extend asked)

/-- The chains of the statements are among the chains on the `r + 1` positions that start at the cipher. -/
theorem card_chainsFor_le {n r : ℕ} (D : QueryAlg (Query (Fin r) (Block n)) (Block n) Bool)
    (ω : World (Option (Fin r)) (Block n)) (K : Block n) : #(chainsFor D ω.answers K) ≤
      (cycle fun (K : Block n) (_ : Fin (r + 1)) => Equiv.addLeft K).chains (history D ω) K r (r + (r + 1)) := by
  have known {i u v} (h : Learns D ω.answers i u v) : ω i u = v := (consistent_history D ω).contains (i, true) _ h.mem_table
  refine card_le_card_of_injOn (fun v => ω none (v 0)) (fun v hv => ?_) fun v hv v' hv' eq => ?_
  · simp only [chainsFor, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    obtain ⟨⟨y, text⟩, rounds⟩ := hv
    obtain ⟨p, first, later⟩ : ∃ p : ℕ → Block n, p r = y ∧ ∀ (i : Fin (r + 1)) (t : ℕ), t = i + (r + 1) → p t = K + v i :=
      ⟨fun t => if h : r < t ∧ t ≤ r + (r + 1) then K + v ⟨t - (r + 1), by omega⟩ else y, dite_eq_right (by omega),
        fun i t eq => (dite_eq_left (by omega)).trans (by simp [eq])⟩
    refine mem_starts.2 ⟨p, fun t lo hi => ?_, first.trans (known text).symm⟩
    obtain rfl | lt := lo.eq_or_lt
    · rw [cycle_edges_cipher, first, later 0 _ (by simp), mem_linked]
      simpa [Letter.inv] using (mem_table_inv (σ := (none, true)) (e := (y, v 0))).2 text.mem_table
    · obtain ⟨i, rfl⟩ : ∃ i : Fin r, t = i + (r + 1) := ⟨⟨t - (r + 1), by omega⟩, (Nat.sub_add_cancel lt).symm⟩
      rw [cycle_edges_periodic, cycle_edges_round, later i.castSucc (i + (r + 1)) rfl,
        later i.succ _ (Nat.add_right_comm i (r + 1) 1), mem_linked]
      simpa using (rounds i).mem_table
  · simp only [chainsFor, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hv'
    exact funext (Fin.induction ((ω none).injective eq) fun i ih => by rw [← known (hv.2 i), ← known (hv'.2 i), ih])

theorem main_estimate : MainEstimate := fun n r q M D hn hr hq hD large => by
  have count := few_keys_have_many_chains (budget := fun _ => q) (qmax := q) (i := r) (j := r + (r + 1)) hr hn (by simp)
    (by simp) (D := D) (Option.forall.2 hD) (fun _ => ⟨hq, le_rfl⟩)
    (cycle fun (K : Block n) (_ : Fin (r + 1)) => Equiv.addLeft K)
    (fun _ v u => le_trans (card_le_one.2 fun a ha b hb =>
      add_right_cancel (b := v) ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)) hn)
    (by omega) le_rfl (fun _ _ _ _ _ => .inl rfl) large
  simp only [prod_const, Nat.card_Ico, Nat.add_sub_cancel_left, Nat.add_sub_cancel] at count
  rw [ex_idealWorld]
  exact le_trans (Law.ex_mono _ fun ω => Nat.cast_le.2 (card_le_card fun K hK =>
    mem_filter.2 ⟨mem_univ K, (mem_filter.1 hK).2.trans_le (Nat.cast_le.2 (card_chainsFor_le D ω K))⟩)) count

theorem few_keys_have_a_chain : FewKeysHaveAChain := fun n r q D hn hr hq hD => by
  have hW : 1 ≤ loss r n := le_trans (by norm_num) (le_loss hr hn)
  have q1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  have r0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have above : (q : ℝ) ≤ q ^ ((r + 1) / r : ℝ) := Real.self_le_rpow_of_one_le q1 ((one_le_div r0).2 (by linarith))
  have power : ((q : ℝ) ^ ((r + 1) / r : ℝ)) ^ r = q ^ (r + 1) := by
    rw [← Real.rpow_mul_natCast q.cast_nonneg, div_mul_cancel₀ _ r0.ne', ← Nat.cast_succ, Real.rpow_natCast]
  generalize (q : ℝ) ^ ((r + 1) / r : ℝ) = x at above power ⊢
  have pos : 0 < loss r n ^ r * x := mul_pos (by positivity) (by linarith)
  have count := main_estimate n r q (2 * (loss r n ^ r * x)) D hn hr hq hD
    ((mul_le_mul_of_nonneg_left above (pow_nonneg (zero_le_one.trans hW) r)).trans (le_mul_of_one_le_left pos.le one_le_two))
  -- With this `M`, a key that has a chain has too many.
  have quota : loss r n ^ (r + 1).choose 2 * q ^ (r + 1) / (2 * (loss r n ^ r * x)) ^ r < 1 := by
    have pairs : (r + 1).choose 2 ≤ r * r := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_le_of_le_mul (by nlinarith)
    rw [div_lt_one (by positivity)]
    calc _ ≤ loss r n ^ (r * r) * q ^ (r + 1) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW pairs) (by positivity)
      _ = (loss r n ^ r * x) ^ r := by rw [mul_pow, power, pow_mul]
      _ < _ := pow_lt_pow_left₀ (by linarith) pos.le (by omega)
  refine le_trans (Law.ex_mono _ fun O => Nat.cast_le.2 (card_le_card fun K hK => ?_)) (count.trans ?_)
  · exact mem_filter.2 ⟨mem_univ K, quota.trans_le (Nat.one_le_cast.2 (card_pos.2 (mem_filter.1 hK).2))⟩
  · rw [pow_mul, show (256 * r * n : ℝ) ^ 3 = 64 * loss r n by rw [loss]; ring, mul_pow, ← mul_assoc 2 2, mul_assoc (64 ^ r)]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by omega))) pos.le

open ThreeRounds in
/-- The explicit count for three rounds. -/
theorem few_keys_have_a_chain_three {n q : ℕ} (R : Regime n q) {D : QueryAlg (Query (Fin 3) (Block n)) (Block n) Bool}
    (hD : IsDistinguisher q q D) : (idealWorld.ex fun O => #{K | (chainsFor D O K).Nonempty}) ≤
      (31 / 20 * entryCost n q + 15) * peak n q + 4006 * (n * q * entryCost n q) := by
  have plain : IsPlain (cycle fun (K : Block n) (_ : Fin (3 + 1)) => Equiv.addLeft K) :=
    isPlain_cycle (by omega) fun _ v u => card_le_one.2 fun a ha b hb =>
      add_right_cancel (b := v) ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  rw [ex_idealWorld]
  exact le_trans (Law.ex_mono _ fun ω => Nat.cast_le.2 (card_le_card fun K hK =>
    mem_filter.2 ⟨mem_univ K, (card_pos.2 (mem_filter.1 hK).2).trans_le (card_chainsFor_le D ω K)⟩))
    (plain.few_keys_have_a_chain (D := D) ⟨R, by simp, Option.forall.2 hD⟩ (by simp) 3)

open ThreeRounds in
theorem few_keys_have_a_chain_on_128_bits : FewKeysHaveAChainOn128Bits := fun _ hD =>
  (few_keys_have_a_chain_three ⟨by norm_num, by norm_num, by norm_num, by numerical⟩ hD).trans (by numerical)

end OneKey
