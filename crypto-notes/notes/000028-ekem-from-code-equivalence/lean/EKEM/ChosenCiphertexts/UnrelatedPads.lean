import EKEM.ChosenCiphertexts.Acceptance
import EKEM.ChosenCiphertexts.Embedding

/-! # With unrelated pads, the test almost never accepts (Step 5)

Subtract the same uniform `K` from all the messages of key `i`, and put it into the pad instead. The law of the codes
and every ciphertext stay as they were. So the attacker's world is independent of each of these messages, and a query
contains one of them only by luck. -/

noncomputable section
namespace EKEM

variable {A : Program Query} {U T Q m : ℕ} (asks : A.CostsAtMost queries Q) (i : Fin U)

/-- The simulation with `K` subtracted from the messages of key `i`, and the same challenges. -/
def Simulation.shift (S : Simulation U) (K : Message) : Simulation U :=
  { S with message := fun c => S.message c - if c.1 = i then K else 0 }

theorem simulations_withMessage (μ : Law (Finset (Fin n))) (keys : Fin U → Source) (H : Hash) (K : Message) :
    simulations μ (fun j => if j = i then { keys i with C₀ := withMessage K (keys i).C₀ } else keys j) H =
      (simulations μ keys H).map (·.shift i K) := by
  have same (j) (K') : (if j = i then { keys i with C₀ := withMessage K (keys i).C₀ } else keys j).challenge μ K' =
      (keys j).challenge μ (K' + if j = i then K else 0) := by
    split_ifs with h <;> simp only [Source.challenge, Source.spaces, makeSpaces_withMessage, h, add_zero]
  have pks (j) : (if j = i then { keys i with C₀ := withMessage K (keys i).C₀ } else keys j).pk = (keys j).pk := by
    split_ifs with h <;> simp only [h]
  refine Law.ext' fun φ => ?_
  simp only [simulations, Law.ex_bind, Law.ex_map, same, pks]
  refine Law.ex_congr _ fun f => ?_
  conv_rhs => rw [← ex_unif_comp (law_add_right fun c : Index U => if c.1 = i then K else 0)]
  simp only [Simulation.shift, Pi.add_apply (M := fun _ : Index U => Message), add_sub_cancel_right]

include asks

set_option exponentiation.threshold 600 in
theorem Simulation.ex_caught_shift (S : Simulation U) :
    (unif Message).ex (fun K => (S.shift i K).caught A T i) ≤ Q / 2 ^ 481 := by
  let others : Marks := fun s kind x => ∃ j ≠ i, S.marksFor j s kind x
  have union (K s kind x) : (S.shift i K).marks s kind x ↔ others s kind x ∨ (S.shift i K).marksFor i s kind x := by
    have same {j} (ne : j ≠ i) : (S.shift i K).marksFor j s kind x ↔ S.marksFor j s kind x := by
      simp only [marksFor, shift, ite_eq_right ne, sub_zero]
      rfl
    simp only [marks, others]
    grind
  have rare (s kind x) : (unif Message).pr (fun K => (S.shift i K).marksFor i s kind x) ≤ 1 / 2 ^ 483 := by
    refine (Law.pr_exists_le_card_mul_const _ fun j => pr_message_le fun K K' h h' => ?_).trans ?_
    · simpa [shift] using encodeMessage_injective (List.append_cancel_left (Option.some.inj (h'.2.symm.trans h.2)))
    · rw [Fintype.card_fin, maxChallenges_def]
      norm_num
  calc _ ≤ (unif Message).ex fun K => 4 * (asks.attacker T S.input).weight S.world others ((S.shift i K).marksFor i) :=
        Law.ex_mono _ fun K => ((S.shift i K).caught_eq asks i).trans_le (Attacker.weight_le_four_mul _ (union K))
    _ ≤ _ := by
        rw [Law.ex_const_mul]
        linarith [(asks.attacker T S.input).ex_weight_le (W := S.world) (Z := others) _ rare]

/-- The bound on `𝗉₂`. -/
theorem test_hybrid_two (hU : U ≤ 2 ^ 32) : ((hybrid 2).bind (test A T m i)).pr (· = true) ≤ m * Q / 2 ^ 481 := by
  rw [pr_test hU asks]
  refine Law.ex_le_const _ fun σ => ?_
  have hidden (K : Message) := congrArg (Law.ex · (·.elim 0 (σ.acceptance A T m i sortedHalf)))
      (embed_hybrid_two (σ.seed i) K)
  simp only [Law.ex_map, Option.elim_map, Function.comp_def] at hidden
  rw [← (unif Message).ex_const ((hybrid 2).ex _), ← Law.ex_congr _ hidden, Law.ex_comm]
  refine Law.ex_le_const _ fun X => ?_
  rw [ex_option_elim]
  obtain _ | e := embed (σ.seed i) X
  · exact div_nonneg (by positivity) (by positivity)
  simp only [Option.elim_some, Setup.acceptance]
  rw [Law.ex_congr _ fun K => by rw [σ.keys_eq i e.first e.source, Option.elim_map, Function.comp_def], ex_option_elim]
  cases h : σ.keys i e.first e.source with
  | none => exact div_nonneg (by positivity) (by positivity)
  | some keys =>
    have shifted (K) : Embedded.source { e with C₀ := withMessage K e.C₀ } =
        { keys i with C₀ := withMessage K (keys i).C₀ } := by
      rw [Setup.keys_self h]
      rfl
    simp only [Option.elim_some, shifted, simulations_withMessage, interrupted, Law.ex_map]
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun S => (Law.ex_mono _ fun K => atLeastOnce_le m ?_).trans ?_
    · exact (S.shift i K).caught_eq asks i ▸ Attacker.weight_mem _ fun _ _ _ h => ⟨i, h⟩
    · rw [Law.ex_const_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (S.ex_caught_shift asks i) m.cast_nonneg

end EKEM
