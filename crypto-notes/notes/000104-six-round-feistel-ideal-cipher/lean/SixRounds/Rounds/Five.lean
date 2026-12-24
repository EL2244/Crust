import SixRounds.Statements
import SixRounds.Rounds.Ciphers
import SixRounds.Rounds.IdealWorld
import Shared.Cryptography.Ideal.Simulation

/-!
# Five rounds are too few

This is Example 12.1. In the real world the distinguisher accepts unless the third round function collides on its two inputs.
In the ideal world it accepts only if a quartet of encryptions has been found in the ideal cipher.
-/

noncomputable section
namespace SixRounds
open Cryptography

namespace Attack
variable {r κ n : ℕ}

/-- The distinguisher makes four cipher queries and eight round queries. -/
theorem costs (c d : ℕ) : (attack r κ n).CostsAtMost (Sum.elim (fun _ => c) fun _ => d) (4 * c + 8 * d) := by
  have round (i x) : (roundValue i x : WithOracles r κ n _).CostsAtMost (Sum.elim (fun _ => c) fun _ => d) d := by
    unfold roundValue
    split <;> simp
  have both (x y) : (through x y : WithOracles r κ n _).CostsAtMost (Sum.elim (fun _ => c) fun _ => d) (d + c) :=
    (round _ _).bind fun _ => by simp [encrypt]
  exact QueryAlg.CostsAtMost.mono (m := d + (d + (d + (d + (d + c + (d + c + (d + c + (d + c))))))))
    ((round _ _).bind fun _ => (round _ _).bind fun _ => (round _ _).bind fun _ => (round _ _).bind fun _ =>
      (both _ _).bind fun _ => (both _ _).bind fun _ => (both _ _).bind fun _ => (both _ _).map _) (by omega)

/-! ## The real world -/

/-- The round function `i` under the key 0, or the identity if there is no such round. -/
def roundFunction (F : Fin r × Str κ × Str n → Str n) (i : ℕ) (x : Str n) : Str n :=
  if h : i < r then F (⟨i, h⟩, 0, x) else x

section
variable (F : Fin r × Str κ × Str n → Str n)
local notation "G" => roundFunction F

theorem run_roundValue (i : ℕ) (x : Str n) : (roundValue i x).run (Sum.map (feistel F) F) = G i x := by
  unfold roundValue roundFunction
  split <;> rfl

/-- The first word of the ciphertext, in terms of the inputs of the second and third rounds. -/
theorem run_encrypt (few : r ≤ 5) {x₀ x₁ x₂ x₃ : Str n} (h₂ : x₀ + G 0 x₁ = x₂) (h₃ : x₁ + G 1 x₂ = x₃) :
    ((encrypt (x₀, x₁)).run (Sum.map (feistel F) F)).1 = x₃ + G 3 (x₂ + G 2 x₃) := by
  subst h₂ h₃
  interval_cases r
  all_goals
    simp only [encrypt, QueryAlg.run_ask, QueryAlg.run_ret, Sum.map_inl, Sum.elim_inl, feistel, Fin.foldl_succ, Fin.foldl_zero]
    rfl

/-- The inputs of the fourth round are equal in pairs, so its outputs cancel in the sum. -/
theorem accepts_real (few : r ≤ 5) (differ : G 2 0 ≠ G 2 1) : (attack r κ n).run (Sum.map (feistel F) F) = true := by
  have cancel (x y : Str n) : x + y + y = x := by rw [add_assoc, ZModModule.add_self, add_zero]
  have one : (1 : Str n) ≠ 0 := fun h => differ (by rw [h])
  simp only [attack, through, QueryAlg.bind_eq, QueryAlg.pure_eq, QueryAlg.run_bind, QueryAlg.run_ret, run_roundValue,
    run_encrypt F few (cancel _ _) (cancel _ _), run_encrypt F few (cancel _ _) (ZModModule.add_self _),
    ZModModule.add_self, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · have ne (x y : Str n) : (G 2 0 + G 0 x, x) ≠ (G 2 1 + G 0 y, y) := by
      intro h
      obtain ⟨h, rfl⟩ := Prod.mk.inj h
      exact differ (add_right_cancel h)
    simp only [List.nodup_cons, List.mem_cons, ne]
    simp [one]
  · rw [add_comm (G 2 1) (G 2 0)]
    exact Eq.trans (by abel) (ZModModule.add_self (G 3 0 + 1 + G 3 (G 2 0 + G 2 1)))

end

/-- **In the real world the distinguisher nearly always accepts.** -/
theorem real_world (few : r ≤ 5) (pos : 0 < n) :
    1 - 1 / 2 ^ n ≤ (randomOracle _ _).pr fun F => (attack r κ n).run (Sum.map (feistel F) F) = true := by
  have ne : (0 : Str n) ≠ 1 := fun h => zero_ne_one (congrFun h ⟨0, pos⟩)
  refine le_trans ?_ (Law.pr_mono _ fun F => accepts_real F few)
  rw [Law.pr_not]
  gcongr
  by_cases h : 2 < r
  · -- The difference of the two values is uniform.
    let diff : (Fin r × Str κ × Str n → Str n) →+ Str n :=
      AddMonoidHom.mk' (fun F => F (⟨2, h⟩, 0, 0) - F (⟨2, h⟩, 0, 1)) fun _ _ => add_sub_add_comm _ _ _ _
    have uniform := pr_eq_of_unif (law_of_surjective diff fun y =>
      ⟨fun z => if z.2.2 = 0 then y else 0, by simp [diff, ne.symm]⟩) 0
    simpa [diff, roundFunction, h, sub_eq_zero] using uniform.le
  · rw [Law.pr_eq_zero _ fun F => by simpa [roundFunction, h] using ne]
    positivity

/-! ## The ideal world -/

/-- The rounds that the distinguisher supplies itself. -/
def missingRounds (r : ℕ) : Str n × Str n → Str n × Str n := (fun (x, y) => (y, x + y))^[5 - r]

theorem missingRounds_injective (r : ℕ) : Function.Injective (missingRounds (n := n) r) := (roundPerm id).injective.iterate _

/-- If the distinguisher accepts, its four encryptions form a quartet. -/
theorem ensures_quartet (T : Finset (Triple κ n)) :
    Ensures (tripleOf · ∈ T) (attack r κ n) fun accept => accept = true → HasQuartet (missingRounds r) T := by
  have round (i x) : Ensures (tripleOf · ∈ T) (roundValue i x : WithOracles r κ n _) fun _ => True := by
    unfold roundValue
    split <;> simp [Ensures]
  have both (x y) : Ensures (tripleOf · ∈ T) (through x y : WithOracles r κ n _) fun p =>
      ∃ t ∈ T, t.2.1.2 = x ∧ p = (t.2.1, missingRounds r t.2.2) :=
    (round _ _).bind fun _ _ _ seen => ⟨_, seen, rfl, rfl⟩
  refine (round _ _).bind fun x _ => (round _ _).bind fun x' _ => (round _ _).bind fun u _ => (round _ _).bind fun u' _ =>
    (both _ _).bind fun a ha => (both _ _).bind fun b hb => (both _ _).bind fun c hc => (both _ _).bind fun d hd accept => ?_
  obtain ⟨distinct, zero⟩ := of_decide_eq_true accept
  clear accept
  obtain ⟨a, aT, ha, rfl⟩ := ha
  obtain ⟨b, bT, hb, rfl⟩ := hb
  obtain ⟨c, cT, hc, rfl⟩ := hc
  obtain ⟨d, dT, hd, rfl⟩ := hd
  have nodup : [a, b, c, d].Nodup := .of_map (fun t : Triple κ n => t.2.1) distinct
  refine ⟨[a, b, c, d].toFinset, ?_, List.toFinset_card_of_nodup nodup, ?_, ?_⟩
  · simp [Finset.insert_subset_iff, aT, bT, cT, dT]
  · rw [List.sum_toFinset _ nodup]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb, hc, hd]
    exact Eq.trans (by abel) (ZModModule.add_self (1 + u + u'))
  · rw [List.sum_toFinset _ nodup]
    simpa [add_assoc] using zero

/-- **In the ideal world it rarely accepts.** -/
theorem ideal_world (S : Simulator (Fin r × Str κ × Str n) (Str n) _ _) {qS : ℕ}
    (few : ∀ E ∈ (idealCipher (Str κ) (Str n × Str n)).support, ∀ s ∈ S.init.support, S.queries E (attack r κ n) s ≤ qS)
    (room : 2 * (qS + 4) ≤ 2 ^ n * 2 ^ n) :
    ((idealCipher _ _).ex fun E => S.init.pr fun s => S.run E (attack r κ n) s = true) ≤ 2 * (qS + 4 : ℕ) ^ 4 / 2 ^ n := by
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const_support _ fun s hs => ?_)
  refine le_trans (Law.pr_mono_support _ fun E hE accept => ?_)
    (pr_hasQuartet_le ((jointly S (attack r κ n) s).atMost_cutOff false (qS + 4)) (missingRounds_injective r) room)
  have short := (length_asked_jointly S E (costs 1 0) s).trans (Nat.add_le_add_right (few E hE s hs) _)
  rw [QueryAlg.trace, (QueryAlg.cutOff_of_le false (by simpa using short)).2]
  exact (ensures_quartet _).run (fun p hp => List.mem_toFinset.2 (List.mem_map_of_mem hp)) accept

end Attack

/-- **Five rounds are too few.** -/
theorem five_rounds_fail : FiveRoundsFail := by
  refine fun r few κ n => ⟨QueryAlg.atMost_iff_costsAtMost.2 ((Attack.costs 1 1).of_le (by simp) le_rfl), fun S qS hS => ?_⟩
  by_cases large : 2 ^ n ≤ 3 * (qS + 4) ^ 4
  · exact (sub_nonpos.2 ((one_le_div (by positivity)).2 (by exact_mod_cast large))).trans (abs_nonneg _)
  have le : qS + 4 ≤ (qS + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have real := Attack.real_world (κ := κ) (n := n) few (Nat.pos_of_ne_zero (by rintro rfl; omega))
  have ideal := Attack.ideal_world S hS (le_trans (by omega) (Nat.le_mul_self _))
  have one : (1 : ℝ) / 2 ^ n ≤ (qS + 4) ^ 4 / 2 ^ n := by
    gcongr
    exact_mod_cast le_trans (by omega) le
  refine le_trans ?_ (le_abs_self _)
  push_cast at ideal
  rw [mul_div_assoc] at ideal ⊢
  linarith

end SixRounds
