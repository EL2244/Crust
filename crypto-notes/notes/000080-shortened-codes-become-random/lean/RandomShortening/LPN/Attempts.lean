import Shared.Complexity.Circuit.Boolean
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic

/-!
# Trying many times

If answers can be checked, then a random circuit that finds one with probability `1 / N` can be turned into a fixed circuit
that always does: wire in enough independent attempts to serve every input, and output an answer that passes the check.
-/

namespace RandomShortening.LPN

open Complexity Real

variable {Ω α β : Type} [Bits α] [Bits β] {s v N : ℕ}

/-- A short list of coins serves every input that is served with probability `1 / N`. -/
theorem exists_hitting_list [Faithful α] [Fintype α] (coins : Law Ω) (serves : α → Ω → Prop) (pos : 0 < N) :
    ∃ l : List Ω, l.length = N * (len α + 1) ∧ ∀ a, 1 / N ≤ coins.pr (serves a) → ∃ c ∈ l, serves a c := by
  have missed (a : α) : (coins.iid (Fin (N * (len α + 1)))).pr
      (fun c => 1 / N ≤ coins.pr (serves a) ∧ ∀ i, ¬serves a (c i)) ≤ 2⁻¹ ^ (len α + 1) := by
    by_cases likely : 1 / N ≤ coins.pr (serves a)
    · simp only [likely, true_and]
      rw [coins.pr_iid_forall (¬serves a ·), Law.pr_not, Fintype.card_fin, pow_mul]
      refine pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (coins.pr_le_one _)) _) ?_ _
      rw [div_le_iff₀ (Nat.cast_pos.2 pos)] at likely
      calc _ ≤ _ := one_sub_pow_le_exp_neg_mul (coins.pr_le_one _) N
        _ ≤ exp (-1) := exp_le_exp.2 (by linarith)
        _ ≤ 2⁻¹ := by linarith [exp_neg_one_lt_half]
    · exact (Law.pr_eq_zero _ fun _ h => likely h.1).trans_le (by positivity)
  obtain ⟨c, -, hc⟩ := Law.exists_not_of_pr_lt_one _ ((Law.pr_exists_le_card_mul_const _ missed).trans_lt <|
    calc (Fintype.card α : ℝ) * 2⁻¹ ^ (len α + 1) ≤ 2 ^ len α * 2⁻¹ ^ (len α + 1) := by
          gcongr
          exact_mod_cast card_le_two_pow_len
      _ < 1 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num)
  refine ⟨List.ofFn c, List.length_ofFn, fun a likely => by_contra fun none => ?_⟩
  exact hc ⟨a, likely, fun i h => none ⟨c i, List.mem_ofFn.2 ⟨i, rfl⟩, h⟩⟩

variable [Zero β] {attempt : Ω → α → β} {valid : α → β → Prop} [∀ a b, Decidable (valid a b)]

/-- Run a list of attempts, and output the first answer that passes the check. -/
theorem exists_circuit_of_list (small : ∀ c, HasCirc (attempt c) s)
    (check : HasCirc (fun p : α × β => if valid p.1 p.2 then (1 : F2) else 0) v) (l : List Ω) :
    ∃ f, HasCirc f (l.length * (v + 2 * s + 3 * len β)) ∧ ∀ a, (∃ c ∈ l, valid a (attempt c a)) → valid a (f a) := by
  induction l with
  | nil => exact ⟨fun _ => 0, (IsProj.const 0).hasCirc, by simp⟩
  | cons c l ih =>
    obtain ⟨f, size, correct⟩ := ih
    have passes := check.comp ((IsProj.id.hasCirc (s := 0)).prodMk (small c))
    refine ⟨_, (passes.ite (small c) size).mono (le_of_eq (by rw [List.length_cons]; ring)), fun a some => ?_⟩
    by_cases first : valid a (attempt c a)
    · simp [first]
    · simpa [first] using correct a (by simpa [first] using some)

/-- Attempts that can be checked give a circuit that succeeds wherever an attempt has a chance of `1 / N`. -/
theorem exists_circuit_of_attempts [Faithful α] [Fintype α] (coins : Law Ω) (small : ∀ c, HasCirc (attempt c) s)
    (check : HasCirc (fun p : α × β => if valid p.1 p.2 then (1 : F2) else 0) v) (pos : 0 < N) :
    ∃ f, HasCirc f (N * (len α + 1) * (v + 2 * s + 3 * len β)) ∧
      ∀ a, 1 / N ≤ coins.pr (fun c => valid a (attempt c a)) → valid a (f a) := by
  obtain ⟨l, length, hits⟩ := exists_hitting_list coins (fun a c => valid a (attempt c a)) pos
  obtain ⟨f, size, correct⟩ := exists_circuit_of_list small check l
  exact ⟨f, length ▸ size, fun a likely => correct a (hits a likely)⟩

end RandomShortening.LPN
