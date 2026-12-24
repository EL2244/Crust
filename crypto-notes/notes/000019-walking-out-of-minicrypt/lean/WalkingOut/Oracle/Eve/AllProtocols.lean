import WalkingOut.Oracle.Construction.Translation
import WalkingOut.Oracle.Eve.OneProtocol
import WalkingOut.Oracle.Eve.Protocols
import Shared.LinearAlgebra.GrowthTactic

/-!
# All protocols of one size are broken (Section 10.5)

There are only `2^O(n² log n)` protocols of size `n`, so by a union bound almost every oracle lets Eve break them all.
So far only her queries are counted, and not her computation.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Filter Forest
variable {n k : ℕ}

/-- The description of a protocol of size `n` with `k` messages: the name of its first speaker, and a circuit for each
turn. -/
abbrev Script (n k : ℕ) : Type := Bool × ∀ e : Fin (k + 2), Description (TurnInput n k e) n n

theorem card_script_le (large : 3 ≤ n) (short : k ≤ n) : Fintype.card (Script n k) ≤ 2 * n ^ (60 * n ^ 2) := by
  have one_turn (e : ℕ) : Fintype.card (Description (TurnInput n k e) n n) ≤ (n ^ 3) ^ (9 * n + n) := by
    refine (Description.card_le ..).trans (Nat.pow_le_pow_left ?_ _)
    calc len (TurnInput n k e) + 2 + n = n + min e k * n + 2 + n := by simp
      _ ≤ n + n * n + 2 + n := by gcongr; omega
      _ ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul_left (n * n) large]
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi]
  calc _ ≤ 2 * ∏ _e : Fin (k + 2), (n ^ 3) ^ (9 * n + n) := by gcongr with e; exact one_turn e
    _ ≤ 2 * ((n ^ 3) ^ (9 * n + n)) ^ (2 * n) := by
        rw [Fin.prod_const]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))
    _ = 2 * n ^ (60 * n ^ 2) := by ring

/-- The union of the forests with `2^w ≥ N⁷` has total weight at most `1 / N⁴` (see `Forests.sparse`). -/
theorem total_weight_le (large : 3 ≤ n) {N : ℕ} (many : n ^ 2 ≤ N) :
    ((n + 1) * ((N ^ 2 : ℕ) + 1) / (N ^ 7 : ℕ) : ℝ) ≤ 1 / N ^ 4 := by
  rify at large many ⊢
  have pos : (1 : ℝ) ≤ N := by nlinarith
  calc _ ≤ (N / 2 * (2 * N ^ 2) / N ^ 7 : ℝ) := by gcongr ?_ * ?_ / _ <;> nlinarith
    _ = 1 / N ^ 4 := by field_simp

namespace Forests
variable (F : Forests) (H : BitList → F2)

/-- The forests that such a protocol can reach. Those with `2^w < N⁷` are the small tables. -/
abbrev reached (n k : ℕ) : Forest := F.joined n (budget n (k + 2) ^ 7)

/-- The turns of a script, in which each circuit makes composite queries to these forests. -/
def turns (script : Script n k) : Turns (F.reached n k) (Str n) (Str n) :=
  .alternating script.1 fun e input => (F.gates_to_queries _ H (script.2 e) input).choose

theorem ofSize_turns (short : k ≤ n) (script : Script n k) : (F.turns H script).OfSize n where
  nonempty := Nat.succ_pos _
  short := Nat.add_le_add_right short 2
  few := Turns.atMost_alternating fun e input => (F.gates_to_queries _ H (script.2 e) input).choose_spec.1
  shallow := Turns.within_alternating fun e input => (F.gates_to_queries _ H (script.2 e) input).choose_spec.2.1

/-- **Every protocol of size `n` has a script,** which needs only the short values of the helper function. An
eavesdropper who falls short by little on its turns has the chosen key of the protocol almost as often as the parties
agree. -/
theorem exists_script {x : F.Config} {P : BitProtocol n} (size : HasSize (F.oracle x H).gates P n) (first : Bool) :
    ∃ script : Script n P.messages, ∀ E, 1 - P.error -
      ((execution P).pr fun o => Turns.guessBit E (answer (F.join n _ x)) o.view = if first then o.bob else o.alice) ≤
        (F.turns (trunc n H) script).shortfall E (answer (F.join n _ x)) := by
  have : NeZero n := .of_pos (size.messages.1.trans size.messages.2)
  choose circuit describes using fun e : Fin (P.messages + 2) => Description.exists_eval (hasCircWith_turnOutput size e)
  refine ⟨(first, circuit), Turns.le_shortfall (fun e input => ?_) first size.uniform⟩
  rw [(F.gates_to_queries _ _ (circuit e) input).choose_spec.2.2]
  simp only [eval_trunc, describes]

/-- The union bound over collisions and over the scripts with `k` messages. -/
theorem measure_unbroken_script_le (large : 100 ≤ n) (short : k ≤ n) :
    F.measure.real {x | ∃ script : Script n k, ¬(F.turns H script).IsBroken n (F.join n _ x)} ≤
      1 / n ^ 4 * (1 / n ^ 4) + 2 * n ^ (60 * n ^ 2) * Real.exp (-n ^ 3) := by
  have many : n ^ 2 ≤ budget n (k + 2) := pow_le_budget (by omega) (by omega)
  have more : n ≤ budget n (k + 2) := (Nat.le_self_pow two_ne_zero n).trans many
  have sparse := F.sparse n (budget n (k + 2) ^ 7) (budget n (k + 2) ^ 2) (Nat.pow_pos (by omega))
  have long := total_weight_le (by omega) many
  have rare : _ ≤ (1 / n ^ 4 : ℝ) := long.trans (by gcongr)
  have collisions := (collisions_are_rare sparse).trans (mul_self_le_mul_self sparse.nonneg rare)
  have scripts := Law.pr_exists_le_card_mul_const _ fun script : Script n k =>
    Turns.eve_for_most_oracles large (F.ofSize_turns H short script) le_rfl sparse long
  have few : (Fintype.card (Script n k) : ℝ) ≤ 2 * n ^ (60 * n ^ 2) := mod_cast card_script_le (by omega) short
  rw [F.measure_join n _ fun y => ∃ script : Script n k, ¬(F.turns H script).IsBroken n y]
  refine (Law.pr_le_add _ fun y ⟨script, unbroken⟩ => ?_).trans (add_le_add collisions (scripts.trans (by gcongr)))
  exact not_or_of_imp fun distinct => ⟨script, distinct, unbroken⟩

/-- Eve breaks every script of size `n`. -/
def AllBroken (n : ℕ) (x : F.Config) : Prop :=
  ∀ k ≤ n, ∀ script : Script n k, (F.turns H script).IsBroken n (F.join n _ x)

/-- **All protocols of size `n` are broken by few queries,** except with probability `1 / n²`. -/
theorem all_protocols : ∀ᶠ n : ℕ in atTop, ∀ H, F.measure.real {x | ¬F.AllBroken H n x} ≤ 1 / (n : ℝ) ^ 2 := by
  have sum : ∀ᶠ n : ℕ in atTop, 100 ≤ n ∧
      (n + 1) * (1 / n ^ 4 * (1 / n ^ 4) + 2 * n ^ (60 * n ^ 2) * Real.exp (-n ^ 3)) ≤ 1 / (n : ℝ) ^ 2 := by growth
  filter_upwards [sum] with n ⟨large, sum⟩ H
  have union : {x | ¬F.AllBroken H n x} =
      ⋃ k ∈ Finset.Iic n, {x | ∃ script : Script n k, ¬(F.turns H script).IsBroken n (F.join n _ x)} := by
    ext
    simp only [AllBroken, not_forall, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Iic]
  rw [union]
  refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans <| le_trans (Finset.sum_le_card_nsmul _ _ _
    fun k short => F.measure_unbroken_script_le H large (Finset.mem_Iic.1 short)) ?_
  rwa [Nat.card_Iic, nsmul_eq_mul, Nat.cast_succ]

end Forests
end WalkingOut.Oracle
