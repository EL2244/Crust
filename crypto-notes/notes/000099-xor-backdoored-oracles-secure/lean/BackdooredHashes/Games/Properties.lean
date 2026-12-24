import BackdooredHashes.Games.Challenges
import Shared.Cryptography.Ideal.RandomOracle

/-!
# The XOR is one-way, pseudorandom and collision resistant

Each property is a game with one challenge. The usual bound shows that the challenge is hard for a random oracle, and
Corollary 9.2 carries this over to the XOR (last sentence of Section 9).
-/

noncomputable section
namespace BackdooredHashes
open Cryptography Shared

namespace Challenge
variable (N m : ℕ)

/-! ## The three challenges -/

/-- Find a preimage of the value at a random input. -/
def inversion [NeZero N] : Law (Challenge N m (Word m) (Fin N)) := (unif (Fin N)).map fun a =>
  { pose := .query a
    judge := fun b => .ask b fun y' => .ask a fun y => .ret (y' = y) }

/-- Find a collision. -/
def collision : Law (Challenge N m Unit (Fin N × Fin N)) := .pure
  { pose := .ret ()
    judge := fun pair => .ask pair.1 fun y => .ask pair.2 fun y' => .ret (pair.1 ≠ pair.2 ∧ y = y') }

/-- Reply `v` to the value at a random input, and anything else to a uniform string. -/
def recognition [NeZero N] (v : Bool) : Law (Challenge N m (Word m) Bool) := (unif Bool).bind fun
  | true => (unif (Fin N)).map fun a => { pose := .query a, judge := fun reply => .ret (reply == v) }
  | false => (unif (Word m)).map fun y => { pose := .ret y, judge := fun reply => .ret (reply != v) }

/-! ## They are hard for a random oracle -/

theorem inversion_hard [NeZero N] (t : ℕ) : Hard (inversion N m) t ((t + 1 : ℕ) * (1 / N + 1 / 2 ^ m)) := fun B hB => by
  simpa [inversion, Nat.card_eq_fintype_card, mul_add, div_eq_mul_inv] using randomOracle_oneWay hB

theorem collision_hard (t : ℕ) : Hard (collision N m) t ((t + 2).choose 2 * (1 / 2 ^ m)) := fun B hB => by
  simpa [collision, Nat.card_eq_fintype_card, div_eq_mul_inv] using (hB ()).pr_output_collision_le

/-- The value of a random oracle at a secret input is as good as a uniform string, unless that input is queried. -/
theorem pr_value_le {N m t : ℕ} [NeZero N] {B : Word m → QueryAlg (Fin N) (Word m) Bool} (hB : ∀ y, (B y).AtMost t)
    (v : Bool) : ((unif (Fin N)).ex fun a => (unif (Table N m)).pr fun RO => (B (RO a)).run RO = v) ≤
      ((unif (Word m)).ex fun y => (unif (Table N m)).pr fun RO => (B y).run RO = v) + t * (1 / N) := by
  have unseen (RO : Table N m) (y : Word m) :
      ((unif (Fin N)).pr fun a => (B y).run (Function.update RO a y) = v) ≤
        ((unif (Fin N)).pr fun _ => (B y).run RO = v) + t * (1 / N) := by
    refine (Law.pr_le_add _ fun a h => or_iff_not_imp_right.2 fun fresh => ?_).trans (add_le_add le_rfl
      ((hB y).pr_guess_le RO (guess := fun x a => a = x) (by positivity) fun x => by simp [pr_unif_eq]))
    rwa [QueryAlg.run_congr (O := RO) fun x hx => Function.update_of_ne (fun e => fresh ⟨x, hx, e.symm⟩) _ _] at h
  have resample (a : Fin N) : ((unif (Table N m)).pr fun RO => (B (RO a)).run RO = v) =
      ((unif (Word m)).prod (unif (Table N m))).pr fun w => (B w.1).run (Function.update w.2 a w.1) = v := by
    rw [Law.pr_prod', unif_fun (Fin N), Law.pr_pi_update _ a]
    simp only [Function.update_self]
  simp only [resample]
  refine (Law.ex_comm _ _ _).trans_le ((Law.ex_mono _ fun w : Word m × Table N m => unseen w.2 w.1).trans_eq ?_)
  simp only [Law.pr, Law.ex_const, Law.ex_add, Law.ex_prod]

theorem recognition_hard [NeZero N] (v : Bool) (t : ℕ) : Hard (recognition N m v) t (1 / 2 + t * (1 / N)) := by
  intro B hB
  have nonneg : (0 : ℝ) ≤ t * (1 / N) := by positivity
  simp only [recognition, Law.ex_bind, ex_unif_bool, Law.ex_map, QueryAlg.run_ret, QueryAlg.run_query, beq_iff_eq,
    bne_iff_ne, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const]
  linarith [pr_value_le hB v]

/-- An advantage in telling the XOR from a uniform string helps to meet one of the two challenges of recognition. -/
theorem pseudorandomnessAdvantage_le {N m : ℕ} [NeZero N] (A : Word m → Attack N m Bool) :
    pseudorandomnessAdvantage A ≤
      2 * (max 0 (success (recognition N m true) A - 1 / 2) + max 0 (success (recognition N m false) A - 1 / 2)) := by
  have yes := le_max_right 0 (success (recognition N m true) A - 1 / 2)
  have no := le_max_right 0 (success (recognition N m false) A - 1 / 2)
  have opposite : success (recognition N m false) A = 1 - success (recognition N m true) A := by
    simp only [success, recognition, Law.ex_bind, ex_unif_bool, Law.ex_map, QueryAlg.run_ret, beq_iff_eq, bne_iff_ne,
      ← Bool.not_eq_true, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const, Law.ex_div_const, Law.ex_add]
    ring
  have edge : pseudorandomnessAdvantage A = |2 * success (recognition N m true) A - 1| := by
    simp only [success, recognition, Law.ex_bind, ex_unif_bool, Law.ex_map, QueryAlg.run_ret, beq_iff_eq, bne_iff_ne,
      QueryAlg.run_query, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const, Law.ex_div_const, Law.ex_add]
    exact congrArg abs (by ring)
  rw [edge, abs_le]
  constructor <;> linarith [le_max_left 0 (success (recognition N m true) A - 1 / 2),
    le_max_left 0 (success (recognition N m false) A - 1 / 2)]

end Challenge

/-! ## So they are hard for the XOR -/

open Challenge

theorem xor_is_one_way : XorIsOneWay := by
  intro N m q _ hm hq manyInputs manyOutputs A receives
  simpa [success, inversion, inversionProbability] using negligible_success hm hq receives fun t ht =>
    ⟨_, (manyInputs.add manyOutputs).poly_mul (ht.add (.const 1)), fun κ => inversion_hard (N κ) (m κ) (t κ)⟩

theorem xor_is_pseudorandom : XorIsPseudorandom := by
  intro N m q _ hm hq manyInputs A receives
  have secure (v : Bool) := negligible_advantage hm hq receives fun t ht =>
    ⟨_, manyInputs.poly_mul ht, fun κ => recognition_hard (N κ) (m κ) v (t κ)⟩
  refine (((secure true).add (secure false)).poly_mul (.const 2)).of_le (.of_forall fun κ => ?_)
  exact (abs_abs _).trans_le (by exact_mod_cast pseudorandomnessAdvantage_le (A κ))

theorem xor_is_collision_resistant : XorIsCollisionResistant := by
  intro N m q hm hq manyOutputs A receives
  simpa [success, collision, collisionProbability] using
    negligible_success hm hq (fun κ (_ : Unit) => receives κ) fun t ht =>
      ⟨_, manyOutputs.poly_mul ((ht.add (.const 2)).choose_const 2), fun κ => collision_hard (N κ) (m κ) (t κ)⟩

end BackdooredHashes
