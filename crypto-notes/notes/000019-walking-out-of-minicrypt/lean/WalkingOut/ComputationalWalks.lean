import WalkingOut.Statements
import WalkingOut.ComputationalWalks.Conditions
import WalkingOut.Runs.FairCoins
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Estimates

/-!
# A computational walk gives key agreement (Proposition 10.2)

Signed cancellation needs no group, and tolerates masks that only appear to rerandomize. In each round Bob sends the
results of many random moves, and except with negligible probability he knows one that is correct. Alice masks them
again if her bit is 1, and answers with fresh strings from the top if it is 0. To relay, Bob applies Step to her answer
for the correct move. To Eve this looks like going on if the bit is 1, and like stopping if it is 0.

The protocol is in `ComputationalWalks/Protocol`, its size in `Circuits`, and the four conditions in `OneEntry`,
`Relays` and `Conditions`. The proof uses (Re-randomization) only for tags that are heights.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Filter

/-! ## At one length -/

namespace WalkMaps
variable {a s c m D T₀ P Z S S' : ℕ} {W : WalkMaps a s c} {O : GateSet} {η : ℝ}

/-- A session of the walk. -/
def session (W : WalkMaps a s c) (m D T₀ lam : ℕ) :
    Law (Outcome (Fin (stairRuns (m + 1) lam) → Transcript (m + 1) Unit (Entries s D) (Entries s D) × Bool)) :=
  majorityVote (W.recipe m D T₀).conversation.run (stairRuns (m + 1) lam)

/-- The factor by which Eve's advantage may exceed `η`. -/
def loss (m D lam : ℕ) : ℕ := 4 * lam * totalWeight (m + 1) * (3 * (m + 1) * (D + 1) + 2 * m * (2 * D + 6) + 4)

variable (h : W.Suits O m D T₀ P Z S' η) (room : S + (D + 1) * Z + (D + 1) * Z ≤ S')
include h room

/-- The parties agree. -/
theorem Suits.error_le (small : η ≤ 1 / 8) (lam : ℕ) : error (W.session m D T₀ lam) ≤ Real.exp (-lam) := by
  rw [session, Recipe.run_eq]
  exact Behavior.error_le _ ((h.cancels room).reliable.trans (by linarith)) m lam

/-- Eve's advantage is at most `η` times a polynomial. -/
theorem Suits.secure (lam : ℕ) : SecureWith O (W.session m D T₀ lam) S (loss m D lam * η) := by
  rw [session, Recipe.run_eq, loss]
  exact ((h.cancels room).secure lam).mono le_rfl (le_of_eq (by push_cast; ring))

end WalkMaps

/-! ## At all large lengths

At length `ℓ` the lists have `ℓ / p + 1` entries, `λ = ℓ`, and the clock starts after `R (ℓ - 2)`. -/

/-- That leaves room for `2R` messages before the final clock value. -/
private theorem final_clock (R : ℕ) {ℓ : ℕ} (two : 2 ≤ ℓ) : R * ℓ = R * (ℓ - 2) + 2 * R := by
  rw [mul_comm 2, ← mul_add, Nat.sub_add_cancel two]

private theorem exp_is_negligible : Polynomially fun ℓ _ ε => Real.exp (-ℓ) ≤ ε :=
  Level.of_le_exp one_pos (.of_forall fun ℓ => by simp)

namespace IsComputationalWalk
variable {O : GateSet} {m P Z a s c : ℕ → ℕ} {W : ∀ ℓ, WalkMaps (a ℓ) (s ℓ) (c ℓ)}
  (walk : IsComputationalWalk O (m · + 1) P W)
include walk

/-- Every error of a computational walk is negligible. -/
theorem suits (sized : ∀ ℓ, (W ℓ).Sized O (m ℓ + 1) (P ℓ) ((m ℓ + 1) * ℓ) (Z ℓ)) :
    Polynomially fun ℓ => (W ℓ).Suits O (m ℓ) (ℓ * P ℓ) ((m ℓ + 1) * (ℓ - 2)) (P ℓ) (Z ℓ) := fun e => by
  filter_upwards [eventually_ge_atTop 2, walk.ends e, walk.hides e, exp_is_negligible e] with ℓ two ends hides tiny
  have final := final_clock (m ℓ + 1) two
  refine ⟨final ▸ sized ℓ, final ▸ ends, final ▸ hides, le_trans ?_ tiny⟩
  have one : (1 : ℝ) ≤ P ℓ := mod_cast (walk.pos ℓ).2
  refine (Real.one_sub_pow_le_exp_neg_mul (div_le_one_of_le₀ one (by positivity)) _).trans ?_
  gcongr
  rw [mul_one_div, le_div_iff₀ (by linarith)]
  simp

/-- The session has negligible error, and Eve has negligible advantage. -/
theorem session_is_good : Polynomially fun ℓ S ε =>
    error ((W ℓ).session (m ℓ) (ℓ * P ℓ) ((m ℓ + 1) * (ℓ - 2)) ℓ) ≤ ε ∧
      SecureWith O ((W ℓ).session (m ℓ) (ℓ * P ℓ) ((m ℓ + 1) * (ℓ - 2)) ℓ) S ε := fun C => by
  obtain ⟨Z, _, sized⟩ := walk.sized
  have : PolyBounded m := walk.poly.1.mono fun _ => Nat.le_succ _
  have : PolyBounded P := walk.poly.2
  -- Use the walk at a size `ℓ^e` that pays for the reduction and for its loss.
  obtain ⟨e, bound⟩ := Shared.PolyBounded.exists_le_pow (f := fun ℓ =>
    ℓ ^ C + (ℓ * P ℓ + 1) * Z ℓ + (ℓ * P ℓ + 1) * Z ℓ + WalkMaps.loss (m ℓ) (ℓ * P ℓ) ℓ * ℓ ^ C + 8)
    (by unfold WalkMaps.loss totalWeight; fun_prop)
  filter_upwards [eventually_ge_atTop 2, walk.suits sized e, exp_is_negligible C] with ℓ two suits tiny
  replace bound := bound ℓ two
  have room : ℓ ^ C + (ℓ * P ℓ + 1) * Z ℓ + (ℓ * P ℓ + 1) * Z ℓ ≤ ℓ ^ e := by omega
  refine ⟨(suits.error_le room ?small ℓ).trans tiny, (suits.secure room ℓ).mono le_rfl ?loss⟩
  case small => exact one_div_le_one_div_of_le (by norm_num) (mod_cast (by omega : 8 ≤ ℓ ^ e))
  case loss =>
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (by omega : WalkMaps.loss (m ℓ) (ℓ * P ℓ) ℓ * ℓ ^ C ≤ ℓ ^ e)

end IsComputationalWalk

/-- **Proposition 10.2.** The run has polynomial size, and its coins can be drawn from fair bits. -/
theorem computational_walks_give_agreement : Statements.ComputationalWalksGiveAgreement := by
  intro O R P a s c W walk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ → ℕ, R = (m · + 1) := ⟨(R · - 1), funext fun ℓ => (Nat.sub_add_cancel (walk.pos ℓ).1).symm⟩
  obtain ⟨Z, size, sized⟩ := walk.sized
  obtain ⟨rounds, _⟩ := walk.poly
  have : PolyBounded m := rounds.mono fun _ => Nat.le_succ _
  have entries : PolyBounded fun ℓ => ℓ * P ℓ + 1 := by fun_prop
  have moves : CanBeDrawn fun ℓ => Str (a ℓ) := .str (size.mono fun ℓ => (sized ℓ).short.1)
  have coins : CanBeDrawn fun ℓ => Str (c ℓ) := .str (size.mono fun ℓ => (sized ℓ).short.2.2)
  have plans : CanBeDrawn fun ℓ => StairPlan (m ℓ + 1) := .fin (by simp only [length_stopsAndRelays]; fun_prop)
  refine agreementIn_of_conversations (N := fun ℓ => stairRuns (m ℓ + 1) ℓ)
    (T := fun ℓ => Recipe.runSize (m ℓ) (6 * ((m ℓ + 1) * ((ℓ * P ℓ + 1) * Z ℓ))))
    (fun ℓ => ((W ℓ).recipe (m ℓ) (ℓ * P ℓ) ((m ℓ + 1) * (ℓ - 2))).conversation) (fun _ => Nat.succ_pos _) rounds
    (by unfold stairRuns totalWeight; fun_prop) (by unfold Recipe.runSize; fun_prop)
    (.arrow rounds (.arrow entries coins)) (plans.prod (.arrow rounds (.arrow entries (moves.prod coins)))) ?_
    walk.session_is_good
  filter_upwards [eventually_ge_atTop 2] with ℓ two
  exact ((final_clock _ two ▸ sized ℓ).recipe _).conversation le_rfl

end WalkingOut
