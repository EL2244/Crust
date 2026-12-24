import KeysThatCompose.Walk.Staircase
import KeysThatCompose.Walk.Vote

/-!
# Bob's strategies (Section 2.2)

In each run Bob privately follows one of these strategies, and ends with a *guess* at Alice's bit.

* Stop `j`: send real requests up to round `j` and dummies afterwards. Guess 1.
* Relay after `j`: do the same, but relay in round `j + 1`. Guess 0.
* Read: go down to the bottom, and guess the bit that is seen there.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Function Walk

/-- The `4 m + 1` faces of the die with which Bob picks his strategy. The face `none` is Read. The face `(j, 1, b)` is
Stop `j + b`, and both faces `(j, 0, b)` are Relay after `j`. So the middle entry is his guess. -/
abbrev Strategy (m : ℕ) : Type := Option (Fin m × F2 × F2)

variable {m : ℕ}

/-- The last round in which Bob sends a real request of his own. -/
def Strategy.depth (s : Strategy m) : ℕ := s.elim m fun face => face.1.val + (face.2.1 * face.2.2).val

/-- The round after which he relays, if any. -/
def Strategy.relayAfter (s : Strategy m) : Option (Fin m) :=
  s.bind fun face => if face.2.1 = 0 then some face.1 else none

namespace Staircase
variable {P K A Q R : Type} (St : Staircase P K A Q R)

/-! ## A run as a function of the coins -/

/-- Both parties' coins in round `i`, if Bob's requests are real up to round `j` and Alice's bit is `a`. -/
def roundCoins (p : P) (j : ℕ) (a : F2) (i : Fin (m + 1)) : Law (K × A) :=
  (if i.val ≤ j then St.real p i else St.dummy i).prod (St.choices i a)

/-- The coins of all rounds. -/
def coins (m j : ℕ) (a : F2) : Law (Fin (m + 1) → K × A) := St.plan.bind fun p => Law.pi (St.roundCoins p j a)

/-- The transcript if Bob does not relay. -/
def asPlanned (ω : Fin (m + 1) → K × A) (i : Fin (m + 1)) : Q × R :=
  (St.ask i (ω i).1, St.reply i (ω i).2 (St.ask i (ω i).1))

/-- The transcript if he relays after round `j`. -/
def withRelay (j : Fin m) (ω : Fin (m + 1) → K × A) : Fin (m + 1) → Q × R :=
  let q := St.relay j (ω j.castSucc).1 (St.asPlanned ω j.castSucc).2 (ω j.succ).1
  update (St.asPlanned ω) j.succ (q, St.reply (j + 1) (ω j.succ).2 q)

/-- The bit that he sees in the last reply. -/
def reading (ω : Fin (m + 1) → K × A) : F2 := St.read (ω (Fin.last m)).1 (St.asPlanned ω (Fin.last m)).2

def transcript (s : Strategy m) (ω : Fin (m + 1) → K × A) : Fin (m + 1) → Q × R :=
  s.relayAfter.elim (St.asPlanned ω) fun j => St.withRelay j ω

def guess (s : Strategy m) (ω : Fin (m + 1) → K × A) : F2 := s.elim (St.reading ω) fun face => face.2.1

/-! ## The distribution of a run -/

/-- One run: Alice draws her bit, and Bob his strategy. -/
def run (m : ℕ) : Law (Outcome (Fin (m + 1) → Q × R)) :=
  (unif F2).bind fun a => (unif (Strategy m)).bind fun s =>
    (St.coins m s.depth a).map fun ω => (St.transcript s ω, St.guess s ω, a)

/-- The transcript of the strategy Relay after `j`. -/
def relayed (j : Fin m) (a : F2) : Law (Fin (m + 1) → Q × R) := (St.coins m j a).map (St.withRelay j)

/-- The probability that Read is wrong, summed over the two values of Alice's bit. -/
def misread (m : ℕ) : ℝ := ∑ a, (St.coins m m a).pr (St.reading · ≠ a)

theorem misread_nonneg : 0 ≤ St.misread m := Finset.sum_nonneg fun _ _ => Law.pr_nonneg _ _

theorem stop_eq (j : ℕ) (a : F2) : St.stop m j a = (St.coins m j a).map St.asPlanned :=
  St.plan.bind_congr fun p => Law.pi_map (St.roundCoins p j a) fun i (kc : K × A) =>
    (St.ask i kc.1, St.reply i kc.2 (St.ask i kc.1))

/-- The strategies with their weights: Read has weight 1, and for each `j` the strategies Stop `j`, Stop `j + 1` and
Relay after `j` have weights 1, 1 and 2. -/
theorem ex_run (φ : Outcome (Fin (m + 1) → Q × R) → ℝ) :
    2 * (4 * m + 1) * (St.run m).ex φ = ∑ a, (((St.coins m m a).ex fun ω => φ (St.asPlanned ω, St.reading ω, a)) +
      ∑ j : Fin m, ((St.stop m j a).ex (fun t => φ (t, 1, a)) + (St.stop m (j + 1) a).ex (fun t => φ (t, 1, a)) +
        2 * (St.relayed j a).ex fun t => φ (t, 0, a))) := by
  have faces : (Fintype.card (Strategy m) : ℝ) = 4 * m + 1 := by simp [mul_comm]
  have positive : (2 * (4 * m + 1) : ℝ) ≠ 0 := by positivity
  simp only [run, Law.ex_bind, Law.ex_map, ex_unif, ← Finset.sum_div, faces, ZMod.card, Nat.cast_ofNat]
  rw [div_div, mul_comm _ (2 : ℝ), mul_div_cancel₀ _ positive]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
  simp only [Fintype.sum_prod_type, F2.sum_univ, stop_eq]
  rw [add_comm, two_mul]
  rfl

end Staircase
end KeysThatCompose
