import Shared.Probability.Concentration.Jensen
import WhiteBox.Separation.Hybrid

/-!
# From the expected payoff to the advantage (Lemma 8.6, Step 3)

An adversary might win with some oracles and lose with others. It can find out which by rehearsing the game on its own, and
then staking on the actual game whatever it won in the rehearsal. Its expected winnings are the square of its expected
payoff.
-/

noncomputable section
namespace WhiteBox.Separation
open Complexity Cryptography Filter

/-- Two circuits and a state. -/
abbrev Choice : Type := OracleCircuit × OracleCircuit × BitString

def Choice.circuit (s : Choice) (β : Bool) : OracleCircuit := if β then s.2.1 else s.1

section
variable (t ν : ℕ) (Γ : Answers) (choose : Law Choice) (guess : BitString → BitString → Law Bool)

/-- The expected reward after the choice `s`. -/
def gain (s : Choice) : ℝ :=
  (unif Bool).ex fun β => (randomString t).ex fun r => (guess s.2.2 (Γ (.obf (encode (s.circuit β)) r))).ex (reward β)

open Classical in
/-- `ObfuscationOracle.payoff`, for arbitrary answers. -/
def payoff : ℝ :=
  choose.ex fun s => if codeLength s.1 = codeLength s.2.1 ∧ s.1.run Γ = s.2.1.run Γ then gain t Γ guess s else 0

open Classical in
/-- The part `α_ν` of the payoff that comes from circuits of length `ν`. -/
def payoffAt : ℝ := choose.ex fun s => if Equivalent ν Γ s.circuit then gain t Γ guess s else 0

theorem payoff_eq_sum {q : ℕ} (short : ∀ s ∈ choose.support, codeLength s.1 < q) :
    payoff t Γ choose guess = ∑ ν ∈ Finset.range q, payoffAt t ν Γ choose guess := by
  simp only [payoffAt, ← Law.ex_sum]
  refine choose.ex_congr_support fun s hs => ?_
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 (short s hs))
    fun ν _ other => ite_eq_right fun h => other (h false).1.symm]
  classical exact if_congr (by simp [Equivalent, Choice.circuit, eq_comm]) rfl rfl

end

namespace Helper
variable {Cell : Type} [Coded Cell] (h : Helper Cell) (t : ℕ) {K : ℕ} {choose : Experiment Cell Choice}
  {guess : BitString → BitString → Experiment Cell Bool}

/-- The adversary plays the game against itself, and records its choice, the hidden bit and its guess. -/
def rehearsal (ν : ℕ) (choose : Experiment Cell Choice) (guess : BitString → BitString → Experiment Cell Bool) :
    Experiment Cell (Choice × Bool × Bool) := fun Γ B =>
  (choose Γ B).bind fun s => (unif Bool).bind fun β => (randomString t).bind fun r =>
    (guess s.2.2 (Γ (.obf ((encode (s.circuit β)).take ν) r)) Γ B).map fun β' => (s, β, β')

theorem stable_rehearsal (ν : ℕ) (first : h.Stable choose K) (second : ∀ state x, h.Stable (guess state x) K) :
    h.Stable (rehearsal t ν choose guess) (K + (ν + t + 1 + K)) :=
  first.bind fun s => .coins _ fun β _ => .coins _ fun r hr =>
    (Stable.query (q := .obf ((encode (s.circuit β)).take ν) r) (by simp [Query.size, mem_support_randomString.1 hr])).bind
      fun x => (second s.2.2 x).map fun β' => (s, β, β')

open Classical in
/-- The payoff of a rehearsal. -/
def rehearsed (equivalent : (Bool → OracleCircuit) → Prop) (record : Choice × Bool × Bool) : ℝ :=
  if equivalent record.1.circuit then reward record.2.1 record.2.2 else 0

omit [Coded Cell] in
theorem ex_rehearsed (ν : ℕ) (Γ : Answers) (B : Cell → Oracle) :
    (rehearsal t ν choose guess Γ B).ex (rehearsed (Equivalent ν Γ)) = payoffAt t ν Γ (choose Γ B) (guess · · Γ B) :=
  (choose Γ B).ex_congr fun s => by
    by_cases equivalent : Equivalent ν Γ s.circuit
    · simp only [rehearsed, Law.ex_bind, Law.ex_map, ite_eq_left equivalent, gain,
        fun β => List.take_of_length_le (l := encode (s.circuit β)) (equivalent β).1.le]
    · simp only [rehearsed, Law.ex_bind, Law.ex_map, ite_eq_right equivalent, Law.ex_const]

/-- The square of `α_ν` is what an insensitive adversary wins, so it is small by Step 2. -/
theorem mean_payoffAt_sq_le (ν : ℕ) (first : h.Stable choose K) (second : ∀ state x, h.Stable (guess state x) K) :
    ∀ᶠ N in atTop, (h.mean N fun Γ B => payoffAt t ν Γ (choose Γ B) (guess · · Γ B) ^ 2) ≤
      (4 * (3 * K + ν + t + 1) + 1 : ℕ) * (1 / 2 ^ t) := by
  classical
  filter_upwards [every_bet_wins_little t ν (3 * K + ν + t + 1)] with N small
  obtain ⟨m, insensitive, lazy⟩ :=
    ((h.stable_rehearsal t ν first second).prod first).mono (K' := 3 * K + ν + t + 1) (by omega) N []
  let stake (a : (Choice × Bool × Bool) × Choice) (equivalent : (Bool → OracleCircuit) → Prop) : ℝ :=
    if equivalent a.2.circuit then rehearsed equivalent a.1 else 0
  let bet (y : ((Choice × Bool × Bool) × Choice) × List (Cell × Oracle)) : Bet (3 * K + ν + t + 1) :=
    { circuit := y.1.2.circuit
      guess x Γ := (h.law N Γ).bind fun B => guess y.1.2.2.2 x Γ (patch y.2 B)
      stake := stake y.1
      insensitive x := ((second _ x).insensitive N y.2).mono (by omega)
      bounded _ := by simp only [stake, rehearsed]; split_ifs <;> simp
      fair _ different := ite_eq_right different }
  refine le_trans (Law.ex_congr _ fun H => ?_).le (small _ (insensitive.map bet))
  generalize gamma H = Γ
  calc ((h.law N Γ).ex fun B => payoffAt t ν Γ (choose Γ B) (guess · · Γ B) ^ 2)
      = (h.law N Γ).ex fun B => ((rehearsal t ν choose guess Γ B).prod (choose Γ B)).ex fun a =>
          stake a (Equivalent ν Γ) * gain t Γ (guess · · Γ B) a.2 := Law.ex_congr _ fun B => by
        refine ((sq _).trans (congrArg (· * _) (ex_rehearsed t ν Γ B).symm)).trans ((Law.ex_prod_mul ..).symm.trans ?_)
        exact Law.ex_congr _ fun a => by simp only [stake, mul_ite, ite_mul, mul_zero, zero_mul]
    _ = (m Γ).ex fun y => (h.law N Γ).ex fun B => stake y.1 (Equivalent ν Γ) * gain t Γ (guess · · Γ (patch y.2 B)) y.1.2 :=
        lazy Γ fun a B => stake a (Equivalent ν Γ) * gain t Γ (guess · · Γ B) a.2
    _ = (m Γ).ex fun y => (randomString t).ex fun r => (bet y).winnings ν Γ r := Law.ex_congr _ fun y => by
        simp only [Bet.winnings, bet, gain, Law.ex_const_mul, Law.ex_bind, Law.ex_comm (h.law N Γ) (unif Bool),
          Law.ex_comm _ (randomString t)]
    _ = _ := Law.ex_comm ..

/-- **Lemma 8.6, indistinguishability,** for an adversary whose circuits are shorter than `q`. -/
theorem mean_abs_payoff_le {q : ℕ} (first : h.Stable choose K) (second : ∀ state x, h.Stable (guess state x) K)
    (short : ∀ Γ B, ∀ s ∈ (choose Γ B).support, codeLength s.1 < q) :
    ∀ᶠ N in atTop, (h.mean N fun Γ B => |payoff t Γ (choose Γ B) (guess · · Γ B)|) ≤
      q * √((4 * (3 * K + q + t + 1) + 1 : ℕ) * (1 / 2 ^ t)) := by
  filter_upwards [(eventually_all_finset (Finset.range q)).2 fun ν _ => h.mean_payoffAt_sq_le t ν first second] with N square
  simp only [payoff_eq_sum _ _ _ _ (short _ _), mean_eq_world] at square ⊢
  refine (Law.ex_mono _ fun _ => Finset.abs_sum_le_sum_abs _ _).trans ((Law.ex_sum ..).trans_le ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun ν hν => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
  refine (Law.ex_abs_le_sqrt_ex_sq ..).trans (Real.sqrt_le_sqrt ((square ν hν).trans ?_))
  gcongr
  exact (Finset.mem_range.1 hν).le

end Helper
end WhiteBox.Separation
