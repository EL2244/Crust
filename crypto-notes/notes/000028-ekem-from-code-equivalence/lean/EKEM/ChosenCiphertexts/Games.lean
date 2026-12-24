import EKEM.ChosenCiphertexts.Challenges
import EKEM.ChosenCiphertexts.Games.Hiding
import EKEM.ChosenCiphertexts.Trees
import EKEM.Scheme.KeyEncoding

/-! # Steps 1 to 4, for fixed keys

The real game is changed three times, for both values of the hidden bit: the challenges are drawn in advance,
decapsulation becomes ideal, and the page of a challenge is programmed only when it is used. The two games that result
differ only on queries that interrupt the simulation. This gives inequality (13.1). -/

noncomputable section
namespace EKEM

variable {U T Q q m : ℕ} {l : ℝ}

/-- The probability that one of `m` runs is interrupted at a challenge of key `i`. -/
def interrupted (A : Program Query) (T m : ℕ) (i : Fin U) (S : Law (Simulation U)) : ℝ :=
  S.ex fun S => atLeastOnce m (S.caught A T i)

theorem interrupted_mem {A : Program Query} (asks : A.CostsAtMost queries Q) (i : Fin U) (S : Law (Simulation U)) :
    interrupted A T m i S ∈ Set.Icc (0 : ℝ) 1 :=
  ex_mem_unit _ fun S => atLeastOnce_mem m (S.caught_eq asks i ▸ Attacker.weight_mem _ fun _ _ _ h => ⟨i, h⟩)

namespace Keys
variable (k : Keys U)

def sources (i : Fin U) : Source := (k.sk i).pk.source k.base

def input : List Bool := (List.ofFn fun i => (k.sk i).pk).flatMap PublicKey.encode

/-- The probability of the output 1 in the real game with these keys. -/
def real (A : Program Query) (b : Bool) : ℝ :=
  (unif (Pair → Page)).ex fun P =>
    A.probIn (withPages k.base P) (realGame (withPages k.base P) k.sk b) [] k.input (· 0 = true)

/-- The same after the three changes. -/
def late (A : Attacker Q) (b : Bool) : ℝ := (unif _).ex fun P => (unif _).ex fun ω => A.prob (k.lateGame b P ω)

theorem real_sub_late_le {A : Program Query} (hU : U ≤ 2 ^ 32) (steps : A.CostsAtMost (fun _ => 1) T)
    (asks : A.CostsAtMost queries Q) (hl : 0 < l) (b : Bool) : |k.real A b - k.late (asks.attacker T k.input) b| ≤
      Q * (l + 4 * (1 + 1 / l) * (unif Coins).pr (¬ k.Good ·)) + 1 / 2 ^ 336 +
        (1 / 2 ^ 336 + (Q / 2 ^ 199 + 1 / 2 ^ 336)) := by
  have advance : k.real A b = (unif (Index U → Draw)).ex fun d => (unif _).ex fun P =>
      (asks.attacker T k.input).prob (drawnGame (withPages k.base P) k.sk b d) := by
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun P => ?_
    rw [probIn_eq_plays asks steps, plays_realGame (s := []) (ω := default)
      (fun i => decodeKey_encode (k.honest i).valid) _ _ rfl (by simp [Returned, Record.Used]), Record.redraw_nil]
    rfl
  rw [advance]
  exact (abs_sub_le ..).trans
    (add_le_add (Law.abs_ex_sub_le_const _ fun d => k.close_ideal _ b d hl) (k.close_late _ b hU))

theorem late_sub_revealing_le (A : Attacker Q) (b : Bool) :
    |k.late A b - (unif _).ex fun P => (randomOracle maxQuery).ex fun f => (unif _).ex fun ω =>
      A.prob (k.lateGame b (revealing f P) ω)| ≤ 1 / 2 ^ 336 := by
  have mem {α : Type} (μ : Law α) (P : α → Pair → Page) :=
    ex_mem_unit μ fun a => ex_mem_unit (unif _) fun ω => A.prob_mem (k.lateGame b (P a) ω)
  rw [late, ex_redraw (fun (P : Pair → Page) (q : Pair × Fin 528) => (P q.1).tag.2 q.2) withTails (fun _ _ => rfl)
    fun _ _ => rfl]
  refine (abs_ex_sub_le_add_pr _ (fun _ => mem ..) (fun _ => mem ..) le_rfl fun P distinct =>
    abs_nonpos_iff.2 (sub_eq_zero.2 (ex_revealing distinct fun P => (unif _).ex fun ω =>
      A.prob (k.lateGame b P ω)).symm)).trans ?_
  rw [zero_add]
  exact pr_not_allDistinct

/-- The two last games differ by little more than the chance of an interruption. With probability `θ`, no two sorted
integers are equal and the halves are uniform. -/
theorem late_sub_late {A : Program Query} (asks : A.CostsAtMost queries Q)
    (superposed : A.CostsAtMost superposedQueries q) (hm : 1 ≤ m) (hl : 0 < l) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (inside : ∀ H, Inside θ (simulations uniformHalf k.sources H) (simulations sortedHalf k.sources H)) :
    |k.late (asks.attacker T k.input) true - k.late (asks.attacker T k.input) false| ≤
      1 / 2 ^ 336 + (1 - θ + q * l + (1 + 1 / (m * l)) * ∑ i, θ * (unif _).ex fun P =>
        interrupted A T m i (simulations uniformHalf k.sources (withPages k.base P))) + 1 / 2 ^ 336 := by
  refine (abs_sub_le ..).trans (add_le_add ((abs_sub_le ..).trans (add_le_add (k.late_sub_revealing_le _ true) ?_))
    ((abs_sub_comm ..).trans_le (k.late_sub_revealing_le _ false)))
  let bound (S : Simulation U) := q * l + (1 + 1 / (m * l)) * ∑ i, atLeastOnce m (S.caught A T i)
  calc _ ≤ (unif _).ex fun P => (simulations sortedHalf k.sources (withPages k.base P)).ex fun S =>
      min 1 (bound S) := by
        refine Law.abs_ex_sub_le _ fun P => (randomOracle maxQuery).abs_ex_sub_le fun f => ?_
        refine (k.late_sub_late_le _ f P (attacker_superposed asks superposed _) hm hl).trans_eq ?_
        refine Eq.trans ?_ (k.ex_challenges fun message challenge => min 1 (bound (k.simulation f P message challenge)))
        simp only [bound, Simulation.caught_eq asks]
        rfl
    _ ≤ (unif _).ex fun P => 1 - θ + θ * (simulations uniformHalf k.sources (withPages k.base P)).ex bound :=
        Law.ex_mono _ fun P => ((inside _).ex_le fun _ => min_le_left ..).trans <|
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun _ => min_le_right ..) hθ.1)
    _ ≤ _ := by
        simp only [bound, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_sum, interrupted, ← Finset.mul_sum]
        linarith [mul_le_of_le_one_left (mul_nonneg q.cast_nonneg hl.le) hθ.2]

set_option exponentiation.threshold 400 in
/-- **Inequality (13.1)**, for fixed keys and before the best `l` is chosen. -/
theorem real_sub_real_le {A : Program Query} (hU : U ≤ 2 ^ 32) (steps : A.CostsAtMost (fun _ => 1) T)
    (asks : A.CostsAtMost queries Q) (superposed : A.CostsAtMost superposedQueries q) (hm : 1 ≤ m) (hl : 0 < l) :
    |k.real A true - k.real A false| ≤ Q * (2.1 / 2 ^ 168 + 8.1 * 2 ^ 168 * (unif Coins).pr (¬ k.Good ·)) +
      1 / 2 ^ 274 + q * l + (1 + 1 / (m * l)) * ∑ i, (1 - 1 / 2 ^ 275) * (unif _).ex fun P =>
        interrupted A T m i (simulations uniformHalf k.sources (withPages k.base P)) := by
  have close (b) := abs_le.1 (k.real_sub_late_le (l := 1 / 2 ^ 168) hU steps asks (by positivity) b)
  have last := abs_le.1 (k.late_sub_late (T := T) asks superposed hm hl (by norm_num) (simulations_inside hU _))
  have : (0 : ℝ) ≤ Q := Q.cast_nonneg
  have := mul_nonneg this ((unif Coins).pr_nonneg (¬ k.Good ·))
  rw [one_div_one_div] at close
  exact abs_le.2 ⟨by linarith [(close true).1, (close false).2, last.1],
    by linarith [(close true).2, (close false).1, last.2]⟩

end Keys

end EKEM
