import MerklePuzzles.Statements
import MerklePuzzles.Cost.Sizes
import Shared.Complexity.Circuit.MajoritySize
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Concentration.Hoeffding

/-!
# Circuits for cuts do not need coins

This is Adleman's argument, which the paper gives before the proof of Theorem 12.5. The bitwise majority of many copies
of a circuit errs so rarely that one choice of the coins serves all inputs. The number of copies is linear in the length
of the input and the output, which for cuts is polynomial in `N` and so does not affect an exponential size.
-/

noncomputable section
namespace MerklePuzzles
open Complexity Finset Filter

namespace Adleman
variable {Ω : Type} {m l K : ℕ} (g : BitString m × Ω → BitString l)

/-- Some `K` choices of the coins give the likely output by a majority, on every input that has a likely output. -/
theorem exists_good_coins [Finite Ω] [Nonempty Ω] (many : 18 * (m + l + 1) ≤ K) :
    ∃ coins : Fin K → Ω, ∀ x y, 2 / 3 ≤ ((unif Ω).pr fun ρ => g (x, ρ) = y) → K < 2 * #{i | g (x, coins i) = y} := by
  let Bad (p : BitString m × BitString l) (coins : Fin K → Ω) : Prop :=
    2 / 3 ≤ ((unif Ω).pr fun ρ => g (p.1, ρ) = p.2) ∧ 2 * #{i | g (p.1, coins i) = p.2} ≤ K
  -- By Hoeffding's inequality, the coins are rarely bad for one input and output.
  have rare (p) : ((unif Ω).iid (Fin K)).pr (Bad p) ≤ Real.exp (-(2 * K * (1 / 6) ^ 2)) := by
    by_cases likely : 2 / 3 ≤ (unif Ω).pr fun ρ => g (p.1, ρ) = p.2
    · simpa only [Bad, Fintype.card_fin, likely, true_and] using Law.hoeffding_majority (ε := 1 / 6)
        (fun _ : Fin K => unif Ω) (fun _ ρ => g (p.1, ρ) = p.2) (fun _ => by linarith) (by norm_num)
    · simpa [Bad, likely] using (Real.exp_pos _).le
  -- This is enough for a union bound over all inputs and outputs.
  have few : (2 : ℝ) ^ (m + l) < Real.exp (2 * K * (1 / 6) ^ 2) :=
    have many : 18 * ((m : ℝ) + l + 1) ≤ K := by exact_mod_cast many
    calc (2 : ℝ) ^ (m + l) ≤ Real.exp 1 ^ (m + l) := by gcongr; linarith [Real.add_one_le_exp 1]
      _ < _ := by rw [← Real.exp_nat_mul, Real.exp_lt_exp]; push_cast; linarith
  obtain ⟨coins, good⟩ := ((unif Ω).iid (Fin K)).exists_forall_not (E := Bad) <| by
    refine (sum_le_sum fun p _ => rare p).trans_lt ?_
    rw [sum_const, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact lt_of_eq_of_lt (by simp [pow_add]) few
  exact ⟨coins, fun x y likely => not_le.1 fun minority => good (x, y) ⟨likely, minority⟩⟩

/-- The bitwise majority of `K` copies of `g`, whose coins are wired in. -/
def vote (coins : Fin K → Ω) (x : BitString m) : BitString l :=
  fun j => F2.toBool (Complexity.majority fun i => F2.ofBool (g (x, coins i) j))

variable {g}

theorem vote_eq {coins : Fin K → Ω} {x : BitString m} {y : BitString l} (most : K < 2 * #{i | g (x, coins i) = y}) :
    vote g coins x = y := by
  have wins {votes : Fin K → F2} {c : F2} (h : K < 2 * #{i | votes i = c}) : Complexity.majority votes = c := by
    by_contra wrong
    have := card_le_of_majority_ne wrong
    have total := card_filter_add_card_filter_not (s := univ) fun i => votes i = c
    rw [card_univ, Fintype.card_fin] at total
    omega
  funext j
  rw [vote, wins (c := F2.ofBool (y j)), F2.toBool_ofBool]
  exact most.trans_le (Nat.mul_le_mul_left 2 (card_le_card fun i hi => by simp [(mem_filter.1 hi).2]))

theorem hasCirc_vote [Bits Ω] {s t : ℕ} (circuit : HasCirc g s)
    (voting : HasCirc (fun votes : Fin K → F2 => Complexity.majority votes) t) (coins : Fin K → Ω) :
    HasCirc (vote g coins) (l * t + K * s) := by
  have copies : HasCirc (fun x i => g (x, coins i)) _ :=
    .pi_const fun i => circuit.comp_proj (IsProj.id.prodMk (.const _))
  have votes : HasCirc (fun (y : Fin K → BitString l) j =>
      F2.toBool (Complexity.majority fun i => F2.ofBool (y i j))) _ :=
    .pi_const fun j => (voting.comp_proj (.pi fun i => ((IsProj.apply j).comp (IsProj.apply i)).ofBool)).toBool
  exact (votes.comp copies).mono (by simp)

/-- The factor by which a circuit with fewer than `L` inputs and outputs grows when its coins are removed. There are at
most `36 L` copies, and a majority of so many bits for each output. -/
def price (L : ℕ) : ℕ := L * (36 * L * (36 * L + 2) ^ 2) + 36 * L

end Adleman

open Adleman

/-- **Adleman's theorem,** with the size made explicit. -/
theorem InSize.without_coins {X Y : Type} [Written X] [Written Y] {A : X → Law Y} {f : X → Y} {S S' : ℝ}
    (h : InSize A S) (likely : ∀ x, 2 / 3 ≤ (A x).pr (· = f x)) (one : 1 ≤ S)
    (larger : price (Written.length X + Written.length Y + 1) * S ≤ S') :
    ∃ C, HasCirc C ⌊S'⌋₊ ∧ ∀ x, C (wires x) = wires (f x) := by
  obtain ⟨C, ⟨r, -, g, circuit, hg⟩, hC⟩ := h
  obtain ⟨K, many, few, voting⟩ :=
    exists_hasCirc_majority (x := 18 * (Written.length X + Written.length Y + 1)) (by omega)
  obtain ⟨coins, good⟩ := exists_good_coins g many
  have small : HasCirc (vote g coins) (price (Written.length X + Written.length Y + 1) * ⌊S⌋₊) := by
    refine (hasCirc_vote circuit voting coins).mono ?_
    rw [price, add_mul _ _ ⌊S⌋₊, ← mul_assoc 2 18]
    exact Nat.add_le_add ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (Nat.floor_pos.2 one)))
      (Nat.mul_le_mul_right _ (by omega))
  have correct (x : X) : vote g coins (wires x) = wires (f x) := vote_eq <| good _ _ <|
    calc 2 / 3 ≤ (A x).pr (· = f x) := likely x
      _ ≤ ((A x).map wires).pr (· = wires (f x)) := (A x).pr_mono (E' := (wires · = wires (f x))) fun _ => congrArg _
      _ = _ := congrArg (Law.pr · (· = wires (f x))) ((hC x).symm.trans (hg _))
  refine ⟨_, small.mono (Nat.le_floor ?_), correct⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (Nat.cast_nonneg _)).trans larger

/-! ## The problems on cuts -/

/-- Every input is valid, and has at most one correct output. -/
theorem cutProblems_unique {P : ℕ → Problem} (h : P ∈ cutProblems) (N : ℕ) (x : (P N).Input) :
    (P N).valid x ∧ ∀ y y', (P N).correct x y → (P N).correct x y' → y = y' := by
  rcases h with ((⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩ <;> refine ⟨trivial, fun _ _ h h' => ?_⟩
  exacts [Bool.eq_iff_iff.2 (Iff.trans h (Iff.symm h')), Subtype.ext (IsGreatest.unique h h'),
    Bool.eq_iff_iff.2 (Iff.trans h (Iff.symm h')), Subtype.ext (IsGreatest.unique h h')]

attribute [local instance] Scale.exponential

/-- The input and the output have `2 ^ o(N)` bits. -/
theorem cutProblems_short {P : ℕ → Problem} (h : P ∈ cutProblems) :
    Small fun N => Written.length (P N).Input + Written.length (P N).Output := by
  have : Small fun N => N :=
    .of_le logScale fun N => ((Nat.pow_lt_pow_iff_right one_lt_two).1 (scale_lt_two_pow N)).le
  have long (c : ℕ) (k : ℕ → ℕ) [Small k] : Small fun N => (2 * (k N * 2 ^ N ^ c)).size :=
    .of_le (fun N => 2 * k N + N ^ c) fun N => Nat.size_le.2 <| by
      rw [← mul_assoc, pow_add]
      exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  -- The bits of one weight, and those of a sum of `N²` weights.
  let weight (c N : ℕ) := (2 * 2 ^ N ^ c).size
  let total (c N : ℕ) := (2 * (N * N * 2 ^ N ^ c)).size
  have (c : ℕ) : Small (weight c) := by simpa only [one_mul] using long c fun _ => 1
  have (c : ℕ) : Small (total c) := long c fun N => N * N
  rcases h with ((⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩
  · exact (inferInstance : Small fun N => N * (N * (2 * (2 * weight c N))) + weight c N + 1)
  · exact (inferInstance : Small fun N => N * (N * (2 * (2 * weight c N))) + total c N)
  · exact (inferInstance : Small fun N => N * (N * weight c N) + weight c N + 1)
  · exact (inferInstance : Small fun N => N * (N * weight c N) + total c N)

/-- **The coins of a circuit for cuts can be removed,** at an arbitrarily small loss in the exponent. -/
theorem cuts_without_coins {P : ℕ → Problem} (problem : P ∈ cutProblems) {γ γ' : ℝ} (nonneg : 0 ≤ γ) (lt : γ < γ') :
    ∀ᶠ N : ℕ in atTop,
      (∃ A, InSize A (2 ^ (γ * N)) ∧ (P N).SolvedBy A) → (P N).SolvedWithoutCoins (2 ^ (γ' * N)) := by
  have unique := cutProblems_unique problem
  have small (L : ℕ → ℕ) (_ : Small L) : Small fun N => price (L N + 1) := by
    unfold price
    infer_instance
  filter_upwards [(small _ (cutProblems_short problem)).grows.le (γ' - γ) (sub_pos.2 lt)] with N cheap
  rintro ⟨A, size, solves⟩
  replace solves (x) := solves x (unique N x).1
  choose f correct using fun x => (A x).exists_of_pr_pos (lt_of_lt_of_le (by norm_num) (solves x))
  have likely (x) : 2 / 3 ≤ (A x).pr (· = f x) :=
    (solves x).trans ((A x).pr_mono fun y hy => (unique N x).2 _ _ hy (correct x))
  refine (size.without_coins likely (Real.one_le_rpow one_le_two (by positivity)) ?_).imp
    fun C h => ⟨h.1, fun x _ => ⟨f x, h.2 x, correct x⟩⟩
  refine (mul_le_mul_of_nonneg_right cheap (by positivity)).trans (le_of_eq ?_)
  rw [show scale N = 2 ^ N from rfl, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_add two_pos]
  congr 1
  ring

end MerklePuzzles
