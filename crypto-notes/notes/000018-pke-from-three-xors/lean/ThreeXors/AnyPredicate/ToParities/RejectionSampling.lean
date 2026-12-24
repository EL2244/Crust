import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import Foundations.Prob.ClosePi

/-! # Rejection sampling

A trial gives a bit, which says whether it is accepted, and a value. Among n independent trials, each accepted with
probability p, the first accepted value is within distance (1 - p)^n of the conditional distribution (`pj_close`). Also,
a uniform position can be sampled so that, inside a set on which the key is balanced, its key bit equals a fresh coin
(`exists_position_with_key_bit`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- The value of the first accepted trial, or y₀ if none is accepted. -/
def pj_first {Y : Type} (y₀ : Y) : ∀ n, (Fin n → F2 × Y) → Y
  | 0, _ => y₀
  | n + 1, w => if (w 0).1 = 1 then (w 0).2 else pj_first y₀ n fun i => w i.succ

/-- Selecting the first accepted value takes three gates for each bit of each value. -/
theorem hasCirc_first_accepted {Y : Type} [Bits Y] (y₀ : Y) : ∀ n, HasCirc (pj_first y₀ n) (n * (3 * len Y))
  | 0 => (IsProj.const _).hasCirc
  | n + 1 => by
    have ih := (hasCirc_first_accepted y₀ n).comp_proj (f := fun (w : Fin (n + 1) → F2 × Y) (i : Fin n) => w i.succ)
      (by fun_prop)
    have r := HasCirc.ite (IsProj.hasCirc (s := 0) (f := fun w : Fin (n + 1) → F2 × Y => (w 0).1) (by fun_prop))
      (IsProj.hasCirc (s := 0) (f := fun w : Fin (n + 1) → F2 × Y => (w 0).2) (by fun_prop)) ih
    refine (r.congr fun x => rfl).mono ?_
    rw [Nat.add_mul]; omega

/-- Let a trial X be accepted with probability p, and let an accepted value have the distribution μ. Then the first
accepted value among n trials is within distance (1 - p)^n of μ. -/
theorem pj_close {Ω Y : Type} [Finite Ω] [Nonempty Ω] (y₀ : Y) (X : Ω → F2 × Y) (μ : Law Y) (p : ℝ)
    (hp : ((unif Ω).pr fun a => (X a).1 = 1) = p)
    (h : ∀ E : Y → Prop, ((unif Ω).pr fun a => (X a).1 = 1 ∧ E (X a).2) = p * μ.pr E) :
    ∀ n, Close ((1 - p) ^ n) (law fun ω : Fin n → Ω => pj_first y₀ n fun b => X (ω b)) μ
  | 0 => by rw [pow_zero]; exact close_one _ _
  | n + 1 => fun E => by
    have ih := pj_close y₀ X μ p hp h n E
    have p1 : 0 ≤ 1 - p := by have := (unif Ω).pr_le_one fun a => (X a).1 = 1; linarith
    generalize hq : (law fun ω : Fin n → Ω => pj_first y₀ n fun b => X (ω b)).pr E = q at ih
    -- The result is the first trial's value if that is accepted, and otherwise the result of the other n trials.
    have one (a : Ω) :
        (law fun ρ : Fin n → Ω => pj_first y₀ (n + 1) fun b => X ((Fin.cons a ρ : Fin (n + 1) → Ω) b)).pr E =
        (if (X a).1 = 1 ∧ E (X a).2 then 1 else 0) + q * (1 - if (X a).1 = 1 then 1 else 0) := by
      show (law fun ρ : Fin n → Ω => if (X a).1 = 1 then (X a).2 else pj_first y₀ n fun b => X (ρ b)).pr E = _
      by_cases c : (X a).1 = 1
      · simp only [ite_eq_left c]
        rw [law_const, Law.pr_eq, Law.ex_pure]
        by_cases d : E (X a).2
        · rw [ite_eq_left d, ite_eq_left ⟨c, d⟩]; ring
        · rw [ite_eq_right d, ite_eq_right fun z => d z.2]; ring
      · simp only [ite_eq_right c]
        rw [hq, ite_eq_right fun z => c z.1]; ring
    -- So one more trial multiplies the error by 1 - p.
    have hE := h E
    rw [Law.pr_eq] at hp hE
    rw [law_finCons, Law.pr_bind, funext one, Law.ex_add, Law.ex_const_mul, Law.ex_sub, Law.ex_const, hp, hE]
    have e : p * μ.pr E + q * (1 - p) - μ.pr E = (q - μ.pr E) * (1 - p) := by ring
    rw [e, abs_mul, abs_of_nonneg p1, pow_succ]
    exact mul_le_mul_of_nonneg_right ih p1

/-- A distribution on one bit is determined by the probability of 1. -/
theorem pj_bit {μ ν : Law F2} (h : μ.pr (· = 1) = ν.pr (· = 1)) : μ = ν := Law.ext_pr fun b => by
  rcases F2.eq_zero_or_one b with rfl | rfl
  · have e : (fun c : F2 => c = 0) = fun c => ¬c = 1 := funext fun c => propext F2.ne_one_iff.symm
    rw [e, Law.pr_not, Law.pr_not, h]
  · exact h

/-- Let x be balanced on H. Then a uniform position and a fresh bit give a new uniform position that lies in H exactly
if the old one does, and whose key bit is in that case the fresh bit. The proof matches the zeros of x in H with its
ones. -/
theorem exists_position_with_key_bit {u : ℕ} {H : V u → Prop} {x : Key u} (h : BalancedOn H x) :
    ∃ s : V u × F2 → V u, law s = unif (V u) ∧ (∀ p, H (s p) ↔ H p.1) ∧ ∀ p, H p.1 → x (s p) = p.2 := by
  -- On H, the key bit and its complement have the same distribution.
  have l : (law fun v => if H v then some (x v) else none) = law fun v => if H v then some (x v + 1) else none :=
      Law.ext_pr fun o => by
    rw [pr_law, pr_law]
    cases o with
    | none => exact congrArg _ (funext fun v => by by_cases c : H v <;> simp [c])
    | some b =>
      have e (y : V u → F2) : (fun v => (if H v then some (y v) else none) = some b) = fun v => H v ∧ y v = b :=
        funext fun v => by by_cases c : H v <;> simp [c]
      have e0 : ∀ a : F2, (a + 1 = 0) = (a = 1) := fun a => propext (by revert a; decide)
      have e1 : ∀ a : F2, (a + 1 = 1) = (a = 0) := fun a => propext (by revert a; decide)
      rw [e x, e fun v => x v + 1]
      rcases F2.eq_zero_or_one b with rfl | rfl
      · simp only [e0]; exact h
      · simp only [e1]; exact Eq.symm h
  -- So some permutation π of the positions preserves H and flips the key bit there.
  obtain ⟨π, hπ⟩ := exists_perm_of_law_eq l
  have h1 (v : V u) : H (π v) ↔ H v := by
    have := hπ v
    by_cases c : H v <;> by_cases d : H (π v) <;> simp [c, d] at this ⊢
  have h2 (v : V u) (c : H v) : x (π v) + 1 = x v := by
    have := hπ v
    rw [ite_eq_left c, ite_eq_left ((h1 v).2 c)] at this
    exact Option.some.inj this
  -- Keep the position if its key bit is the fresh bit, and otherwise apply π.
  refine ⟨fun p => if x p.1 = p.2 then p.1 else π p.1, ?_, fun p => ?_, fun p c => ?_⟩
  · rw [← law_comp_snd (e := fun v b => x v + b) (fun v => law_add_left (x v)), law_prod']
    refine (Law.bind_congr _ fun b => ?_).trans (Law.bind_const _ _)
    rcases F2.eq_zero_or_one b with rfl | rfl
    · exact (law_congr fun v => ite_eq_left (add_zero _).symm).trans law_id
    · have n : ∀ a : F2, ¬a = a + 1 := by decide
      exact (law_congr fun v => ite_eq_right (n _)).trans (law_bijective π.bijective)
  · by_cases c : x p.1 = p.2
    · simp only [ite_eq_left c]
    · simp only [ite_eq_right c]; exact h1 _
  · by_cases d : x p.1 = p.2
    · simp only [ite_eq_left d]; exact d
    · simp only [ite_eq_right d]
      have k : ∀ a b c : F2, a + 1 = b → ¬b = c → a = c := by decide
      exact k _ _ _ (h2 _ c) d

end NoisyPredicate
