import LearningDnf.Background.Chance
import LearningDnf.Labels.Defs

/-! # Terms, their names and their probabilities -/

noncomputable section
namespace LearningDnf.Terms
open Pke Finset Chance

variable {N K : ℕ}

/-- The term is the product of K literals and constants. -/
def Short (K : ℕ) (T : Term N) : Prop := ∃ names : Fin K → Name N, ∀ x, termValue names x = 1 ↔ Holds T x

theorem short_of_length_le {T : Term N} (le : T.length ≤ K) : Short K T := by
  refine ⟨fun k => if h : k < T.length then (some T[k].1, T[k].2 + 1) else (none, 1), fun x => ?_⟩
  have literal : ∀ a b : F2, a + (b + 1) = 1 ↔ a = b := by decide
  rw [termValue, prod_bits_eq_one]
  constructor
  · intro all l mem
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem mem
    have := all ⟨k, lt.trans_le le⟩
    rw [dite_eq_left lt] at this
    exact (literal _ _).1 this
  · intro holds k
    split
    · exact (literal _ _).2 (holds _ (List.getElem_mem _))
    · exact zero_add _

/-- A term that is not short rarely holds at a uniform point. -/
theorem rare_of_not_short {T : Term N} (wide : ¬Short K T) : (unif (V N)).pr (Holds T) ≤ 1 / 2 ^ K := by
  classical
  have many : K ≤ #T.toFinset := by
    by_contra few
    obtain ⟨names, h⟩ := short_of_length_le (K := K) (T := T.toFinset.toList) (by rw [length_toList]; omega)
    exact wide ⟨names, fun x => (h x).trans (by simp only [Holds, mem_toList, List.mem_toFinset])⟩
  by_cases satisfiable : ∃ x, Holds T x
  · obtain ⟨x₀, holds⟩ := satisfiable
    -- Distinct literals of a satisfiable term have distinct variables.
    have distinct : Function.Injective fun l : T.toFinset => l.1.1 := fun l l' (same : l.1.1 = l'.1.1) =>
      Subtype.ext (Prod.ext same (by rw [← holds _ (List.mem_toFinset.1 l.2), ← holds _ (List.mem_toFinset.1 l'.2), same]))
    refine ((Law.pr_mono _ fun x h => funext fun l => h _ (List.mem_toFinset.1 l.2)).trans_eq
      (pr_eq_of_unif (law_restrict distinct) fun l : T.toFinset => l.1.2)).trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [Fintype.card_fun, Fintype.card_coe, ZMod.card]
    exact_mod_cast Nat.pow_le_pow_right two_pos many
  · rw [pr_never _ (not_exists.1 satisfiable)]
    positivity

/-- A distribution that makes no point more than B times as likely does the same for every event. -/
theorem pr_le_of_smooth {D : Law (V N)} {B : ℝ} (smooth : ∀ x, D.pr (· = x) ≤ B / 2 ^ N) (E : V N → Prop) :
    D.pr E ≤ B * (unif (V N)).pr E := by
  classical
  rw [Law.pr_eq, Law.pr_eq, D.ex_eq_sum, (unif (V N)).ex_eq_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc, pr_unif_eq, mul_one_div]
  exact mul_le_mul_of_nonneg_right (by simpa using smooth x) (by split <;> norm_num)

theorem pr_exists_mem_le {α β : Type} (μ : Law α) {F : List β} {E : β → α → Prop} {p : ℝ} (h : ∀ T ∈ F, μ.pr (E T) ≤ p) :
    (μ.pr fun x => ∃ T ∈ F, E T x) ≤ F.length * p := by
  have := μ.pr_exists_le_card_mul_const fun i : Fin F.length => h _ (List.get_mem F i)
  rw [Fintype.card_fin] at this
  exact (μ.pr_mono fun x ⟨T, mem, holds⟩ => let ⟨i, eq⟩ := List.get_of_mem mem; ⟨i, eq ▸ holds⟩).trans this

/-- If a formula with N terms is true a quarter of the time, one of its terms holds with probability 1/(8N). -/
theorem exists_likely_term {F : List (Term N)} {f : V N → F2} (few : F.length ≤ N) (or : IsOr F f) (N_pos : 0 < N)
    {D : Law (V N)} (often : 1 / 4 ≤ D.pr fun x => f x = 1) : ∃ T ∈ F, 1 / (8 * N) ≤ D.pr (Holds T) := by
  by_contra! rare
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 N_pos
  have := (pr_exists_mem_le D fun T mem => (rare T mem).le).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (by positivity))
  rw [← pr_congr D or, show (N : ℝ) * (1 / (8 * N)) = 1 / 8 by field_simp] at this
  linarith

/-- About half of the labels are 1, so a quarter of the hard functions are true a quarter of the time. -/
theorem often_true {L : ℕ} {C : Class N} (d : HardLabels C L) (four : 4 ≤ L) :
    1 / 4 ≤ (unif d.Ω).pr fun ω => 1 / 4 ≤ (law (d.point ω)).pr fun x => d.f ω x = 1 := by
  classical
  have first := (abs_le.1 (d.random Unit (by simpa using Nat.one_le_two_pow) (fun z => z.2 ())
    (IsProj.hasCirc (by fun_prop)))).1
  have real : ((unif (d.Ω × (Unit → d.Ξ))).pr fun p => d.f p.1 (d.point p.1 (p.2 ())) = 1) =
      (unif d.Ω).ex fun ω => (law (d.point ω)).pr fun x => d.f ω x = 1 :=
    (pr_unif_prod _).trans (ex_congr _ fun ω =>
      congrArg (Law.pr · fun ξ => d.f ω (d.point ω ξ) = 1) (law_apply (K := fun _ : Unit => d.Ξ) ()))
  have ideal : ((unif ((d.Ω × (Unit → d.Ξ)) × (Unit → F2))).pr fun p => p.2 () = 1) = 1 / 2 :=
    (pr_unif_snd fun u : Unit → F2 => u () = 1).trans
      ((pr_eq_of_unif (law_apply (K := fun _ : Unit => F2) ()) 1).trans (by simp))
  have small : (1 : ℝ) / 2 ^ L ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.pow_le_pow_right two_pos four)
  have markov := (unif d.Ω).ex_mono (φ := fun ω => (law (d.point ω)).pr fun x => d.f ω x = 1)
    (ψ := fun ω => 1 / 4 + 3 / 4 * if 1 / 4 ≤ (law (d.point ω)).pr fun x => d.f ω x = 1 then 1 else 0) fun ω => by
      split_ifs <;> linarith [(law (d.point ω)).pr_le_one fun x => d.f ω x = 1]
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq] at markov
  rw [pr_law, pr_law, real, ideal] at first
  linarith

end LearningDnf.Terms
