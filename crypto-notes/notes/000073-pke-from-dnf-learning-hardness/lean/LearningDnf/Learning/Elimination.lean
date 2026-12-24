import LearningDnf.Labels.Terms
import LearningDnf.Learning.Learners

/-! # Learning by trying all short terms

This is Valiant's algorithm. It keeps the terms of width K that hold at no example with the label 0, and predicts with
their OR. -/

noncomputable section
namespace LearningDnf.Elimination
open Pke Finset Chance

variable {N s : ℕ} (K : ℕ)

def eliminate : Predictor N (Fin s) := fun p =>
  (∏ T : Fin K → Name N, (termValue T p.2 * (∏ r, (termValue T (p.1 r).1 * ((p.1 r).2 + 1) + 1)) + 1)) + 1

theorem eliminate_eq_one (p : (Fin s → Example N) × V N) : eliminate K p = 1 ↔
    ∃ T : Fin K → Name N, termValue T p.2 = 1 ∧ ∀ r, termValue T (p.1 r).1 = 1 → (p.1 r).2 = 1 := by
  simp only [eliminate, F2.add_one_eq_one_iff, prod_bits_eq_one, F2.mul_eq_one_iff, not_forall, not_exists, not_and,
    not_not, exists_prop]

theorem hasCirc_eliminate {M : ℕ} (two : 2 ≤ M) (hK : K ≤ M) (hs : s ≤ M) (terms : Fintype.card (Fin K → Name N) ≤ M) :
    HasCirc (eliminate K : Predictor N (Fin s)) (M ^ 7) := by
  have term (T : Fin K → Name N) : HasCirc (termValue T) K :=
    (HasCirc.prod_unary (s := 0) univ (fun k b => b + (T k).2) (f := fun k (x : V N) => (T k).1.elim 0 x)
      fun _ _ => IsProj.hasCirc (by fun_prop)).mono (by simp)
  have given (r : Fin s) : IsProj fun p : (Fin s → Example N) × V N => p.1 r := by fun_prop
  have passes (T : Fin K → Name N) (r : Fin s) :=
    HasCirc.op (fun a b => a * (b + 1) + 1) ((term T).comp_proj (given r).fst) ((given r).snd.hasCirc (s := 0))
  have silent (T : Fin K → Name N) := HasCirc.op (fun a b => a * b + 1)
    ((term T).comp_proj (f := fun p : (Fin s → Example N) × V N => p.2) (by fun_prop))
    (HasCirc.prod univ fun r _ => passes T r)
  have all := (HasCirc.prod univ fun T _ => silent T).op (· + ·) ((IsProj.const (1 : F2)).hasCirc (s := 0))
  refine HasCirc.mono all ?_
  rw [card_univ, card_univ, Fintype.card_fin]
  monomial_bound two

/-- The point x satisfies a term of width K that implies f. -/
def Covered (f : V N → F2) (x : V N) : Prop := ∃ T : Fin K → Name N, termValue T x = 1 ∧ ∀ y, termValue T y = 1 → f y = 1

theorem covered_of_short {F : List (Term N)} {f : V N → F2} (or : IsOr F f) {T : Term N}
    (mem : T ∈ F) (short : Terms.Short K T) {x : V N} (holds : Holds T x) : Covered K f x :=
  let ⟨names, same⟩ := short
  ⟨names, (same x).2 holds, fun y h => (or y).2 ⟨T, mem, (same y).1 h⟩⟩

/-- It is unlikely that an event misses s samples and then hits the next. -/
theorem pr_surprise_le {Ξ : Type} [Finite Ξ] [Nonempty Ξ] (pos : 0 < s) (E : Ξ → Prop) :
    ((unif ((Fin s → Ξ) × Ξ)).pr fun q => (∀ r, ¬E (q.1 r)) ∧ E q.2) ≤ 1 / s := by
  classical
  have product : ((unif ((Fin s → Ξ) × Ξ)).pr fun q => (∀ r, ¬E (q.1 r)) ∧ E q.2) =
      (unif Ξ).pr E * (unif (Fin s → Ξ)).pr fun X => ∀ r, ¬E (X r) := by
    rw [pr_unif_prod, Law.pr_eq (unif (Fin s → Ξ)), ← Law.ex_const_mul]
    refine ex_congr _ fun X => ?_
    by_cases misses : ∀ r, ¬E (X r)
    · rw [ite_eq_left misses, mul_one]; exact pr_congr _ fun _ => and_iff_right misses
    · rw [ite_eq_right misses, mul_zero]; exact pr_never _ fun _ h => misses h.1
  rw [product, pr_unif_forall fun ξ => ¬E ξ, Law.pr_not, Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.2 pos)]
  have nonneg := (unif Ξ).pr_nonneg E
  have le_one := (unif Ξ).pr_le_one E
  generalize (unif Ξ).pr E = p at nonneg le_one
  have miss : 0 ≤ (1 - p) ^ s := pow_nonneg (by linarith) s
  have both : (1 + p) ^ s * (1 - p) ^ s ≤ 1 := mul_pow (1 + p) _ s ▸ pow_le_one₀ (by nlinarith) (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right (one_add_mul_le_pow (a := p) (by linarith) s) miss]

/-- The algorithm errs only at a positive point that is not covered, or by a wrong term that has survived all the
examples. -/
theorem error_le (pos : 0 < s) (τ : Target N) : τ.error (eliminate K : Predictor N (Fin s)) ≤
    ((law τ.point).pr fun x => τ.f x = 1 ∧ ¬Covered K τ.f x) + Fintype.card (Fin K → Name N) * (1 / s) := by
  let wrong (T : Fin K → Name N) (ξ : τ.Ξ) : Prop := ¬(termValue T (τ.point ξ) = 1 → τ.f (τ.point ξ) = 1)
  rw [pr_law, ← pr_unif_snd (Ξ := Fin s → τ.Ξ)]
  refine le_trans ?_ ((Law.pr_or_le _ _ _).trans
    (add_le_add le_rfl (Law.pr_exists_le_card_mul_const _ fun T => pr_surprise_le pos (wrong T))))
  refine (pr_unif_prod fun q : (Fin s → τ.Ξ) × τ.Ξ =>
    eliminate K (fun r => τ.sample (q.1 r), τ.point q.2) ≠ τ.f (τ.point q.2)).symm.trans_le (Law.pr_mono _ fun q errs => ?_)
  by_cases label : τ.f (τ.point q.2) = 1
  · exact .inl ⟨label, fun ⟨T, holds, implies⟩ =>
      errs (((eliminate_eq_one K _).2 ⟨T, holds, fun _ => implies _⟩).trans label.symm)⟩
  · obtain ⟨T, holds, kept⟩ := (eliminate_eq_one K _).1 (F2.eq_one_of_ne_zero (F2.ne_one_iff.1 label ▸ errs))
    exact .inr ⟨T, fun r h => h (kept r), fun h => label (h holds)⟩

/-- In size N^O(K) one learns all targets whose positive points are mostly covered by terms of width K. -/
theorem exists_learner {S : ℕ} (two : 2 ≤ N) (size : N ^ (21 * (K + 1)) ≤ S) : ∃ A : Learner N (Fin S) S, ∀ τ : Target N,
    ((law τ.point).pr fun x => τ.f x = 1 ∧ ¬Covered K τ.f x) ≤ 1 / N / 2 → A.error τ ≤ 1 / N := by
  obtain ⟨M, hM⟩ : ∃ M, M = (N ^ 3) ^ (K + 1) := ⟨_, rfl⟩
  have names : (N + 1) * 2 ≤ N ^ 3 := by monomial_bound two
  have spare : Fintype.card (Fin K → Name N) * (N * 2) ≤ M :=
    hM ▸ Nat.mul_le_mul (by simpa using Nat.pow_le_pow_left names K) (by omega)
  have large : K + 1 < M := hM ▸ Nat.lt_pow_self (by omega)
  have size : M ^ 7 ≤ S := le_trans (le_of_eq (by rw [hM, ← pow_mul, ← pow_mul]; congr 1; omega)) size
  obtain ⟨A, same⟩ := Learner.enlarge (I := Fin M) ⟨.of Unit, fun _ => eliminate K, fun _ =>
    hasCirc_eliminate (N := N) K (by omega) (by omega) le_rfl ((Nat.le_mul_of_pos_right _ (by omega)).trans spare)⟩
    ((Fintype.card_fin M).trans_le ((Nat.le_self_pow (by omega) M).trans size)) size
  refine ⟨A, fun τ covered => ?_⟩
  rw [(same τ).trans ((unif Unit).ex_const (τ.error (eliminate (s := M) K)))]
  refine (error_le (s := M) K (by omega) τ).trans ?_
  have : (Fintype.card (Fin K → Name N) : ℝ) * (1 / M) ≤ 1 / N / 2 := by
    rw [mul_one_div, div_div, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (by positivity), one_mul]
    exact_mod_cast spare
  linarith

/-- Formulas whose terms have width K are learnable in size N^O(K) under all distributions. -/
theorem exists_learner_of_narrow {S : ℕ} (two : 2 ≤ N) (size : N ^ (21 * (K + 1)) ≤ S) : ∃ A : Learner N (Fin S) S,
    ∀ (τ : Target N) (F : List (Term N)), (∀ T ∈ F, T.length ≤ K) → IsOr F τ.f → A.error τ ≤ 1 / N := by
  refine (exists_learner K two size).imp fun A learns τ F narrow or =>
    learns τ ((pr_never _ fun x ⟨one, uncovered⟩ => ?_).trans_le (by positivity))
  obtain ⟨T, mem, holds⟩ := (or x).1 one
  exact uncovered (covered_of_short K or mem (Terms.short_of_length_le (narrow T mem)) holds)

open Terms in
/-- Verbeurgt's observation: under the uniform distribution, the long terms can be ignored. -/
theorem exists_learner_of_dnf {S : ℕ} (two : 2 ≤ N) (size : N ^ (21 * (K + 1)) ≤ S) (long : N * (N * 2) ≤ 2 ^ K) :
    ∃ A : Learner N (Fin S) S, ∀ f, IsDnf N f → A.error (.uniform f) ≤ 1 / N := by
  refine (exists_learner K two size).imp fun A learns f ⟨F, few, or⟩ => learns _ ?_
  calc ((unif (V N)).pr fun x => f x = 1 ∧ ¬Covered K f x)
    _ ≤ (unif (V N)).pr fun x => ∃ T ∈ F, ¬Short K T ∧ Holds T x := Law.pr_mono _ fun x ⟨one, uncovered⟩ =>
      let ⟨T, mem, holds⟩ := (or x).1 one
      ⟨T, mem, fun short => uncovered (covered_of_short K or mem short holds), holds⟩
    _ ≤ F.length * (1 / 2 ^ K) := pr_exists_mem_le _ fun T _ => by
      by_cases short : Short K T
      · exact (pr_never _ fun _ h => h.1 short).trans_le (by positivity)
      · exact (Law.pr_mono _ fun _ h => h.2).trans (rare_of_not_short short)
    _ ≤ 1 / N / 2 := by
      rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ few).trans long

end LearningDnf.Elimination
