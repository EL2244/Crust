import Foundations.Prob.Characters
import Foundations.Prob.Products
import LearningDnf.Equations.Defs

/-! # Equations that only a true term solves

We look for a term that holds at a fair share of the points, and only where the label is 1. It has to pass a test on each of
many blocks of examples. A block consists of several rows, and the test has two clauses: in some row the term holds an odd
number of times, and in the whole block it holds at an even number of points labelled 0. Testing parities spares us
Razborov's approximation of the paper's ORs. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace LearningDnf.SearchForTerm
open Pke Finset Chance Distinguishers Equations

variable {N L n R B k g : ℕ}

theorem pr_all_rows {A A' Ω α : Type} [Fintype A] [Finite A'] [Finite Ω] [Nonempty Ω] (X : Ω → α) (E : (A' → α) → Prop) :
    ((samples (A × A') X).pr fun e => ∀ a, E fun a' => e (a, a')) = (samples A' X).pr E ^ Fintype.card A := by
  rw [samples, samples, pr_law _ E, ← pr_unif_forall, ← law_equiv (Equiv.curry A A' Ω).symm, pr_law]
  rfl

/-- The test of a function T on one block. -/
def Passes (T : V N → F2) (e : Fin n × Fin R → Example N) : Prop :=
  (∃ i, ∑ r, T (e (i, r)).1 = 1) ∧ ∑ w, ((e w).2 + 1) * T (e w).1 = 0

section
variable {C : Class N} (d : HardLabels C L) (ω : d.Ω) (T : V N → F2)

/-- If the first clause holds, then T is 1 somewhere, and a coin toss decides the second. -/
theorem tossed_labels_fail : (samples (Fin n × Fin R) (tossedExample d ω)).pr (Passes T) ≤ 1 / 2 := by
  classical
  rw [Law.pr_eq, ex_samples, ex_unif_pairs]
  refine Law.ex_le_const _ fun ξ => ?_
  rw [← Law.pr_eq]
  by_cases zero : (fun w => T (d.point ω (ξ w))) = 0
  · refine (pr_never _ fun y ⟨⟨i, odd⟩, _⟩ => zero_ne_one (odd ▸ sum_eq_zero fun r _ => congrFun zero (i, r)).symm).trans_le ?_
    norm_num
  · refine le_of_le_of_eq (Law.pr_mono _ fun y ⟨_, even⟩ => ?_) (pr_dotProduct_eq_half zero (-∑ w, T (d.point ω (ξ w))))
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ even)
    rw [dotProduct, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by simp only [tossedExample]; ring

/-- In a long row of odd length, a term that often holds does so an odd number of times with probability at least 1/4. -/
theorem true_term_passes (never_errs : ∀ x, T x = 1 → d.f ω x = 1) (often : 1 ≤ R * (law (d.point ω)).pr fun x => T x = 1) :
    1 - (1 - 1 / 4) ^ n ≤ (samples (Fin n × Fin (2 * R + 1)) (trueExample d ω)).pr (Passes T) := by
  have row : ((samples (Fin (2 * R + 1)) (trueExample d ω)).pr fun e => ¬∑ r, T (e r).1 = 1) ≤ 1 - 1 / 4 := by
    have product : ((samples (Fin (2 * R + 1)) (trueExample d ω)).ex fun e => F2.sign (∑ r, T (e r).1)) =
        ((law (d.point ω)).ex fun x => F2.sign (T x)) ^ (2 * R + 1) := by
      simp only [ex_samples, F2.sign_sum]
      exact (ex_unif_prod fun (_ : Fin (2 * R + 1)) ξ => F2.sign (T (d.point ω ξ))).trans
        (by rw [prod_const, card_univ, Fintype.card_fin]; rfl)
    rw [Law.ex_sign, Law.ex_sign] at product
    have nonneg := (law (d.point ω)).pr_nonneg fun x => T x = 1
    generalize ((law (d.point ω)).pr fun x => T x = 1) = p at often product nonneg
    have small : (1 - 2 * p) ^ (2 * R + 1) ≤ 1 / 2 ^ 1 := by
      rcases le_total (2 * p) 1 with h | h
      · exact missed_le h (by push_cast; nlinarith)
      · exact ((odd_two_mul_add_one R).pow_nonpos (sub_nonpos.2 h)).trans (by norm_num)
    rw [Law.pr_not]
    linarith
  have rows := pr_all_rows (A := Fin n) (A' := Fin (2 * R + 1)) (trueExample d ω) fun e => ¬∑ r, T (e r).1 = 1
  rw [Fintype.card_fin] at rows
  refine le_trans (sub_le_sub_left (rows.trans_le (pow_le_pow_left₀ (Law.pr_nonneg ..) row n)) 1) ?_
  rw [← Law.pr_not, samples, pr_law, pr_law]
  refine Law.pr_mono _ fun ξ some_row => ⟨by simpa only [not_forall, not_not] using some_row, sum_eq_zero fun w _ => ?_⟩
  exact (by decide : ∀ y t : F2, (t = 1 → y = 1) → (y + 1) * t = 0) _ _ (never_errs _)

end

/-! ## The tests as a system of equations

A pointer holds g names, and the term is the product of what k pointers name. The product numbered `none` is a constant. -/

def system (e : Fin B × Fin n × Fin R → Example N) : System (Fin B × Bool) (Fin n) (Option (Fin n × Fin R)) k (Fin g → Name N)
  | (_, second), _, none => (if second then 1 else 0, fun _ _ => 1)
  | (b, second), i, some w => (if second then (e (b, w)).2 + 1 else if w.1 = i then 1 else 0, fun _ v => termValue v (e (b, w)).1)

theorem solves_system (pos : 0 < n) (e : Fin B × Fin n × Fin R → Example N) (j : Fin k → Fin g → Name N) :
    Solves j (system e) ↔ ∀ b, Passes (fun x => ∏ a, termValue (j a) x) fun w => e (b, w) := by
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have first (b i) : value (system e (b, false) i) j = ∑ r, ∏ a, termValue (j a) (e (b, i, r)).1 := by
    rw [value, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_eq_single i fun i' ne => by simp [system, ne]]
    simp [system]
  have second (b i) : value (system e (b, true) i) j = 1 + ∑ w, ((e (b, w)).2 + 1) * ∏ a, termValue (j a) (e (b, w)).1 := by
    simp [value, Fintype.sum_option, system]
  simp only [Solves, Passes, Prod.forall, Bool.forall_bool, first, second, exists_const,
    (by decide : ∀ z : F2, 1 + z = 1 ↔ z = 0)]

theorem system_is_cheap : LocalCirc (system (B := B) (n := n) (R := R) (N := N) (k := k) (g := g)) (g + 1) := by
  refine .pi fun ⟨b, second⟩ => .pi fun i => .pi fun w => ?_
  cases w with
  | none => exact (IsProj.const _).localCirc
  | some w =>
    refine .prodMk ((IsShift.localCirc (by fun_prop)).mono (by omega)) (.pi fun _ => .pi fun v => HasCirc.localCirc ?_)
    have wire (a : Fin g) : IsProj fun e : Fin B × Fin n × Fin R → Example N => (v a).1.elim 0 (e (b, w)).1 := by
      cases (v a).1 <;> simp only [Option.elim] <;> fun_prop
    exact (HasCirc.prod_unary univ (fun a z => z + (v a).2) fun a _ => (wire a).hasCirc (s := 0)).mono (by simp)

theorem exists_pointers {K : ℕ} (T : Fin K → Name N) (room : K ≤ k * g) :
    ∃ j : Fin k → Fin g → Name N, (fun x => ∏ a, termValue (j a) x) = termValue T := by
  let place : Fin k × Fin g ≃ Fin K ⊕ Fin (k * g - K) := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun a i => Sum.elim T (fun _ => (none, 1)) (place (a, i)), funext fun x => ?_⟩
  refine ((Fintype.prod_prod_type _).symm.trans
    (place.prod_comp fun s => Name.value (Sum.elim T (fun _ => (none, 1)) s) x)).trans ?_
  simp [Fintype.prod_sum_type, termValue, Name.value]

/-- A true term that often holds passes the tests on all blocks with probability at least 1/2. -/
theorem true_term_solves {C : Class N} {K : ℕ} (d : HardLabels C L) (ω : d.Ω) (T : Fin K → Name N) (room : K ≤ k * g)
    (never_errs : ∀ x, termValue T x = 1 → d.f ω x = 1) (often : 1 ≤ R * (law (d.point ω)).pr fun x => termValue T x = 1) :
    1 / 2 ≤ (samples (Fin B × Fin (4 * (B + 1)) × Fin (2 * R + 1)) (trueExample d ω)).pr fun e =>
      ∃ j : Fin k → Fin g → Name N, Solves j (system e) := by
  obtain ⟨j, hj⟩ := exists_pointers T room
  refine le_trans ?_ (Law.pr_mono _ fun e all => ⟨j, (solves_system (by omega) e j).2 all⟩)
  rw [hj, pr_all_rows, Fintype.card_fin]
  have block := true_term_passes (n := 4 * (B + 1)) d ω _ never_errs often
  have rare : (1 - 1 / 4 : ℝ) ^ (4 * (B + 1)) ≤ 1 / 2 ^ (B + 1) := missed_le (by norm_num) (by push_cast; linarith only)
  have union : (B * (1 / 2 ^ (B + 1)) : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul, pow_succ]
    exact_mod_cast Nat.mul_le_mul_right 2 B.lt_two_pow_self.le
  have nonneg := (samples (Fin (4 * (B + 1)) × Fin (2 * R + 1)) (trueExample d ω)).pr_nonneg (Passes (termValue T))
  generalize Law.pr _ (Passes (n := 4 * (B + 1)) (R := 2 * R + 1) (termValue T)) = p at block nonneg ⊢
  have bernoulli := one_add_mul_le_pow (a := p - 1) (by linarith only [nonneg]) B
  rw [add_sub_cancel] at bernoulli
  have fails : 1 - p ≤ 1 / 2 ^ (B + 1) := (sub_le_comm.1 block).trans rare
  linarith only [bernoulli, union, mul_le_mul_of_nonneg_left fails (Nat.cast_nonneg B)]

/-- **The counting problem is hard.** There are a few more blocks than the pointers have bits. -/
theorem counting_terms_is_hard {m ρ S : ℕ} (d : Draw m L) (room : 4 * m ≤ k * g) (names : (m + 2) * g ≤ ρ)
    (hB : B = ρ * k + (k + 3 + 2)) (few : 4 * (B + 1) ≤ 2 ^ m) (long : 3 * m + 5 ≤ ρ) (size : S + ρ + 2 ≤ L)
    (level : k + 3 + 2 ≤ L) : ¬CountingIsEasy k (4 * (B + 1)) ρ (2 ^ S) := by
  have examples : 2 ^ m * (4 * (B + 1) * (2 * (8 * 2 ^ m) + 1) + 1) ≤ 2 ^ ρ := calc
    _ ≤ 2 ^ m * (2 ^ m * (17 * 2 ^ m) + 2 ^ m * (15 * 2 ^ m)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul few (by omega)) (Nat.succ_le_of_lt (by positivity)))
    _ = 2 ^ (3 * m + 5) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos long
  refine counting_is_hard (p := 3) (Γ := Unit) d.toHardLabels
    (fun _ => system (B := B) (n := 4 * (B + 1)) (R := 2 * (8 * 2 ^ m) + 1) (k := k) (g := g))
    (fun _ => system_is_cheap.mono (((Nat.le_mul_of_pos_left g (by omega)).trans names).trans_lt Nat.lt_two_pow_self))
    ?complete (fun ω _ j => ?sound) (by simp; omega) (by simp)
    (by simpa using (Nat.le_mul_of_pos_left _ m.two_pow_pos).trans examples) ?pointers ?examples size level
  case complete =>
    have often := d.often_good
    rw [Law.pr_eq] at often
    refine le_trans (by norm_num) ((mul_le_mul_of_nonneg_left often (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_)
    rw [← Law.ex_const_mul]
    refine Law.ex_mono _ fun ω => ?_
    rw [Law.ex_const]
    split_ifs with good
    · rw [div_le_iff₀ (by positivity)] at good
      exact (mul_one _).trans_le (true_term_solves _ ω _ room (d.never_errs ω) (by push_cast; linarith only [good]))
    · exact (mul_zero _).trans_le (Law.pr_nonneg ..)
  case sound =>
    simp only [solves_system (show 0 < 4 * (B + 1) by omega)]
    rw [pr_all_rows, Fintype.card_fin, ← hB, ← one_div_pow]
    exact pow_le_pow_left₀ (Law.pr_nonneg ..) (tossed_labels_fail ..) B
  case pointers =>
    rw [Fintype.card_fun, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Name.fits_in_bits m) g).trans ((pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos names))
  case examples =>
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul (by omega) (Nat.le_succ _)).trans (examples.trans (Nat.pow_le_pow_right two_pos (by omega)))

end LearningDnf.SearchForTerm
