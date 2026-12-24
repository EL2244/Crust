import EKEX.DirectProduct.Patterns
import EKEX.DirectProduct.PotentialRecursion
import EKEX.DirectProduct.Table

/-! # The direct product theorems, for any numbers -/

noncomputable section
namespace EKEX
open Finset Pattern
variable {P : Protocol} {R : RunModel P} {O : Observers} {T₀ τ σ U V ε τ' : ℝ} {n slack : ℕ}

theorem pr_guess_le (I : Finset (Fin P.runs)) (y : P.String) {E : P.String → Prop} (forces : ∀ b, E b → ∀ i ∈ I, b i = y i) :
    (unif P.String).pr E ≤ (1 / 2) ^ #I := by
  refine (Law.pr_mono _ forces).trans_eq ?_
  rw [unif_pi, Law.pr_pi_forall_mem _ I fun i b => b = y i]
  simp only [pr_unif_eq, prod_const, Fintype.card_bool, Nat.cast_ofNat]

namespace RunModel.Hides
variable (h : R.Hides O T₀ τ σ U V slack)
include h

theorem leak_nonneg : 0 ≤ leak τ σ U V := by
  obtain ⟨_, _, _, _, -, -⟩ := h.range
  unfold leak
  positivity

section
variable (pos : 0 < ε) (large : leak τ σ U V / 2 + 0.00007 + ε ≤ τ') (first : n ≤ R.firstDegree) (later : R.most + n ≤ R.degree)
include pos large first later

/-- **Any test.** If for given messages its acceptance probabilities sum to at most `Γ` over all strings, then it accepts Bob's
string hardly more often than if up to `j` hidden bits were independent of the messages. This holds for each pattern, on each event
for the coins of the runs that are not hidden. -/
theorem test_pattern_le {K : P.Messages × P.String → Law Bool} (A : O.AmplifiesTest K U V slack) {Γ : ℝ} (nonneg : 0 ≤ Γ)
    (total : ∀ m, ∑ x, (K (m, x)).pr (· = true) ≤ Γ) (j : ℕ) (π : Pattern R) (views) (E : P.String → Prop) [DecidablePred E]
    (outside : ∀ a b, (∀ i ∉ π.hidden, a i = b i) → (E a ↔ E b)) :
    ((unif P.String).ex fun a => if E a then π.value ∅ ∅ views (fun y => (K y).pr (· = true)) a else 0) ≤ (unif P.String).pr E *
      (Γ * (1 / 2 + τ') ^ min #π.hidden j + (√Γ * (τ' / 0.29) ^ n + 0.29 * (σ * U) ^ 2 / ε * j * (1 + τ') ^ j)) := by
  have hτ : 0 ≤ τ' := by linarith [h.leak_nonneg]
  obtain ⟨J, hidden, size⟩ := exists_subset_card_eq (min_le_left #π.hidden j)
  have := ex_value_le (fun a => mean_le_guessBound (views := views) (a := a) (θ := 0.71) (z := τ' / 0.29) hidden
    (fun _ => Law.pr_nonneg _ _) nonneg (Real.sqrt_nonneg Γ) (by norm_num) (by positivity) hτ (by positivity) (le_of_eq (by ring))
    (h.acceptance A π pos large) (fun I _ m x => ?_) first later) E
    fun a b => outside _ _ fun i hi => ite_eq_right fun k => hi (hidden k)
  · simp only [guessBound, size, add_assoc] at this
    refine this.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add le_rfl ?_)) (Law.pr_nonneg _ _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) (by positivity))
      (pow_le_pow_right₀ (by linarith) (min_le_right _ _)) (by positivity) (by positivity)
  rw [← ex_law (fun (b : P.String) i => if i ∈ I then b i else x i) fun y => (K (m, y)).pr (· = true)]
  have small (y) : (law fun (b : P.String) i => if i ∈ I then b i else x i).mass y ≤ (1 / 2) ^ #I :=
    pr_guess_le I y (E := fun b => (fun i => if i ∈ I then b i else x i) = y) fun b eq i hi => eq ▸ (ite_eq_left hi).symm
  generalize (law fun (b : P.String) i => if i ∈ I then b i else x i) = μ at small
  have guess : (μ.ex fun y => (K (m, y)).pr (· = true)) ≤ Γ * (1 / 2) ^ #I := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (total m) (by positivity))
    rw [Law.ex_eq_sum_mass, sum_mul]
    exact sum_le_sum fun y _ => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (small y) (Law.pr_nonneg _ _))
  refine le_min guess (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt nonneg, pow_right_comm, sq]
  exact (mul_le_of_le_one_left (μ.ex_nonneg _ fun _ => Law.pr_nonneg _ _) (μ.ex_le_const fun _ => Law.pr_le_one _ _)).trans
    (guess.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) nonneg))

/-- The same for a batch. -/
theorem test_le {K : P.Messages × P.String → Law Bool} (A : O.AmplifiesTest K U V slack) {Γ : ℝ} (nonneg : 0 ≤ Γ)
    (total : ∀ m, ∑ x, (K (m, x)).pr (· = true) ≤ Γ) (impartial : R.Impartial) (balanced : ∃ a, R.Balanced a) (j : ℕ) :
    (unif P.String).pr R.Balanced * (P.batch.ex fun B => if P.Accepts B then (K (B.messages, B.bobString)).pr (· = true) else 0) ≤
      Γ * ((R.verdicts.iid (Fin P.runs)).ex fun v => if P.AcceptsVerdicts v then (1 / 2 + τ') ^ min #{i | v i = .hidden} j else 0) +
        (√Γ * (τ' / 0.29) ^ n + 0.29 * (σ * U) ^ 2 / ε * j * (1 + τ') ^ j) := by
  have hτ : 0 ≤ τ' := by linarith [h.leak_nonneg]
  refine (R.ex_accepted_le (p := fun y => (K y).pr (· = true))
    (bound := fun S => Γ * (1 / 2 + τ') ^ min #S j + (√Γ * (τ' / 0.29) ^ n + 0.29 * (σ * U) ^ 2 / ε * j * (1 + τ') ^ j))
    impartial balanced fun π views => ?_).trans ?_
  · simpa only [ite_true, Law.pr_true, one_mul] using
      h.test_pattern_le pos large first later A nonneg total j π views (fun _ => True) fun _ _ _ => Iff.rfl
  rw [← sub_le_iff_le_add', ← Law.ex_const_mul, ← Law.ex_sub]
  refine Law.ex_le_const _ fun v => ?_
  split_ifs
  · exact (add_sub_cancel_left _ _).le
  · rw [mul_zero, sub_zero]; positivity

/-- **A list of guesses, by replacement**, on an event for the coins of the runs that are not hidden. -/
theorem guesses_le {guesses : P.Messages → Law (List P.String)} {i j : ℕ} {q : ℝ} (A : O.AmplifiesCounts guesses i U V slack)
    (short : ∀ m, ∀ l ∈ (guesses m).support, l.length ≤ q) (nonneg : 0 ≤ q) (small : q < 2 ^ 256) (few : j ≤ i) (some : 0 < P.runs)
    (π : Pattern R) (views) (E : P.String → Prop) [DecidablePred E] (outside : ∀ a b, (∀ i ∉ π.hidden, a i = b i) → (E a ↔ E b)) :
    ((unif P.String).ex fun a => if E a then π.value ∅ ∅ views (fun y => (guesses y.1).pr (y.2 ∈ ·)) a else 0) ≤
      q * (1 / 2 + τ') ^ #π.hidden + (unif P.String).pr E * guessBound q q (2 * τ') τ' (0.29 * (σ * U) ^ 2 / ε) n j := by
  have hτ : 0 ≤ τ' := by linarith [h.leak_nonneg]
  obtain ⟨J, hidden, size⟩ := exists_subset_card_eq (min_le_left #π.hidden j)
  have test := A.test (J := J) (fun m l hl => by exact_mod_cast (short m l hl).trans_lt small) ⟨0, some⟩ (by omega)
  have := ex_value_le (fun a => mean_le_guessBound (views := views) (a := a) (θ := 1 / 2) (z := 2 * τ') hidden
    (fun _ => Law.pr_nonneg _ _) nonneg nonneg (by norm_num) (by positivity) hτ (by positivity) (by linarith)
    (h.acceptance test π pos large) (fun I inside m x => ?_) first later) E
    fun a b => outside _ _ fun i hi => ite_eq_right fun k => hi (hidden k)
  · refine le_trans (Law.ex_mono _ fun a => ?_) (this.trans ?_)
    · unfold value
      split_ifs
      exacts [Law.ex_mono _ fun m => (guesses m).pr_mono fun l hl => decide_eq_true ⟨_, hl, fun _ _ => rfl⟩, le_rfl, le_rfl]
    refine le_trans ?_ (add_le_add (mul_le_of_le_one_left (by positivity) ((unif P.String).pr_le_one E)) le_rfl)
    rw [← mul_add, size]
    refine mul_le_mul_of_nonneg_left ?_ (Law.pr_nonneg _ _)
    rcases le_total j #π.hidden with le | le
    · rw [min_eq_right le]
      exact le_add_of_nonneg_left (by positivity)
    · have : 0.29 * (σ * U) ^ 2 / ε * #π.hidden * (1 + τ') ^ #π.hidden ≤ 0.29 * (σ * U) ^ 2 / ε * j * (1 + τ') ^ j :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity)) (pow_le_pow_right₀ (by linarith) le)
          (by positivity) (by positivity)
      have : 0 ≤ q * (1 / 2 + τ') ^ j := by positivity
      rw [min_eq_left le, guessBound, guessBound]
      linarith
  simp only [min_self, Law.pr_eq, Law.ex_map, decide_eq_true_eq]
  rw [Law.ex_comm]
  refine Law.ex_le_const_support _ fun l hl => ?_
  rw [← Law.pr_eq]
  simp only [← List.mem_toFinset (l := l)]
  exact (Law.pr_exists_mem_le_card_mul _ _ fun y _ => pr_guess_le I y fun b eq i hi => ((eq i (inside hi)).trans (ite_eq_left hi)).symm).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr l.toFinset_card_le).trans (short m l hl)) (by positivity))

end

/-- **A list of guesses, by the potential.** The table bounds the potential, in units that are proportional to Eve's size. -/
theorem potential_le {guesses : P.Messages → Law (List P.String)} {scale : ℝ} (X : Table.Rates) (A : O.AmplifiesCounts guesses X.n U V slack)
    (short : ∀ m, ∀ l ∈ (guesses m).support, l.length ≤ scale * X.q) (small : scale * X.q < 2 ^ 256) (range : 1 ≤ scale * X.range)
    (leaks : leak τ σ U V ≤ X.τ) (size : 2.14 * (σ * U) ≤ X.k * √scale) (likely : 1 ≤ 2 ^ 20 * R.nearness 0)
    (near : ∀ c, √(R.nearness c) ≤ X.near c) (degree : X.degree = R.degree) (π : Pattern R)
    (halves : ∀ g, #{j ∈ π.hidden | R.half j = g} ≤ X.s) (gaps : List ℕ) (c : ℕ) (coarse : X.finest + gaps.sum ≤ 1500)
    (room : c + gaps.length < R.firstDegree ∧ R.size + c + gaps.length < 2 * R.degree ∧ X.M + c + gaps.length < R.degree) :
    ∃ Z, π.Bounded guesses X.M X.n c (X.finest + gaps.sum) Z ∧ Table.Above scale X.n (X.potentials gaps c) Z := by
  have nonneg : 0 ≤ scale := by by_contra k; nlinarith [(X.range.cast_nonneg : (0 : ℝ) ≤ _)]
  have high : 1 ≤ scale * (X.range * 2 ^ 60 : ℕ) / 2 ^ 60 := by push_cast; linarith
  have step {c e ρ l} (coarse : e ≤ 1500) (room : c < R.firstDegree ∧ R.size + c < 2 * R.degree ∧ X.M + c < R.degree)
      (leans : π.Leans guesses X.M X.n (c + 1) e ρ) (above : Table.Above scale X.n l ρ) :
      ∃ Z, π.Bounded guesses X.M X.n c e Z ∧ Table.Above scale X.n (X.step c e l) Z := by
    have weight : (X.weight c : ℝ) = X.s * (2 / (R.degree - X.M - c + 1 : ℝ)) := by simp [Table.Rates.weight, degree]
    have wide : (X.M + c : ℝ) < R.degree := by exact_mod_cast room.2.2
    have hw : (0 : ℝ) ≤ X.weight c := weight ▸ mul_nonneg X.s.cast_nonneg (div_nonneg zero_le_two (by linarith))
    have up (x : ℚ) : (x : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast Nat.le_ceil x
    simp only [Table.Rates.step, Table.force_eq]
    refine ⟨_, leans.bounded h A short small halves coarse room.1 room.2.1 room.2.2
      (by linarith [R.nearness_mono c.zero_le]) weight ?_ ?_, above.rise nonneg ?_⟩
    · have := up ((1 + X.weight c) * X.τ * 2 ^ 20)
      push_cast at this
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left leaks hw]
    · have := mul_le_mul_of_nonneg_right (up ((1 + X.weight c * X.near c) * X.k * 2 ^ 40)) (Real.sqrt_nonneg scale)
      push_cast at this
      have k := mul_pos h.range.σ_pos h.range.U_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have product := mul_le_mul (near c) size (by positivity) ((Real.sqrt_nonneg _).trans (near c))
      linear_combination this + 2 ^ 40 * size + 2 ^ 40 * X.weight c * product
    · refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (up _) nonneg) (by positivity))
      push_cast
      ring
  induction gaps generalizing c with
  | nil =>
    refine step coarse room leans_one ⟨List.length_replicate, fun i le => high.trans_eq ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by omega), Option.getD_some]
  | cons gap gaps ih =>
    rw [List.length_cons] at room
    rw [List.sum_cons, add_comm gap, ← add_assoc] at coarse ⊢
    obtain ⟨Z, bounded, above⟩ := ih (c + 1) (by omega) (by omega)
    exact step coarse (by omega) (bounded.leans gap) (above.lower nonneg high gap)

end RunModel.Hides
end EKEX
