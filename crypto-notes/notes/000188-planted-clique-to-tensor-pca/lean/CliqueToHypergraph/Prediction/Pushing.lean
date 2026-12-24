import CliqueToHypergraph.Prediction.StoredScores
import CliqueToHypergraph.Circuits.Tactic

/-!
# Pushing the rows towards a given input

The predictor simulates the forgery in such a way that its input `y` is the vector of signs that is scored at the entry
`J`. It holds two versions of each row, which are reflections of each other, and chooses between them by Bayes' rule
given the sign `y u`. The choice hardly moves the means of the other entries, so stored scores serve for these.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

namespace Pushing

variable {U E : Type} [Fintype U] [Fintype E]

/-- Two versions of each row. -/
abbrev Versions (U E : Type) := U → (E → ℝ) × (E → ℝ)

variable (P : Versions U E) (J : E)

/-- All means lie in `[-1/2, 1/2]`. -/
def Moderate : Prop := ∀ u J, |(P u).1 J| ≤ 1 / 2 ∧ |(P u).2 J| ≤ 1 / 2

/-- The mean that the row `u` has for the entry `J`, if `c` chooses the versions. -/
def pick (c : U → Bool) (J : E) (u : U) : ℝ := (if c u then (P u).1 else (P u).2) J

/-- The same mean for a random choice. It would be 0 if the reflection were exact. -/
def prior (u : U) : ℝ := ((P u).1 J + (P u).2 J) / 2

/-- The law of a random choice, given that the signs at the entry `J` came out as `y`. -/
def push (y : U → Bool) : Law (U → Bool) :=
  signs fun u =>
    if y u then ((P u).1 J - (P u).2 J) / 2 / (1 + prior P J u) else ((P u).2 J - (P u).1 J) / 2 / (1 - prior P J u)

open Classical in
/-- A bound on the second moment of the likelihood ratio that makes up for the inexact reflection at the entry `J'`. -/
def defect (J' : E) : ℝ := ∏ u, (1 + 2 * ((P u).2 J' - if J' = J then -(P u).1 J' else (P u).1 J') ^ 2)

/-- **The predictor.** On the input `y` it pushes the rows, fills in the table and applies `f`. It weights the result
by a likelihood ratio, because its input is uniform and the signs at `J` are not quite. -/
def guess (K : ℕ) (keep : E → Prop) (f : (E → Bool) → ℝ) (points : StoredPoint E (K ^ 2) → U → Bool)
    (answers : StoredPoint E (K ^ 2) → Bool) (y : U → Bool) : ℝ :=
  acceptance K (fun _ => 0) (prior P J) y *
    (push P J y).ex fun c => (fillIn (K ^ 2) keep (pick P fun _ => true) (pick P c) points answers).ex f

omit [Fintype E] in
theorem one_le_defect (J' : E) : 1 ≤ defect P J J' :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)

variable {P}

omit [Fintype U] [Fintype E] in
theorem Moderate.pick (h : Moderate P) (c : U → Bool) (J : E) (u : U) : |pick P c J u| ≤ 1 / 2 := by
  unfold Pushing.pick
  split_ifs
  exacts [(h u J).1, (h u J).2]

omit [Fintype U] [Fintype E] in
theorem Moderate.prior (h : Moderate P) (J : E) (u : U) : |prior P J u| ≤ 1 / 2 := by
  obtain ⟨_, _⟩ := abs_le.1 (h u J).1
  obtain ⟨_, _⟩ := abs_le.1 (h u J).2
  unfold Pushing.prior
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [Fintype E] in
/-- **Bayes' rule.** Instead of choosing the versions and then the signs, we may draw the signs first. -/
theorem bayes (h : Moderate P) (φ g : (U → Bool) → ℝ) :
    ((signs fun _ => 0).ex fun c => (signs (pick P c J)).ex φ * g c)
      = (signs (prior P J)).ex fun y => (push P J y).ex g * φ y := by
  classical
  have joint (c y : U → Bool) : (signs fun _ : U => 0).mass c * (signs (pick P c J)).mass y
      = (signs (prior P J)).mass y * (push P J y).mass c := by
    have plus (u : U) : 0 < 1 + prior P J u := by linarith [(abs_le.1 (h.prior J u)).1]
    have minus (u : U) : 0 < 1 - prior P J u := by linarith [(abs_le.1 (h.prior J u)).2]
    rw [push, mass_signs_eq_prod (by simp), mass_signs_eq_prod fun u => (h.pick c J u).trans (by norm_num),
      mass_signs_eq_prod fun u => (h.prior J u).trans (by norm_num), mass_signs_eq_prod, ← prod_mul_distrib,
      ← prod_mul_distrib]
    · refine prod_congr rfl fun u _ => ?_
      have := (plus u).ne'
      have := (minus u).ne'
      unfold pick
      cases c u <;> cases y u <;>
        simp only [sgn_true, sgn_false, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, ← sub_eq_add_neg] <;>
        field_simp <;> unfold prior <;> ring
    · intro u
      obtain ⟨_, _⟩ := abs_le.1 (h u J).1
      obtain ⟨_, _⟩ := abs_le.1 (h u J).2
      obtain ⟨_, _⟩ := abs_le.1 (h.prior J u)
      split_ifs <;> rw [abs_div] <;> refine div_le_one_of_le₀ (abs_le_abs ?_ ?_) (abs_nonneg _) <;> linarith
  simp only [Law.ex_eq_sum_mass, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun c _ => by linear_combination φ y * g c * joint c y

/-- If the score at `J` correlates with a function `f` of the other entries, then it correlates with the predictor. -/
theorem le_corr_guess (h : Moderate P) {K : ℕ} (hK : 0 < K) {keep : E → Prop} (hJ : ¬ keep J)
    {φ : (U → Bool) → ℝ} (hφ : ∀ y, |φ y| ≤ 1) {f : (E → Bool) → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    ((signs fun _ => 0).ex fun c => (signs (pick P c J)).ex φ * (scoredAt φ keep (pick P c)).ex f)
      ≤ K * corr (fun y => (storedPoints (K ^ 2) (pick P fun _ => true)).ex fun points =>
            (signs fun k => φ (points k)).ex fun answers => guess P J K keep f points answers y) φ
        + defect P J J / (4 * K) + ∑ J', 2 * defect P J J' / (K ^ 2 : ℕ) := by
  let filled (c : U → Bool) : ℝ := (storedPoints (K ^ 2) (pick P fun _ => true)).ex fun points =>
    (signs fun k => φ (points k)).ex fun answers =>
      (fillIn (K ^ 2) keep (pick P fun _ => true) (pick P c) points answers).ex f
  have bounded (c) : |filled c| ≤ 1 :=
    Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ hf
  -- The stored scores serve for the other entries, whichever versions are chosen.
  have stored : |((signs fun _ => 0).ex fun c => (signs (pick P c J)).ex φ * filled c)
      - (signs fun _ => 0).ex fun c => (signs (pick P c J)).ex φ * (scoredAt φ keep (pick P c)).ex f|
      ≤ ∑ J', 2 * defect P J J' / (K ^ 2 : ℕ) := by
    refine Law.abs_ex_sub_le_const _ fun c => ?_
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Law.abs_ex_le_const _ hφ)).trans <|
      abs_ex_fillIn_sub_le (pow_pos hK 2) keep (h.pick _) (h.pick c) (one_le_defect P J) (fun J' hJ' => ?_) hφ hf
    refine prod_le_prod₀ (fun _ _ => by positivity) fun u _ => ?_
    rw [ite_eq_right (by rintro rfl; exact hJ hJ'), pick, pick]
    cases c u <;> simp [sq_nonneg]
  -- The weight makes up for the input being uniform.
  have weighted := abs_ex_acceptance_sub_le hK (m := fun _ => 0) (by simp) (h.prior J) (L := defect P J J)
    (f := fun y => (push P J y).ex filled * φ y)
    (fun y => by rw [abs_mul]; exact mul_le_one₀ (Law.abs_ex_le_const _ bounded) (abs_nonneg _) (hφ y))
    (prod_le_prod₀ (fun _ _ => by positivity) fun u _ => by
      rw [ite_eq_left rfl, prior]; linarith [sq_nonneg ((P u).1 J + (P u).2 J)])
  have mean (y : U → Bool) : ((storedPoints (K ^ 2) (pick P fun _ => true)).ex fun points =>
      (signs fun k => φ (points k)).ex fun answers => guess P J K keep f points answers y)
      = acceptance K (fun _ => 0) (prior P J) y * (push P J y).ex filled := by
    simp only [guess, Law.ex_const_mul, Law.ex_comm _ (push P J y), filled]
  rw [bayes J h] at stored
  simp only [corr, mean, mul_assoc, ← signs_zero]
  linarith [(abs_le.1 stored).1, (abs_le.1 weighted).1]

private theorem tossable_ite {X : Type} [Bits X] {s : ℕ} {f : X → ℝ} (p : Prop) {_ : Decidable p} (h : Tossable s f) :
    Tossable s fun x => if p then f x else 0 := by
  split_ifs
  exacts [h, ⟨by simp, (RandomCirc.const _).mono s.zero_le⟩]

/-- The predictor is a small circuit. -/
theorem tossable_guess : ∃ k : ℕ, ∀ (U E : Type) [Fintype U] [Fintype E] (K Z : ℕ),
    2 ≤ Z → K ≤ Z → Fintype.card E ≤ Z → Fintype.card U ≤ Z → ∀ P : Versions U E, Moderate P →
    ∀ J keep f points, Tossable Z f → Tossable (Z ^ k) (Function.uncurry (guess P J K keep f points)) := by
  apply Exists.intro
  intro U E _ _ K Z hZ hK hE hU P h J keep f points hf
  have input : Tossable _ fun y => acceptance K (fun _ => 0) (prior P J) y :=
    tossable_cutoff K fun u b =>
      div_pos (one_add_mul_sgn_pos (h.prior J u) b) (one_add_mul_sgn_pos (a := 0) (by simp) b)
  have vote (J' : E) (y : U → Bool) :
      Tossable _ fun c => acceptance (K ^ 2) (pick P (fun _ => true) J') (pick P c J') y :=
    tossable_cutoff (K ^ 2) fun u b => div_pos (one_add_mul_sgn_pos (h.pick (fun _ => b) J' u) (y u))
      (one_add_mul_sgn_pos (h.pick (fun _ => true) J' u) (y u))
  unfold Function.uncurry guess push fillIn tally
  easy [input.call, (tossable_ite _ (((vote _ _).call _).mul _)).toss, hf.call]

end Pushing

end CliqueToHypergraph
