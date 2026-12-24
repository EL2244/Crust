import SumOfPermutations.Divergence.Timed
import SumOfPermutations.Divergence.Inequalities

/-!
# The ideal world given the transcript (Lemma 12.1)

Given `F`, the density of an answer with its time is a product with one factor for each input. So by Bayes' rule the
values of `F` stay independent. This file also says what it means that the next answer has small divergence, and reduces
that to a bound on the mean logarithm of a ratio of densities.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open Real (exp log)
variable {Γ : Graph} {π : Matching Γ}

/-! ## The answers that a new primitive query can have -/

theorem Matching.answer_forward_eq (π : Matching Γ) (x : Γ.X) : π.answer (.forward x) = π.entry x :=
  Matching.answer_eq_iff.2 ⟨rfl, rfl⟩

namespace View
variable {s : View Γ} {a : Ask Γ}

/-- The entries that answer the query and have an input outside the table. -/
def candidates (s : View Γ) (a : Ask Γ) : Finset (Entry Γ) := univ.filter fun e => e.Answers a ∧ e.input ∉ s.table.inputs

theorem mem_candidates {e : Entry Γ} : e ∈ s.candidates a ↔ e.Answers a ∧ e.input ∉ s.table.inputs := by simp [candidates]

theorem Fits.answer_mem_candidates (fits : s.Fits π) (new : ¬∃ old ∈ s.table, old.Answers a) : π.answer a ∈ s.candidates a := by
  obtain ⟨answers, entry⟩ := Matching.answer_eq_iff.1 (rfl : π.answer a = _)
  refine mem_candidates.2 ⟨answers, fun known => ?_⟩
  obtain ⟨old, mem, same⟩ := Table.mem_inputs.1 known
  exact new ⟨old, mem, by rwa [← fits.1 old mem, same, entry]⟩

theorem pr_answer_eq {e : Entry Γ} (answers : e.Answers a) : s.posterior.pr (·.answer a = e) = s.entryProb e :=
  Law.pr_congr _ fun _ => Matching.answer_eq_iff.trans (and_iff_right answers)

theorem Valid.entryProb_answer_pos (hs : s.Valid) (fits : s.Fits π) (a : Ask Γ) : 0 < s.entryProb (π.answer a) :=
  Law.pr_pos_iff.2 ⟨π, hs.mem_support.2 fits, (Matching.answer_eq_iff.1 rfl).2⟩

theorem Valid.ex_answer (hs : s.Valid) (new : ¬∃ old ∈ s.table, old.Answers a) (f : Entry Γ → ℝ) :
    (s.posterior.ex fun π => f (π.answer a)) = ∑ e ∈ s.candidates a, s.entryProb e * f e := by
  refine ((s.posterior.map (·.answer a)).ex_eq_sum_of_subset (s := s.candidates a) (fun e he => ?_) f).trans
    (sum_congr rfl fun e he => by rw [Law.mass_map, pr_answer_eq (mem_candidates.1 he).1])
  obtain ⟨π, hπ, rfl⟩ := Law.mem_support_map.1 he
  exact (hs.mem_support.1 hπ).answer_mem_candidates new

theorem Valid.sum_candidates (hs : s.Valid) (new : ¬∃ old ∈ s.table, old.Answers a) :
    ∑ e ∈ s.candidates a, s.entryProb e = 1 := by
  simpa using (hs.ex_answer new fun _ => 1).symm

end View

namespace Timed
variable {s : Timed Γ} {c : Query Γ}

/-! ## Bayes' rule -/

/-- The probability that the input `x` has not finished the race at the time `τ`. -/
def running (s : Timed Γ) (c : Query Γ) (τ : ℝ) (x : Γ.X) : ℝ := (s.beliefAt x).ex fun z => exp (-(τ * s.view.rate c z))

theorem running_pos (s : Timed Γ) (c : Query Γ) (τ : ℝ) (x : Γ.X) : 0 < s.running c τ x := Law.ex_pos _ fun _ => Real.exp_pos _

theorem beliefAt_known (fits : s.view.Fits π) {x : Γ.X} (known : x ∉ s.view.fresh) : s.beliefAt x = .pure (π.color x) :=
  Law.ext_mass fun z => by
    rw [beliefAt, ite_eq_right known, Law.mass_pure]
    exact fits.colorProb_eq known z

/-- All that is learned about an input that loses the race is that it is still running. -/
theorem beliefAt_after (fits : s.view.Fits π) (τ : ℝ) {x : Γ.X} (loses : x ≠ π.subject c) (z : Γ.Z) :
    (s.beliefAt x).mass z * exp (-(τ * s.view.rate c z)) = s.running c τ x * ((s.after c π τ).beliefAt x).mass z := by
  have stays : x ∈ (s.after c π τ).view.fresh ↔ x ∈ s.view.fresh := by simp [after, View.fresh_after, loses]
  by_cases fresh : x ∈ s.view.fresh
  · have total (f : Γ.Z → ℝ) : ∑ z, exp (f z) ≠ 0 := (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
    rw [running, beliefAt, beliefAt, ite_eq_left fresh, ite_eq_left (stays.2 fresh)]
    simp only [unseen, after, Law.mass_ofMass, Law.ex_ofMass, div_mul_eq_mul_div, ← Real.exp_add, ← sum_div, neg_add]
    rw [mul_div_cancel₀ _ (total _)]
  · rw [running, beliefAt_known fits fresh, beliefAt_known (s := s.after c π τ) (fits.after c) (mt stays.1 fresh),
      Law.ex_pure, Law.mass_pure]
    split_ifs with same <;> simp [same]

/-- **Lemma 12.1,** for one query. The set `losers` holds the other inputs that took part in the race. -/
theorem belief_after (fits : s.view.Fits π) (τ : ℝ) {losers : Finset Γ.X} (winner : π.subject c ∉ losers)
    (all : s.view.fresh.erase (π.subject c) ⊆ losers) (u : (Γ.X → Γ.Z) → ℝ) :
    (s.belief.ex fun F => (if F (π.subject c) = π.color (π.subject c) then 1 else 0) *
        (∏ x ∈ losers, exp (-(τ * s.view.rate c (F x)))) * u F) =
      (s.beliefAt (π.subject c)).mass (π.color (π.subject c)) * (∏ x ∈ losers, s.running c τ x) *
        (s.after c π τ).belief.ex u := by
  have known {x : Γ.X} (hx : x ∉ losers) : (s.after c π τ).beliefAt x = .pure (π.color x) :=
    beliefAt_known (s := s.after c π τ) (fits.after c) fun h => hx (all (s.view.fresh_after π c ▸ h))
  have split (f : Γ.X → ℝ) :
      ∏ x, f x = f (π.subject c) * (∏ x ∈ losers, f x) * ∏ x ∈ (insert (π.subject c) losers)ᶜ, f x := by
    rw [← prod_insert winner, prod_mul_prod_compl]
  rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  have lost := prod_congr rfl fun x (hx : x ∈ losers) => beliefAt_after fits τ (ne_of_mem_of_not_mem hx winner) (F x)
  have others : ∏ x ∈ (insert (π.subject c) losers)ᶜ, ((s.after c π τ).beliefAt x).mass (F x) =
      ∏ x ∈ (insert (π.subject c) losers)ᶜ, (s.beliefAt x).mass (F x) := prod_congr rfl fun x hx => by
    rw [mem_compl, mem_insert, not_or] at hx
    rw [known hx.2, beliefAt_known fits fun h => hx.2 (all (mem_erase.2 ⟨hx.1, h⟩))]
  rw [prod_mul_distrib, prod_mul_distrib] at lost
  rw [belief, belief, Law.mass_pi, Law.mass_pi, split, split, others, known winner, Law.mass_pure]
  by_cases agree : F (π.subject c) = π.color (π.subject c)
  · rw [ite_eq_left agree, ite_eq_left agree.symm, agree]
    linear_combination ((s.beliefAt (π.subject c)).mass (π.color (π.subject c)) * u F *
      ∏ x ∈ (insert (π.subject c) losers)ᶜ, (s.beliefAt x).mass (F x)) * lost
  · simp [agree, Ne.symm agree]

/-- A query with no race shows only the color of its input. -/
theorem belief_after_of_no_race (fits : s.view.Fits π) (τ : ℝ) (still : ∀ z, s.view.rate c z = 0) (u : (Γ.X → Γ.Z) → ℝ) :
    (s.belief.ex fun F => (if F (π.subject c) = π.color (π.subject c) then 1 else 0) * u F) =
      (s.beliefAt (π.subject c)).mass (π.color (π.subject c)) * (s.after c π τ).belief.ex u := by
  simpa only [running, still, mul_zero, neg_zero, Real.exp_zero, Law.ex_const, prod_const_one, mul_one] using
    belief_after fits τ (notMem_erase (π.subject c) s.view.fresh) (Subset.refl _) u

/-! ## The divergence of the next answer -/

/-- The next answer has divergence at most `k`, in the form of Donsker and Varadhan: `KL(real ‖ ideal) ≤ k` means that
`E_real ln u - k ≤ ln E_ideal u` for all positive `u`. The payoff may depend on `F`, so this includes Lemma 12.1. -/
def DivergesAtMost (s : Timed Γ) (c : Query Γ) (k : ℝ) : Prop :=
  ∀ payoff : (Γ.X → Γ.Z) → Answer Γ → ℝ, (∀ F r, 0 < payoff F r) →
    exp ((s.view.posterior.ex fun π => Γ.clock.ex fun τ => log ((s.after c π τ).belief.ex (payoff · (π.reply c)))) - k)
      ≤ s.belief.ex fun F => s.view.table.idealMean F (payoff F) c

theorem DivergesAtMost.mono {k k' : ℝ} (h : s.DivergesAtMost c k) (le : k ≤ k') : s.DivergesAtMost c k' :=
  fun payoff pos => (Real.exp_le_exp.2 (by linarith)).trans (h payoff pos)

/-- Suppose that, given `F`, the ideal answer and its time have at least a certain `density`, and that after averaging
over `F` this is `exp (-ℓ)` times the real density. Then the divergence is at most the real mean of `ℓ`. -/
theorem DivergesAtMost.of_density {ι : Type} [Fintype ι] (hs : s.view.Valid) (outcome : Matching Γ → ι) (answer : ι → Answer Γ)
    (reply : ∀ π, π.reply c = answer (outcome π)) (density : (Γ.X → Γ.Z) → ι → ℝ → ℝ) (ℓ : ι → ℝ → ℝ)
    (nonneg : ∀ F i τ, 0 ≤ density F i τ)
    (ideal : ∀ F u, (∀ r, 0 < u r) → ∑ i, Γ.clock.ex (density F i) * u (answer i) ≤ s.view.table.idealMean F u c)
    (bayes : ∀ π, s.view.Fits π → ∀ τ u, (s.belief.ex fun F => density F (outcome π) τ * u F) =
      s.view.posterior.pr (outcome · = outcome π) * exp (-ℓ (outcome π) τ) * (s.after c π τ).belief.ex u) :
    s.DivergesAtMost c (s.view.posterior.ex fun π => Γ.clock.ex (ℓ (outcome π))) := by
  intro payoff pos
  let p (i : ι) := s.view.posterior.pr (outcome · = i)
  let gain (i : ι) := Γ.clock.ex fun τ => s.belief.ex fun F => density F i τ * payoff F (answer i)
  rw [← Law.ex_sub]
  calc _ ≤ s.view.posterior.ex fun π => gain (outcome π) / p (outcome π) := by
        refine (Law.jensen_exp _ _).trans (Law.ex_mono_support _ fun π hπ => ?_)
        rw [← Law.ex_sub, ← Law.ex_div_const]
        refine (Law.jensen_exp _ _).trans_eq (Law.ex_congr _ fun τ => ?_)
        rw [bayes π (hs.mem_support.1 hπ), reply, sub_eq_neg_add, Real.exp_add, Real.exp_log (Law.ex_pos _ fun F => pos F _),
          mul_assoc, mul_div_cancel_left₀ _ (Law.pr_fiber_pos outcome hπ).ne']
    _ = ∑ i, p i * (gain i / p i) := (s.view.posterior.map outcome).ex_eq_sum_mass fun i => gain i / p i
    _ ≤ ∑ i, gain i := sum_le_sum fun i _ => by
        by_cases zero : p i = 0
        · rw [zero, zero_mul]
          exact Law.ex_nonneg _ _ fun τ => Law.ex_nonneg _ _ fun F => mul_nonneg (nonneg F i τ) (pos F _).le
        · exact (mul_div_cancel₀ _ zero).le
    _ = s.belief.ex fun F => ∑ i, Γ.clock.ex (density F i) * payoff F (answer i) := by
        simp only [gain, Law.ex_sum, Γ.clock.ex_comm s.belief, Law.ex_mul_const]
    _ ≤ _ := Law.ex_mono _ fun F => ideal F _ (pos F)

end Timed

end SumOfPermutations
