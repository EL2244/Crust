import Shared.LinearAlgebra.Estimates
import Shared.Probability.Divergence.KullbackLeibler
import Shared.Probability.Entropy.Shearer
import Shared.Probability.Part

/-!
# A small sample cannot tell that its table is a bad one (Lemma 6.4)

A solver that succeeds on average might always fail on certain tables. If it is shown only a small random part of the
table, this cannot happen for more than an exponentially small fraction of the tables.

The paper bounds that fraction. We bound an exponential moment, which gives the chance that all trials fail in one step.
-/

noncomputable section
namespace AverageThreeSum
open Real

variable {Ω E V : Type} {ν : Law Ω} {f : Ω → (E → V) → ℝ} {m : ℕ}

/-- For `ω` drawn from `ν`, the test `f ω` has values in `[0, 1]` and reads any given entry of a table with probability
at most `1 / m`. -/
structure ReadsRarely (ν : Law Ω) (f : Ω → (E → V) → ℝ) (m : ℕ) : Prop where
  nonneg : ∀ ω W, 0 ≤ f ω W
  le_one : ∀ ω W, f ω W ≤ 1
  reads : ∃ reads : Ω → Set E, (∀ e, m * ν.pr (e ∈ reads ·) ≤ 1) ∧ ∀ ω, DependsOn (f ω) (reads ω)

variable [Finite E] [Finite V] [Nonempty V]

/-- To lower the mean of a test, a distribution has to be far from uniform on the entries that the test reads. -/
private theorem deficit_le_klDiv (μ : Law (E → V)) (S : Finset E) {g : (E → V) → ℝ} (nonneg : ∀ W, 0 ≤ g W)
    (le_one : ∀ W, g W ≤ 1) (depends : DependsOn g S) :
    (unif (E → V)).ex g / 2 - μ.ex g ≤ klDiv (μ.map fun W (e : S) => W e) (Law.pi fun _ : S => unif V) := by
  classical
  obtain ⟨part, same⟩ : ∃ part : (S → V) → ℝ, ∀ W : E → V, part (fun e => W e) = g W :=
    (dependsOn_iff_exists_comp.1 depends).imp fun _ same => congrFun same.symm
  have moment : ((Law.pi fun _ : S => unif V).ex fun x => exp (-part x)) ≤ exp (-((unif (E → V)).ex g / 2)) := by
    rw [← unif_pi, ← ex_unif_comp (law_restrict (Subtype.val_injective (p := (· ∈ S))))]
    simp only [same]
    refine (Law.ex_mono _ fun W => exp_neg_le_one_sub_half (nonneg W) (le_one W)).trans ?_
    rw [Law.ex_sub, Law.ex_const, Law.ex_div_const]
    linarith [add_one_le_exp (-((unif (E → V)).ex g / 2))]
  have := ex_le_klDiv_add (μ := μ.map fun W (e : S) => W e) (fun _ _ => by simp) moment
  simp only [Law.ex_map, same, Law.ex_neg] at this
  linarith

/-- By Shearer's inequality, it has to be `m` times as far from uniform on the whole table. -/
private theorem ReadsRarely.deficit_le (h : ReadsRarely ν f m) (μ : Law (E → V)) :
    m * ((ν.ex fun ω => (unif (E → V)).ex (f ω)) / 2 - μ.ex fun W => ν.ex (f · W)) ≤ klDiv μ (unif (E → V)) := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨reads, rare, depends⟩ := h.reads
  rcases m.eq_zero_or_pos with rfl | pos
  · simpa using klDiv_nonneg (μ := μ) (ν := unif (E → V)) fun _ _ => by simp
  replace pos : (0 : ℝ) < m := Nat.cast_pos.2 pos
  have shearer := μ.shearer_klDiv (p := 1 / m) (fun _ => unif V) (fun _ _ => by simp) ν
    (fun ω => (reads ω).toFinset) fun e => (le_div_iff₀' pos).2 (by simpa using rare e)
  have all := (ν.ex_mono fun ω => deficit_le_klDiv μ (reads ω).toFinset (h.nonneg ω) (h.le_one ω)
    (by simpa using depends ω)).trans shearer
  rwa [Law.ex_sub, Law.ex_div_const, ν.ex_comm μ, ← unif_pi, one_div_mul_eq_div, le_div_iff₀' pos] at all

/-- **Lemma 6.4.** Almost every table gets a constant share of the average success. -/
theorem ReadsRarely.ex_exp_le (h : ReadsRarely ν f m) :
    ((unif (E → V)).ex fun W => exp (-(m * ν.ex (f · W)))) ≤
      exp (-(m * (ν.ex fun ω => (unif (E → V)).ex (f ω)) / 2)) := by
  have pos : 0 < (unif (E → V)).ex fun W => exp (-(m * ν.ex (f · W))) := Law.ex_pos _ fun _ => exp_pos _
  generalize total : ((unif (E → V)).ex fun W => exp (-(m * ν.ex (f · W)))) = Z at pos
  -- Weight the tables by how bad they are.
  obtain ⟨μ, far⟩ : ∃ μ : Law (E → V), klDiv μ (unif (E → V)) = μ.ex fun W => -(m * ν.ex (f · W)) - log Z := by
    refine ⟨(unif (E → V)).tilt (fun W => exp (-(m * ν.ex (f · W))) / Z) (fun _ => by positivity)
      (by rw [Law.ex_div_const, total, div_self pos.ne']), ?_⟩
    simp only [klDiv_tilt, Law.ex_tilt, log_div (exp_pos _).ne' pos.ne', log_exp]
  have := h.deficit_le μ
  rw [far, Law.ex_sub, Law.ex_neg, Law.ex_const_mul, Law.ex_const] at this
  rw [← log_le_iff_le_exp pos]
  linarith

/-- If one trial succeeds at least `m / t` times as often as the test, then `t` trials on the same uniform table rarely
all fail. -/
theorem ReadsRarely.all_fail_le (h : ReadsRarely ν f m) {chance : (E → V) → ℝ} {t : ℕ} {a : ℝ}
    (le_one : ∀ W, chance W ≤ 1) (enough : ∀ W, m * ν.ex (f · W) ≤ t * chance W)
    (mean : a ≤ m * ν.ex fun ω => (unif (E → V)).ex (f ω)) :
    ((unif (E → V)).ex fun W => (1 - chance W) ^ t) ≤ exp (-(a / 2)) :=
  calc _ ≤ (unif (E → V)).ex fun W => exp (-(m * ν.ex (f · W))) :=
        Law.ex_mono _ fun W => (one_sub_pow_le_exp_neg_mul (le_one W) t).trans (exp_le_exp.2 (neg_le_neg (enough W)))
    _ ≤ _ := h.ex_exp_le.trans (exp_le_exp.2 (by linarith))

end AverageThreeSum
