import RefutingSat.Dense.Walks.Isolation
import RefutingSat.Dense.Walks.Rigidity
import RefutingSat.Dense.Walks.Forgetting

/-!
# Walks that hide a coin (Lemma 10.10)

The walk for a variable `p` tosses a coin, absorbs `p` if it shows 1, and then makes many moves. Its checks are the
given equations and the added ones, the latter read through a walk. If the added equations isolate a solution, then
these checks detect every assignment that is not nearly zero. Rigidity and forgetting then show that for most `p` the
endpoints hide the coin.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Finset

variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] (H : System V I) (Λ : ℕ) (R : Law (Equation V))

/-- A given equation, or an added one that is read through a walk. -/
def checks : Law (Equation V) := mix (given H) (R.bind (shorten H))

/-- The moves of a walk. -/
def moves : Law (Equation V) := upTo (Λ ^ 10) (lazy (move Λ (checks H R)))

/-- The beginning of a walk for `p` whose coin shows `σ`. -/
def opening (p : V) (σ : F2) : Law (Equation V) := if σ = 0 then nothing else around (splitter Λ) (Law.pure ([p], 0))

/-- **The walk for the variable `p`.** -/
def walk (p : V) : Law (Walk V I) :=
  (unif F2).bind fun σ => ((add (opening Λ p σ) (moves H Λ R)).bind (compress H)).map fun c => (c.1, c.2, σ)

variable {H Λ R} {x : V → F2}

theorem pr_residue_opening (x : V → F2) (p : V) (σ : F2) (μ : Law (Equation V)) :
    (add (opening Λ p σ) μ).pr (residue x · ≠ σ * x p) = wrong x μ := by
  have cancel : ∀ u p w y : F2, u + (p + 0) + u + w + (0 + y) ≠ 1 * p ↔ w + y ≠ 0 := by decide
  rcases F2.eq_zero_or_one σ with rfl | rfl
  · rw [opening, ite_eq_left rfl, nothing_add, zero_mul, wrong]
  · rw [opening, ite_eq_right one_ne_zero]
    simp only [add, around, Law.map_pure, Law.bind_pure_comp, Law.pr_bind, Law.ex_map, Law.pr_map, residue,
      total_append, total_reverse, total_cons, total_nil, cancel, Law.ex_const, wrong]

/-- A walk is wrong only if it uses a wrong equation or a wrong step. -/
theorem Reversible.walk_wrong (h : Reversible H) (x : V → F2) (p : V) :
    ((walk H Λ R p).pr fun w => w.2.1 ≠ ∑ i, x (w.1 i) + w.2.2 * x p) ≤
      H.stepError x p + (wrong x (moves H Λ R) + load (H.stepError x) (moves H Λ R) +
        2 * load (H.stepError x) (splitter Λ)) := by
  have move : ∀ y s b : F2, y ≠ s + b ↔ s + y ≠ b := by decide
  rw [walk, Law.pr_bind]
  refine Law.ex_le_const _ fun σ => ?_
  have first : load (H.stepError x) (opening Λ p σ) ≤ H.stepError x p + 2 * load (H.stepError x) (splitter Λ) := by
    unfold opening
    split_ifs
    · linarith [load_nothing (g := H.stepError x), stepError_nonneg H x p,
        load_nonneg (splitter Λ) (stepError_nonneg H x)]
    · rw [load_around, show load (H.stepError x) (Law.pure ([p], 0)) = H.stepError x p + 0 from rfl]
      linarith
  have := h.bind_compress_wrong x (add (opening Λ p σ) (moves H Λ R)) (σ * x p)
  rw [pr_residue_opening, load_add] at this
  rw [Law.pr_map, Law.pr_congr _ fun _ => move _ _ _]
  linarith

/-- A guess at the coin scores half the difference between the two kinds of walk. -/
theorem ex_guess (p : V) (guess : (I ⊕ I → V) → ℝ) :
    ((walk H Λ R p).ex fun w => guess w.1 * bitSign w.2.2) = (score H (moves H Λ R) (fun S T => guess (Sum.elim S T)) -
      score H (add (opening Λ p 1) (moves H Λ R)) fun S T => guess (Sum.elim S T)) / 2 := by
  have eq (μ : Law (Equation V)) :
      ((μ.bind (compress H)).ex fun c => guess c.1) = score H μ fun S T => guess (Sum.elim S T) :=
    μ.ex_comm (unif (I → V)) fun e S => (run H e.1 S).ex fun T => guess (Sum.elim S T)
  rw [walk, Law.ex_bind, ex_unif_F2, show opening Λ p 0 = nothing from ite_eq_left rfl, nothing_add]
  simp only [Law.ex_map, Law.ex_mul_const, eq, bitSign_zero, bitSign_one]
  ring

namespace Isolates
variable (isolated : Isolates H Λ R x) (quasi : H.Quasirandom Λ) (large : Large Λ)
include isolated quasi large

/-- Once a solution is isolated, the checks detect every assignment that is not nearly zero. -/
theorem areChecks : AreChecks Λ (checks H R) where
  short e mem := by
    obtain ⟨_ | _, -, mem⟩ := Law.mem_support_bind.1 mem <;> obtain ⟨_, -, mem⟩ := Law.mem_support_bind.1 mem <;>
      obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 mem
    · exact le_trans (by simp) large
    · simpa [two_mul] using quasi.few_slots
  spread g M nonneg le := by
    obtain ⟨a⟩ := ‹Nonempty V›
    have mean := (unif V).ex_nonneg g nonneg
    have slack := mul_nonneg (large.tiny_pos 40).le ((nonneg a).trans (le a))
    rw [checks, load_mix]
    linarith [load_given quasi large nonneg le, load_shorten_le quasi nonneg R,
      mul_le_mul_of_nonneg_right large.cast mean, mul_le_mul_of_nonneg_right large.cast slack]
  detects z := by
    rcases le_total ((checks H R).pr (total z ·.1 ≠ 0)) (tiny Λ 4) with passes | fails
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (pow_pos large.pos 4).le (Law.pr_nonneg _ _))
      rw [checks, pr_mix] at passes
      have := (given H).pr_nonneg (total z ·.1 ≠ 0)
      have := (R.bind (shorten H)).pr_nonneg (total z ·.1 ≠ 0)
      have := large.gap 3 4
      exact isolated.unique z (by rw [Near, homogeneous_error]; linarith) (by rw [ex_reading]; linarith)
    · linarith [mul_le_mul_of_nonneg_left fails (pow_pos large.pos 4).le, large.pow_mul_tiny 4 0 4, tiny_zero Λ,
        large.tiny_pos 3, show weight z ≤ 1 from Law.pr_le_one _ _]

theorem steps : (unif V).ex (H.stepError x) ≤ 2 * tiny Λ 26 :=
  (quasi.absorbs x).trans (large.mul_le 26 (k := 27)
    (by linarith [isolated.error, tolerance_eq Λ, large.gap 27 40, large.tiny_pos 40]))

/-- **Lemma 10.10(a).** A walk has about `Λ ^ 20` steps, which is too few to meet an error. -/
theorem walk_correct (p : V) :
    ((walk H Λ R p).pr fun w => w.2.1 ≠ ∑ i, x (w.1 i) + w.2.2 * x p) ≤ H.stepError x p + tiny Λ 2 := by
  have h : Reversible H := quasi.reversible
  have nonneg := stepError_nonneg H x
  have steps := isolated.steps quasi large
  have many := large.pow_mul_le 10 16 steps
  have split : load (H.stepError x) (splitter Λ) ≤ tiny Λ 16 := by
    refine (load_upTo _ nonneg _).trans ?_
    rw [lazy, load_mix, load_nothing, Nat.cast_pow,
      show load (H.stepError x) letter = (unif V).ex (H.stepError x) from (unif V).ex_congr fun _ => add_zero _]
    linarith
  have one_load : load (H.stepError x) (lazy (move Λ (checks H R))) ≤ 3 * tiny Λ 16 := by
    have test := load_linearityTest (R := Λ ^ 10 + 1) nonneg
    push_cast at test
    simp only [lazy, move, checks, load_mix, load_nothing, load_around]
    linarith [load_given quasi large nonneg (stepError_le_one H x), load_shorten_le quasi nonneg R,
      large.mul_le 25 steps, large.gap 16 25, large.gap 16 26, large.gap 16 40, large.tiny_pos 16]
  have one_wrong : wrong x (lazy (move Λ (checks H R))) ≤ 1 * tiny Λ 16 := by
    simp only [lazy, move, checks, wrong_mix, wrong_nothing, wrong_around, wrong_linearityTest, wrong_given]
    linarith [h.wrong_shorten x R, isolated.error, isolated.solves, isolated.special, large.gap 16 22, large.gap 16 27,
      large.tiny_pos 16]
  have all := add_le_add (wrong_upTo (lazy (move Λ (checks H R))) x (Λ ^ 10))
    (load_upTo (lazy (move Λ (checks H R))) nonneg (Λ ^ 10))
  rw [← moves, Nat.cast_pow] at all
  linarith [h.walk_wrong (Λ := Λ) (R := R) x p, large.pow_mul_le 10 6 one_load, large.pow_mul_le 10 6 one_wrong,
    large.gap 2 6, large.gap 2 16, large.tiny_pos 2]

/-- **Lemma 10.10(b).** For most variables, the endpoints hide the coin. -/
theorem walk_hides : ∃ leak : V → ℝ, (∀ p, 0 ≤ leak p) ∧ (unif V).ex leak ≤ 61 * tiny Λ 3 ∧
    ∀ p (guess : (I ⊕ I → V) → ℝ), (∀ e, |guess e| ≤ 1) →
      ((walk H Λ R p).ex fun w => guess w.1 * bitSign w.2.2) ≤ 1 / 8 + 4 * leak p := by
  have h : Reversible H := quasi.reversible
  obtain ⟨F, unit, invariant, forgets⟩ := h.exists_invariant_functions (move Λ (checks H R)) quasi.few_states (Λ ^ 10)
  refine ⟨fun p => F.ex (energy H (opening Λ p 1)), fun p => F.ex_nonneg _ fun f => h.energy_nonneg f _, ?_,
    fun p guess le => ?_⟩
  · have mean (f) : ((unif V).ex fun p => energy H (opening Λ p 1) f) = energy H (around (splitter Λ) letter) f := by
      simp only [opening, ite_eq_right (one_ne_zero (α := F2)), energy, around, letter, Law.ex_bind, Law.ex_map, Law.ex_pure]
      exact Law.ex_comm _ _ _
    have rigid := F.ex_mono (h.rigidity large quasi.few_states (isolated.areChecks quasi large))
    replace invariant : F.ex (energy H (move Λ (checks H R))) ≤ 2 * tiny Λ 9 := by
      have := large.pos
      have : (Λ : ℝ) ^ 10 * tiny Λ 9 = Λ := by rw [tiny]; field_simp
      refine invariant.trans ((div_le_iff₀ (by positivity)).2 ?_)
      rw [Nat.cast_pow]
      linarith [large.tiny_pos 9]
    rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, unit] at rigid
    rw [Law.ex_comm, F.ex_congr mean]
    linarith [large.pow_mul_le 6 3 invariant]
  · rw [ex_guess, moves]
    linarith [forgets (opening Λ p 1) (fun S T => guess (Sum.elim S T)) fun _ _ => le _]

/-- By Markov's inequality, nearly all variables have walks that are correct and hide their coin. -/
theorem hasReliableWalks : H.HasReliableWalks Λ (walk H Λ R) := by
  obtain ⟨leak, nonneg, mean, hides⟩ := isolated.walk_hides quasi large
  refine ⟨x, show _ ≤ tiny Λ 2 by linarith [isolated.error, large.gap 2 27, large.tiny_pos 27], ?_⟩
  calc _ ≤ (unif V).pr (tiny Λ 2 < H.stepError x ·) + (unif V).pr (1 / 32 < leak ·) := ?_
    _ ≤ tiny Λ 2 := by
      linarith [large.markov _ (stepError_nonneg H x) 2 24 (isolated.steps quasi large), large.gap 2 24, large.gap 2 3,
        large.tiny_pos 2, (unif V).pr_gt_le nonneg (c := 1 / 32) (by norm_num)]
  refine Law.pr_le_add _ fun p unreliable => by_contra fun good => ?_
  rw [not_or, not_lt, not_lt] at good
  refine unreliable ⟨?_, fun guess le => by linarith [hides p guess le, good.2], fun i => Law.ext' fun g => ?_⟩
  · rw [show 1 / (Λ : ℝ) = tiny Λ 1 by simp [tiny]]
    linarith [isolated.walk_correct quasi large p, good.1, large.gap 1 2, large.tiny_pos 2]
  · simp only [walk, Law.ex_map, Law.ex_bind, Reversible.ex_endpoint quasi.reversible, Law.ex_const]

end Isolates

end RefutingSat.Dense.Walks
