import QuantumLubyRackoff.Attacks.Queries
import QuantumLubyRackoff.Attacks.Agreement
import Shared.Probability.Fourier.Binary

/-! # Simon's algorithm

One run computes `g` on the uniform superposition and applies the Hadamard transform to the input. If `s` is a period of `g`,
the branches `x` and `x + s` interfere, and the outcome is orthogonal to `s`. -/

noncomputable section
namespace QuantumLubyRackoff.Simon
open Matrix Finset Shared.Quantum Cube
variable {Z : Type} [Fintype Z] [DecidableEq Z] {d : ℕ}

/-- The state at the end of one run. -/
def run (g : Word d → Z) : Ket (Word d × Z) := fun (z, y) => (coeffAt (fun x => if g x = y then 1 else 0) z : ℝ)

theorem sum_coeffAt_mul (g g' : Word d → Z) (s : Word d) :
    ∑ p : Word d × Z, coeffAt (fun x => if g x = p.2 then 1 else 0) p.1 * coeffAt (fun x => if g' x = p.2 then 1 else 0) p.1 *
      bitSign (p.1 ⬝ᵥ s) = (unif (Word d)).pr fun x => g x = g' (x + s) := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine (sum_congr rfl fun y _ =>
    (ex_mul_comp_add (fun x => if g x = y then 1 else 0) (fun x => if g' x = y then 1 else 0) s).symm).trans ?_
  rw [← Law.ex_sum, Law.pr_eq]
  exact Law.ex_congr _ fun x => by simp

theorem braket_run (g g' : Word d → Z) : braket (run g) (run g') = ((unif (Word d)).pr fun x => g x = g' x : ℝ) := by
  have := sum_coeffAt_mul g g' 0
  simp only [dotProduct_zero, bitSign_zero, mul_one, add_zero] at this
  simp [← this, braket_def, run]

/-- The outcome is orthogonal to `s` as far as `s` is a period, and otherwise the equation is a coin toss. -/
theorem outcomeProb_run (g : Word d → Z) (s : Word d) : outcomeProb (run g) (·.1 ⬝ᵥ s = 0) = (1 + agreement g s) / 2 := by
  have total : agreement g 0 = 1 := by simp [agreement]
  rw [← total, agreement, agreement, ← sum_coeffAt_mul, ← sum_coeffAt_mul, ← sum_add_distrib, sum_div, outcomeProb_eq]
  refine sum_congr rfl fun ⟨z, y⟩ _ => ?_
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (z ⬝ᵥ s) with h | h <;> simp [h, run, bitSign_zero, bitSign_one, sq]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] {q : ℕ}
  {g : (X → Y) → Word d → Z}

/-- The branches of the superposition share their queries. -/
theorem prepares_run (h : ∀ x, Computes q (g · x)) : Prepares q fun O => run (g O) := by
  have weight (x : Word d) : uniformKet (Word d) x * star (uniformKet (Word d) x) = ((Fintype.card (Word d) : ℝ)⁻¹ : ℝ) := by
    rw [← norm_uniformKet_sq x]
    simp [Complex.mul_conj']
  refine Converts.of_parts (fun x => Converts.smul (h x) fun _ => uniformKet (Word d) x) (fun _ _ => ?_) fun O O' => ?_
  all_goals simp only [braket_smul_left, braket_smul_right, ← mul_assoc, weight]
  · simp
  · rw [braket_run, Law.pr_eq, ex_unif, div_eq_inv_mul, ← mul_sum]
    simp [ket_apply, eq_comm (a := g O' _) (b := g O _)]

/-- **Simon's test.** Make `m` runs, and accept if some `s ≠ 0` is orthogonal to all the outcomes. This is the probability
that `g` passes. -/
def passes (m : ℕ) (g : Word d → Z) : ℝ := outcomeProb (copies m (run g)) fun z => ∃ s ≠ 0, ∀ i, (z i).1 ⬝ᵥ s = 0

theorem exists_test [Nonempty X] [Nonempty Z] (h : ∀ x, Computes q (g · x)) (m : ℕ) :
    ∃ A : Attacker X Y, A.queries = m * q ∧ ∀ O, A.acceptance (standardOracle O) = passes m (g O) :=
  ((prepares_run h).copies m).exists_attacker _

theorem outcomeProb_copies_run (m : ℕ) (g : Word d → Z) (s : Word d) :
    outcomeProb (copies m (run g)) (fun z => ∀ i, (z i).1 ⬝ᵥ s = 0) = ((1 + agreement g s) / 2) ^ m :=
  (outcomeProb_copies m (run g) (·.1 ⬝ᵥ s = 0)).trans (by rw [outcomeProb_run])

theorem HasPeriod.passes {g : Word d → Z} (h : HasPeriod g) (m : ℕ) : 1 ≤ passes m g := by
  obtain ⟨s, nonzero, period⟩ := h
  exact le_trans (by simp [outcomeProb_copies_run, agreement, period _]) (outcomeProb_mono _ fun z hz => ⟨s, nonzero, hz⟩)

theorem passes_le (m : ℕ) (g : Word d → Z) : passes m g ≤ ∑ s with s ≠ 0, ((1 + agreement g s) / 2) ^ m := by
  classical
  simp only [passes, ← outcomeProb_copies_run, outcomeProb_eq]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  split_ifs with found
  · obtain ⟨s, nonzero, hs⟩ := found
    exact le_trans (by rw [ite_eq_left hs]) (single_le_sum (fun _ _ => by positivity) (mem_filter.2 ⟨mem_univ s, nonzero⟩))
  · positivity

end QuantumLubyRackoff.Simon
