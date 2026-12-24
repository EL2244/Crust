import Shared.Complexity.Bits.Basic
import WorstCaseCodes.Decoder

/-!
# Wrong guesses do no harm

Every guess differs from the noisy codeword by a codeword. If the error is lighter than half the minimum distance, it is the
lightest such word. So the decoder succeeds as soon as one of its attempts does.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset

variable {n : ℕ} {ι : Type} [Finite ι] [Coded ι] {C : BinaryCode n} {d : ℝ} {c : Str n}

/-- All possible guesses lie in the coset of `x`. -/
def InCoset (C : BinaryCode n) (x : Str n) (guess : Law (Str n)) : Prop := ∀ y ∈ guess.support, x + y ∈ C

theorem InCoset.bind {Ω : Type} {x : Str n} (ρ : Law Ω) {guess : Ω → Law (Str n)} (each : ∀ a, InCoset C x (guess a)) :
    InCoset C x (ρ.bind guess) := fun y hy =>
  let ⟨a, _, ha⟩ := Law.mem_support_bind.1 hy
  each a y ha

protected theorem InCoset.lightest {x : Str n} {attempts : ι → Law (Str n)} (each : ∀ t, InCoset C x (attempts t)) :
    InCoset C x (lightest x attempts) := fun _ hy => by
  simp only [lightest, Law.mem_support_map, Law.mem_support_pi] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  have all : ∀ z ∈ x :: (allOf ι).map y, x + z ∈ C :=
    List.forall_mem_cons.2 ⟨by simp [LinearBits.add_self], List.forall_mem_map.2 fun t _ => each t _ (hy t)⟩
  exact all _ List.minOn_mem

/-- The lightest guess is wrong only if all the attempts are. -/
theorem pr_lightest_ne_le (distance : C.DistanceAtLeast d) (hc : c ∈ C) {e : Str n} (light : 2 * hammingNorm e < d)
    {attempts : ι → Law (Str n)} (each : ∀ t, InCoset C (c + e) (attempts t)) (S : Finset ι) :
    (lightest (c + e) attempts).pr (· ≠ e) ≤ ∏ t ∈ S, (attempts t).pr (· ≠ e) := by
  rw [← Law.pr_pi_forall_mem attempts S fun _ => (· ≠ e), lightest, Law.pr_map]
  refine Law.pr_mono_support _ fun y hy wrong t _ found => ?_
  set best := ((c + e) :: (allOf ι).map y).minOn hammingNorm (List.cons_ne_nil _ _)
  have coset : c + e + best ∈ C := InCoset.lightest each _ (Law.mem_support_map.2 ⟨y, hy, rfl⟩)
  have least : hammingNorm best ≤ hammingNorm e :=
    List.apply_minOn_le_of_mem (List.mem_cons_of_mem _ (List.mem_map.2 ⟨t, mem_allOf t, found⟩))
  have far := distance (e + best) (by simpa only [add_assoc, LinearBits.add_add_cancel_left] using C.add_mem hc coset)
    (mt LinearBits.add_eq_zero.1 wrong.symm)
  have near : hammingNorm (e + best) ≤ 2 * hammingNorm e := by linarith [hammingNorm_add_le e best]
  exact (far.trans (by exact_mod_cast near)).not_gt light

/-- On a random error, the lightest guess is as good as any one attempt, unless the error is heavy. -/
theorem ex_lightest_ne_le (distance : C.DistanceAtLeast d) (hc : c ∈ C) (errors : Law (Str n)) {bound : ℝ}
    (room : 2 * bound < d) {attempts : Str n → ι → Law (Str n)} (each : ∀ x t, InCoset C x (attempts x t)) (t : ι) :
    (errors.ex fun e => (lightest (c + e) (attempts (c + e))).pr (· ≠ e)) ≤
      (errors.ex fun e => (attempts (c + e) t).pr (· ≠ e)) + errors.pr fun e => bound < hammingNorm e := by
  rw [errors.pr_eq, ← Law.ex_add]
  refine errors.ex_mono fun e => ?_
  split_ifs with heavy
  · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
  · simpa using pr_lightest_ne_le distance hc (by linarith) (each (c + e)) {t}

end WorstCaseCodes
