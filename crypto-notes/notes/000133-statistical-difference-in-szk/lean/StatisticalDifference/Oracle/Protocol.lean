import StatisticalDifference.Oracle.Polarization
import Shared.Cryptography.ZeroKnowledge.Protocol

/-!
# The guessing game, with an oracle

The verifier picks two secret bits, sends a sample for each, and asks the prover to name them. The simulator supplies the right
answer itself. Both need the two distributions only in order to draw from them. The analysis of the game is the library's.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

variable {ι : Type} [Coded ι] {O : Oracle} {A : PromiseProblem ι}

section
variable {t : ℕ} {r m : ι → ℕ} {g : ∀ x, Str t → Str (r x) → Str (m x)} (hr : PTime enc r)
  (hg : OTime (ext enc fun x => Str (r x)) (fun p s => g p.1 s p.2) fun _ => O)
include hr hg

theorem isEfficientWith_guessingGame (hm : PTime enc m) : IsEfficientWith O fun x => guessingGame (g x) where
  sizes := computedWith_iff.2 (PTime.oTime (by dsimp only; ptime))
  ask := computedWith_iff.2 <|
    let code := ext enc fun x => Str (t + r x) × List (Str (m x) × Str t)
    have coins : PTime code fun p (i : Fin (r p.1)) => p.2.1 (Fin.natAdd t i) := by unfold code; ptime
    (hg.pull (e' := code) (fun p => ⟨p.1, fun i => p.2.1 (Fin.natAdd t i)⟩) (ptree_ext.node coins)).apply
      (fun p question => question fun i => p.2.1 (Fin.castAdd (r p.1) i)) (by unfold code; ptime)
  accepts := computedWith_iff.2 (PTime.oTime (e := ext enc fun x => Str (t + r x) × List (Str (m x) × Str t))
    (by dsimp only; ptime))

theorem samplableWith_simulator : SamplableWith O fun x => guessingGame.simulator (g x) :=
  have questions : OSample enc (fun x => law fun ρ => (ρ, fun s => g x s ρ)) fun _ => O :=
    (OSample.of_psample (.unif (.cube hr))).map_otime _ (PTime.var.oTime.pair hg)
  samplableWith_iff.2 <| (((OSample.of_psample (.unif (.cube (.const t)))).prod questions).map
    fun _ p => (Fin.append p.1 p.2.1, [(p.2.2 p.1, p.1)])).congr fun _ => law_prod _

end

/-- The question: two independent samples, from the distributions that the two bits of the secret `s` select. -/
def twoSamples {m : ℕ} (D : F2 → Law (Str m)) (s : Str 2) : Law (Str (m + m)) :=
  ((D (s 0)).prod (D (s 1))).map fun y => Fin.append y.1 y.2

/-- If the distance `d` is near 1, the question gives the secret away. If it is near 0, the question hardly depends on it. -/
theorem twoSamples_reveals_or_hides {n m : ℕ} {D : F2 → Law (Str m)} {F : F2 → Str n → Str m} {d : ℝ}
    (draws : ∀ b, D b = law (F b)) (distance : statDist (D 0) (D 1) = d) :
    (∃ guess : Str (m + m) → Str 2, ∀ s, (twoSamples D s).pr (guess · ≠ s) ≤ 2 * (1 - d)) ∧
      ∀ s, Close (d + d) (twoSamples D s) (twoSamples D fun _ => 1) := by
  -- The library says this of circuits of any size.
  obtain ⟨circuit, rfl⟩ := exists_circuits F
  let C : CircuitPair := ⟨n, m, circuit⟩
  obtain rfl : D = C.output := funext draws
  exact ⟨C.exists_guess_twoSamples ((sub_sub_cancel 1 d).trans_le distance.ge), C.close_twoSamples distance.le⟩

/-- A problem is in `SZK^O` if it comes down to a distance that is exponentially close to 1 or to 0. -/
theorem inSZKWith_of_polarized {d : ι → ℝ} (h : ODistance enc d fun _ => O)
    (far : ∀ x ∈ A.yes, 1 - 1 / 2 ^ (codeLength x + 5) ≤ d x) (near : ∀ x ∈ A.no, d x ≤ 1 / 2 ^ (codeLength x + 5)) :
    InSZKWith O A := by
  obtain ⟨m, D, hm, hD, distance⟩ := h
  have sample (i : Fin 2) := hD.pull (e' := ext enc fun _ : ι => Str 2) (fun p => ⟨p.1, p.2 i⟩)
    (ptree_ext.node (by ptime : PTime (ext enc fun _ : ι => Str 2) fun p => p.2 i))
  obtain ⟨r, g, hr, hg, question⟩ := (((sample 0).prod (sample 1)).map fun _ y => Fin.append y.1 y.2).common
    (f := fun x => twoSamples (D x)) (O := fun _ => O) (.const _)
  obtain ⟨n, F, -, -, draws⟩ := hD.common (f := D) (O := fun _ => O) (.const F2)
  have game (x : ι) := twoSamples_reveals_or_hides (draws x) (distance x)
  simp only [question] at game
  choose guess right using fun x => (game x).1
  replace right (x) (yes : x ∈ A.yes) (s) : (law (g x s)).pr (guess x · ≠ s) ≤ 2 * (1 / 2 ^ (codeLength x + 5)) := by
    linarith [right x s, far x yes]
  have small (n : ℕ) : (1 : ℝ) / 2 ^ (n + 5) ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) (by rw [pow_add]; linarith [one_le_pow₀ (n := n) (one_le_two (α := ℝ))])
  have negligible : Negligible fun n => 2 * (1 / 2 ^ (n + 5)) := Negligible.inv_two_pow.of_le (.of_forall fun n => by
    rw [abs_of_pos (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    linarith [pow_pos (two_pos (α := ℝ)) n])
  refine ⟨fun x => guessingGame (g x), fun x _ q => .pure (guess x q), _, _, isEfficientWith_guessingGame hr hg (hm.addNat hm),
    samplableWith_simulator hr hg, negligible, fun x yes => ?_, fun x no cheat => ?_,
    fun x yes => (guessingGame.zeroKnowledge (right x yes)).statDist_le⟩
  · exact le_trans (by linarith [small (codeLength x)]) (guessingGame.complete (right x yes))
  · exact (guessingGame.sound (game x).2 cheat).trans (by linarith [small (codeLength x), near x no])

end StatisticalDifference
