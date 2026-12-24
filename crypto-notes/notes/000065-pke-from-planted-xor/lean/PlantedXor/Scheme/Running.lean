import PlantedXor.Scheme.Digits
import PlantedXor.Scheme.Secrets
import PlantedXor.Scheme.Security
import PlantedXor.Statements
import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Cryptography.Efficient
import Shared.Cryptography.Monotonic
import Shared.Cryptography.PublicKey.Notions
import Shared.LinearAlgebra.GrowthTactic

/-! # Running the scheme with fair coins -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

variable {J t r : ℕ → ℕ} {secret : ∀ n, Law (Str (J n))}

theorem scheme_efficient (hJ : PTime enc J) (hr : PTime enc r) (h : PSample enc secret) :
    Encryption.IsEfficient fun n => scheme n (r n) (secret n) := by
  refine ⟨samplable_iff.2 ?_, ppt_iff.2 ?_, efficient_iff.2 ?_⟩
  · simp only [scheme_gen, noisySum, noise]
    polytime [PSpace.matrix]
  · simp only [Function.uncurry, scheme_enc, noisySum, noise]
    polytime [PSpace.matrix]
  · simp only [Function.uncurry, scheme]
    polytime

theorem exists_runs (hJ : PTime enc J) (ht : PTime enc t) (hr : PTime enc r) (le : ∀ n, t n ≤ J n)
    (low : ∀ n > 0, (4 * t n + 2) * r n < n) : ∃ secret : ∀ n, Law (Str (J n)), Runs t r secret := by
  obtain ⟨secret, sampled, light, close⟩ := exists_secrets hJ ht PTime.self le
  exact ⟨secret, fun n => ⟨le n, close n⟩, scheme_efficient hJ hr sampled, fun n pos => scheme_correct (light n) (low n pos)⟩

/-- **The range is inhabited** by sizes that can be computed and that satisfy the condition of correctness. -/
theorem exists_sizes {δ γ : ℝ} (pos : 0 < γ) (small : γ < δ / 34) (lt : δ < 1) :
    ∃ J t r : ℕ → ℕ, PTime enc J ∧ PTime enc t ∧ PTime enc r ∧ ∀ᶠ n : ℕ in atTop,
      (InRange δ γ n (J n) (t n) (r n) ∧ (n : ℝ) ^ (γ / 4) ≤ t n) ∧ t n ≤ J n ∧ (4 * t n + 2) * r n < n := by
  obtain ⟨J, hJ, side⟩ := exists_ptime_between (a := δ / 34) (b := δ / 33) (by linarith) (by linarith)
  obtain ⟨t, ht, weight⟩ := exists_ptime_between (a := γ / 4) (b := γ / 2) (by linarith) (by linarith)
  obtain ⟨r, hr, rank⟩ := exists_ptime_between (a := 1 - γ) (b := 1 - 3 * γ / 4) (by linarith) (by linarith)
  refine ⟨J, t, r, hJ, ht, hr, ?_⟩
  have room : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (γ / 2) ≤ (n : ℝ) ^ (δ / 34) ∧
    (4 * (n : ℝ) ^ (γ / 2) + 2) * (n : ℝ) ^ (1 - 3 * γ / 4) < n := by growth
  filter_upwards [side, weight, rank, room] with n side weight rank room
  have low : (4 * t n + 2) * r n < n := by
    rify
    grw [weight.2, rank.2]
    exact room.2
  exact ⟨⟨⟨side, weight.2, rank.1, by nlinarith⟩, weight.1⟩, mod_cast weight.2.trans (room.1.trans side.1), low⟩

/-- The scheme runs at some sizes in the range. For the finitely many `n` that are too small, it uses no noise. -/
theorem exists_runs_inRange {δ γ : ℝ} (pos : 0 < γ) (small : γ < δ / 34) (lt : δ < 1) :
    ∃ (J t r : ℕ → ℕ) (secret : ∀ n, Law (Str (J n))), Runs t r secret ∧
      ∀ᶠ n : ℕ in atTop, InRange δ γ n (J n) (t n) (r n) ∧ (n : ℝ) ^ (γ / 4) ≤ t n := by
  obtain ⟨J, t, r, hJ, ht, hr, good⟩ := exists_sizes pos small lt
  obtain ⟨secret, runs⟩ := exists_runs (t := fun n => min (t n) (J n))
    (r := fun n => if (4 * min (t n) (J n) + 2) * r n < n then r n else 0) hJ (by ptime) (by ptime)
    (fun _ => min_le_right _ _) fun n pos => by split_ifs with low; exacts [low, pos]
  refine ⟨J, _, _, secret, runs, good.mono fun n ⟨range, le, low⟩ => ?_⟩
  simpa only [min_eq_left le, ite_eq_left low] using range

namespace Runs

theorem close_view (h : Runs t r secret) (n : ℕ) (μ : F2) : Close (1 / 2 ^ n + 1 / 2 ^ n)
    ((scheme n (r n) (secret n)).view fun _ => μ) ((scheme n (r n) (fixedWeight (J n) (t n))).view fun _ => μ) := by
  rw [scheme_view, scheme_view]
  exact Close.bind _ fun _ => (h.secrets n).2.bind_bind fun _ => Close.bind _ fun _ => (h.secrets n).2.bind_left _

/-- If keys and ciphertexts of the paper's scheme look uniform to circuits, the scheme that is run is secure. -/
theorem cpa (h : Runs t r secret) (uniform : ∀ μ,
    Indistinguishable (fun n => (scheme n (r n) (fixedWeight (J n) (t n))).view fun _ => μ) fun _ => unif _) :
    Polynomially fun n => (scheme n (r n) (secret n)).CPA := by
  have uniform (μ : F2) := (Indistinguishable.of_close (L := Polynomially)
    (Negligible.inv_two_pow.add .inv_two_pow).polynomially (.of_forall (h.close_view · μ))).trans (uniform μ)
  have hides : Polynomially fun n => (scheme n (r n) (secret n)).Hides := fun c =>
    eventually_all.2 fun μ => eventually_all.2 fun μ' => (uniform μ).trans (uniform μ').symm c
  exact hides.of_reduces (.linear (by monotonic) (by monotonic) (.const 2) (.const 1) (.const 2)
    (.of_forall fun _ _ _ _ hides => by exact_mod_cast hides.cpa))

/-- The same for algorithms. -/
theorem uniformly_hides (h : Runs t r secret) (uniform : ∀ μ,
    UniformlyIndistinguishable (fun n => (scheme n (r n) (fixedWeight (J n) (t n))).view fun _ => μ) fun _ => unif _) :
    UniformlyIndistinguishable (fun n => (scheme n (r n) (secret n)).view fun _ => 0)
      fun n => (scheme n (r n) (secret n)).view fun _ => 1 := by
  intro A hA
  have error := Negligible.inv_two_pow.add .inv_two_pow
  refine ((error.add (uniform 0 A hA)).add (error.add (uniform 1 A hA))).of_le (.of_forall fun n => ?_)
  have zero := (h.close_view n 0).bind_left (A n) (· = 1)
  have one := (h.close_view n 1).bind_left (A n) (· = 1)
  simp only [advantage, abs_abs]
  grind

/-- Its keys and ciphertexts look uniform to algorithms as well. -/
theorem uniformly_uniform (h : Runs t r secret) (μ : F2) (uniform :
    UniformlyIndistinguishable (fun n => (scheme n (r n) (fixedWeight (J n) (t n))).view fun _ => μ) fun _ => unif _) :
    UniformlyIndistinguishable (fun n => (scheme n (r n) (secret n)).view fun _ => μ) fun _ => unif _ := by
  intro A hA
  have error := Negligible.inv_two_pow.add .inv_two_pow
  refine (error.add (uniform A hA)).of_le (.of_forall fun n => ?_)
  have near := (h.close_view n μ).bind_left (A n) (· = 1)
  simp only [advantage, abs_abs]
  grind

end Runs
end PlantedXor
