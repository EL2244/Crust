import RingLPN.Noise.Basic
import RingLPN.Ring.Distance

/-!
# Guess and verify

Eight samples are enough to tell the secret from every other element of the ring at once, because a random quasi-cyclic code
has large distance. So a solver can try all values of a short guess, even one that depends on the distinguisher or on the
secret, and keep the candidate that fits. This one argument replaces the verification steps of Proposition 6.1 and
Theorem 7.1, and it needs no fresh samples.
-/

noncomputable section
namespace RingLPN.Solver
open Complexity Filter Finset

variable {n m : ℕ} [NeZero n] {ι G : Type} [Finite ι] [Finite G] [Coded G]

/-- The samples with the numbers `φ i`. -/
def select (φ : ι → ℕ) (S : Samples n m) : ι → R n × R n := fun i => if h : φ i < m then S ⟨φ i, h⟩ else (0, 0)

theorem samples_map_select {φ : ι → ℕ} (inj : Function.Injective φ) (lt : ∀ i, φ i < m) (ψ : Law (R n)) (s : R n) :
    (samples m ψ s).map (select φ) = (sample ψ s).iid ι :=
  (Law.map_congr _ fun _ => funext fun i => dite_eq_left (lt i)).trans
    (Law.pi_map_comp (fun _ => sample ψ s) (e := fun i => (⟨φ i, lt i⟩ : Fin m)) fun _ _ h => inj (congrArg Fin.val h))

/-- The candidate `x` violates fewer than `n / 2` of the `8 n` equations. -/
def Fits (S : Samples n 8) (x : R n) : Prop := 2 * ∑ t, ((S t).1 * x + (S t).2).weight < n

instance (S : Samples n 8) (x : R n) : Decidable (Fits S x) := Nat.decLt ..

/-- Unique decoding: with few errors and no light codeword, only the secret fits. -/
theorem fits_iff {a e : Fin 8 → R n} (few : 2 * ∑ t, (e t).weight < n) (far : ¬ ∃ x : R n, x ≠ 0 ∧ ∑ t, (a t * x).weight < n)
    (s x : R n) : Fits (samplesOf a s e) x ↔ x = s := by
  refine ⟨fun fits => CharTwo.add_eq_zero.1 (by_contra fun ne => far ⟨x + s, ne, ?_⟩),
    fun h => by simpa [Fits, samplesOf, h]⟩
  have triangle : ∑ t, (a t * (x + s)).weight ≤ ∑ t, (a t * x + (a t * s + e t)).weight + ∑ t, (e t).weight := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun t _ => le_of_eq_of_le (by rw [← add_assoc, CharTwo.add_cancel_right, mul_add]) (R.weight_add_le _ _)
  change 2 * ∑ t, (a t * x + (a t * s + e t)).weight < n at fits
  omega

/-- With high probability, the secret is the only element that fits eight samples. -/
theorem pr_not_fits_iff_le : ∀ᶠ n : Nat.Primes in cofinite, ∀ (v : ℝ) (s : R n), 0 ≤ v → 4000 * v ≤ n.val →
    ((samples 8 (expectedWeight n v) s).pr fun S => ¬ ∀ x, Fits S x ↔ x = s) ≤ 1 / 100 := by
  filter_upwards [pr_light_codeword_le] with n light v s nonneg small
  have pos : (0 : ℝ) < n := cast_pos
  have heavy : (((expectedWeight n v).iid (Fin 8)).pr fun e => ¬ 2 * ∑ t, (e t).weight < n) ≤ 1 / 200 := calc
    _ ≤ ((expectedWeight n v).iid (Fin 8)).pr fun e => (n / 2 : ℝ) ≤ ∑ t, ((e t).weight : ℝ) :=
      Law.pr_mono _ fun e h => (div_le_iff₀' two_pos).2 (by exact_mod_cast not_lt.1 h)
    _ ≤ _ := Law.pr_ge_le _ (fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (half_pos pos)
    _ ≤ 1 / 200 := by
      rw [Law.ex_pi_sum _ _ fun _ (e : R n) => (e.weight : ℝ), ex_weight nonneg (by linarith), div_le_iff₀ (half_pos pos)]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
  rw [samples, iid_sample, Law.pr_bind]
  refine (Law.ex_le_add_pr _ (c := 1 / 200) (bad := fun e : Fin 8 → R n => ¬ 2 * ∑ t, (e t).weight < n) (by norm_num)
    (fun _ => Law.pr_le_one _ _) fun e few => ?_).trans (by linarith)
  exact ((unif (Fin 8 → R n)).pr_mono fun a h => by_contra fun far => h (fits_iff (not_not.1 few) far s)).trans light

/-- Make an attempt for every guess, and output the first candidate that fits the first eight samples. -/
def guessAndVerify (attempt : G → Law (List (R n))) (S : Samples n m) : Law (R n) :=
  (Law.pi attempt).map fun candidates =>
    (((allOf G).flatMap candidates).find? fun x => decide (Fits (select (fun t => t.val) S) x)).getD 0

/-- Guessing and verifying does as well as the best guess, unless the verification fails. -/
theorem le_pr_guessAndVerify (input : Law (Samples n m)) (attempt : Samples n m → G → Law (List (R n))) (s : R n) (g : G) :
    (input.bind fun S => attempt S g).pr (s ∈ ·) -
        ((input.map (select fun t : Fin 8 => t.val)).pr fun S => ¬ ∀ x, Fits S x ↔ x = s) ≤
      (input.bind fun S => guessAndVerify (attempt S) S).pr (· = s) := by
  classical
  rw [Law.pr_bind, Law.pr_bind, Law.pr_map, Law.pr_eq, ← Law.ex_sub]
  refine Law.ex_mono _ fun S => ?_
  by_cases only : ∀ x, Fits (select (fun t => t.val) S) x ↔ x = s
  · rw [ite_eq_right (not_not.2 only), sub_zero, ← Law.pr_pi_apply (attempt S) g, guessAndVerify, Law.pr_map]
    refine Law.pr_mono _ fun candidates mem => ?_
    cases found : ((allOf G).flatMap candidates).find? fun x => decide (Fits (select (fun t => t.val) S) x) with
    | none => simpa [only] using List.find?_eq_none.1 found s (List.mem_flatMap.2 ⟨g, mem_allOf g, mem⟩)
    | some x => simpa [only] using List.find?_some found
  · rw [ite_eq_left only]
    exact (sub_nonpos.2 (Law.pr_le_one _ _)).trans (Law.pr_nonneg _ _)

end RingLPN.Solver
