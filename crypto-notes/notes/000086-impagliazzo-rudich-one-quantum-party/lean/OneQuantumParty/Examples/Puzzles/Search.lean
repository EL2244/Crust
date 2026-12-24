import Shared.Quantum.Algorithms.Grover
import Shared.Quantum.Algorithms.Classical

/-!
# Alice's search

Alice is given the values at `n` of the `N` points. With about √(N / n) queries, Grover's algorithm finds one of these
points, and each of them equally often.
-/

noncomputable section
namespace OneQuantumParty.Puzzles
open Finset Function Real Shared.Quantum

/-- If a fraction `s = sin² θ` is marked, then at most 1 / √s rounds of Grover's algorithm succeed with probability at
least `1 - s`. -/
theorem exists_rounds {s : ℝ} {m : ℕ} (pos : 0 < s) (le_one : s ≤ 1) (enough : 1 ≤ (m : ℝ) ^ 2 * s) :
    ∃ (θ : ℝ) (r : ℕ), r ≤ m ∧ s = sin θ ^ 2 ∧ 1 - s ≤ sin ((2 * r + 1) * θ) ^ 2 := by
  obtain ⟨θ, hθ, acute, root⟩ : ∃ θ, 0 < θ ∧ θ ≤ π / 2 ∧ sin θ = √s :=
    ⟨arcsin √s, arcsin_pos.2 (sqrt_pos.2 pos), arcsin_le_pi_div_two _,
      sin_arcsin (by linarith [sqrt_nonneg s]) (sqrt_le_one.2 le_one)⟩
  have hs : s = sin θ ^ 2 := by rw [root, sq_sqrt pos.le]
  have below := (le_div_iff₀ (by positivity)).1 (Nat.floor_le (div_nonneg pi_pos.le (by positivity : 0 ≤ 4 * θ)))
  have above := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one (π / (4 * θ)))
  generalize ⌊π / (4 * θ)⌋₊ = r at below above
  refine ⟨θ, r, ?_, hs, ?_⟩
  · have reach : 1 ≤ m * θ := calc
      1 ≤ √((m : ℝ) ^ 2 * s) := one_le_sqrt.2 enough
      _ = m * sin θ := by rw [sqrt_mul (sq_nonneg _), sqrt_sq m.cast_nonneg, root]
      _ ≤ m * θ := mul_le_mul_of_nonneg_left (sin_le hθ.le) m.cast_nonneg
    exact_mod_cast le_of_mul_le_mul_right (by linarith [pi_le_four] : (r : ℝ) * θ ≤ m * θ) hθ
  · have near : cos θ ≤ sin ((2 * r + 1) * θ) := by
      rw [← cos_pi_div_two_sub, ← cos_abs (π / 2 - _)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith [sin_sq_add_cos_sq θ, pow_le_pow_left₀ (cos_nonneg_of_mem_Icc ⟨by linarith, acute⟩) near 2]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] {n m : ℕ} [NeZero n]

/-- A uniform point is one of `n` given points with probability n / N, and is then uniform among them. -/
theorem pr_mem_range {xs : Fin n → X} (distinct : Injective xs) (E : X → Prop) :
    ((unif X).pr fun x => (∃ i, xs i = x) ∧ E x) = n / Fintype.card X * (unif (Fin n)).pr fun i => E (xs i) := by
  classical
  have image : (univ.filter fun x => (∃ i, xs i = x) ∧ E x) = (univ.filter fun i => E (xs i)).image xs := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    grind
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [pr_unif, pr_unif, image, card_image_of_injective _ distinct, Fintype.card_fin]
  field_simp

variable [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Grover's search for a point whose value is good, when these points make up a known fraction `s`. It multiplies the
probability of each of them by the same factor. -/
theorem exists_grover {s : ℝ} (pos : 0 < s) (le_one : s ≤ 1) (enough : 1 ≤ (m : ℝ) ^ 2 * s) (good : Y → Prop) :
    ∃ found : (X → Y) → Law X, HasQueryAlgorithm (fun H : X → Y => standardOracle H) found (2 * m) ∧
      ∀ H, ((unif X).pr fun x => good (H x)) = s → ∃ factor, 1 - s ≤ factor * s ∧
        ∀ E : X → Prop, (∀ x, E x → good (H x)) → (found H).pr E = factor * (unif X).pr E := by
  classical
  obtain ⟨θ, r, rounds, angle, success⟩ := exists_rounds pos le_one enough
  have unitary (H : X → Y) := isUnitary_standardOracle H
  obtain ⟨guess, free, uniform⟩ := HasQueryAlgorithm.const (O := fun H : X → Y => standardOracle H) (q := 0) (unif X)
  have inverse := QueryImplements.standardOracle_inverse fun H : X → Y => H
  have check := QueryImplements.phaseOracle_of_value (fun H : X → Y => H) (fun x => x) fun _ y => decide (good y)
  obtain ⟨grover, queries, amplified⟩ := guess.exists_amplified unitary inverse check r
  refine ⟨_, (grover.hasQueryAlgorithm unitary).mono (by rw [queries, Nat.le_zero.1 free]; omega), fun H fraction => ?_⟩
  obtain ⟨a, factor, scaled⟩ := amplified H θ (by simpa only [uniform, decide_eq_true_eq, ← angle] using fraction)
  refine ⟨a ^ 2, success.trans_eq (by rw [← factor, mul_pow, angle]), fun E marked => ?_⟩
  rw [grover.pr_law, scaled E fun x hx => decide_eq_true (marked x hx), uniform]

/-- Given the values `ys` at distinct points, Alice outputs a nearly uniform one of the points, with its value. -/
theorem exists_search (few : n ≤ Fintype.card X) (enough : Fintype.card X ≤ m ^ 2 * n) (ys : Fin n → Y) :
    ∃ A : QueryAlgorithm (X × Y) (X × Y), A.queries ≤ 2 * m + 1 ∧
      ∀ (H : X → Y) (xs : Fin n → X), Injective H → Injective xs → (∀ i, H (xs i) = ys i) → ∀ E,
        |A.prob (standardOracle H) E - (unif (Fin n)).pr fun i => E (xs i, ys i)| ≤ n / Fintype.card X := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have pos : (0 : ℝ) < n / Fintype.card X := div_pos (Nat.cast_pos.2 (Nat.pos_of_neZero n)) hN
  obtain ⟨found, grover, finds⟩ := exists_grover (X := X) (m := m) pos ((div_le_one hN).2 (by exact_mod_cast few))
    (by rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]; exact_mod_cast enough) fun y => ∃ i, ys i = y
  -- One more query reads the value at the point that was found.
  obtain ⟨A, queries, output⟩ := grover.bind isUnitary_standardOracle fun x =>
    (HasQueryAlgorithm.read (fun H : X → Y => H) x).map (x, ·)
  refine ⟨A, queries, fun H xs injective distinct values => ?_⟩
  have marked (x : X) : (∃ i, ys i = H x) ↔ ∃ i, xs i = x := by simp only [← values, injective.eq_iff]
  obtain ⟨factor, success, scaled⟩ := finds H (by
    simpa only [marked, and_true, Law.pr_true, mul_one] using pr_mem_range distinct fun _ => True)
  have lower (E : X × Y → Prop) :
      ((unif (Fin n)).pr fun i => E (xs i, ys i)) - n / Fintype.card X ≤ A.prob (standardOracle H) E := calc
    _ ≤ (1 - n / Fintype.card X) * (unif (Fin n)).pr fun i => E (xs i, ys i) := by
      rw [sub_mul, one_mul]
      exact sub_le_sub_left (mul_le_of_le_one_right pos.le (Law.pr_le_one _ _)) _
    _ ≤ factor * (n / Fintype.card X) * (unif (Fin n)).pr fun i => E (xs i, ys i) :=
      mul_le_mul_of_nonneg_right success (Law.pr_nonneg _ _)
    _ = (found H).pr fun x => (∃ i, xs i = x) ∧ E (x, H x) := by
      rw [scaled _ fun x h => (marked x).2 h.1, pr_mem_range distinct, mul_assoc]
      simp only [values]
    _ ≤ (found H).pr fun x => E (x, H x) := Law.pr_mono _ fun _ => And.right
    _ = _ := (output H E).symm
  intro E
  have upper := lower (¬E ·)
  rw [A.prob_not (isUnitary_standardOracle H), Law.pr_not] at upper
  exact abs_le.2 ⟨by linarith only [lower E], by linarith only [upper]⟩

end OneQuantumParty.Puzzles
