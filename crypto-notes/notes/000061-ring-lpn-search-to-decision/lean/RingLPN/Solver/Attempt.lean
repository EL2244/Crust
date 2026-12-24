import RingLPN.Solver.Grid
import RingLPN.Solver.Verify
import RingLPN.Statements

/-!
# From an attempt to a reduction

The two solvers of the paper are described as *attempts*. An attempt works in ideal conditions: its samples have errors from
`P_μ`, the distinguisher expects a whole number of such parts, and it is told `μ` and a short guess. It lists some candidates
for the secret. This file turns any such attempt into the reduction that `SearchToDecision` asks for, by trying all guesses
and all levels of a grid, and verifying the candidates.
-/

noncomputable section
namespace RingLPN
open Complexity Cryptography Filter Solver

/-- For each `p = (n, ℓ)`, an experiment that is given the level `μ`, a guess, the distinguisher and a table of samples,
and that lists candidates for the secret. -/
def Attempt (Guess Index : Nat.Primes × ℕ → Type) : Type :=
  ∀ p : Nat.Primes × ℕ, ℝ → Guess p → Distinguisher p.1 p.2 → (Index p → R p.1 × R p.1) → Law (List (R p.1))

variable {Guess Index : Nat.Primes × ℕ → Type} [∀ p, Coded (Guess p)] [∀ p, Fintype (Guess p)] [∀ p, Coded (Index p)]
  [∀ p, Fintype (Index p)]

/-- The attempt takes polynomial time, if the distinguisher and a draw from `P_μ` do. -/
def Attempt.Implementable (A : Attempt Guess Index) : Prop :=
  ∀ ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃Q : α → Type⦄ [∀ a, Coded (Q a)] ⦃O : ∀ a, Q a → Law F2⦄ ⦃p : α → Nat.Primes × ℕ⦄ ⦃μ : α → ℝ⦄
    ⦃g : ∀ a, Guess (p a)⦄ ⦃D : ∀ a, Distinguisher (p a).1 (p a).2⦄ ⦃S : ∀ a, Index (p a) → R (p a).1 × R (p a).1⦄,
    PTime e p → PLevel e μ (fun a => (p a).1.val) → PTime e g →
    OApprox (ext e fun a => Samples (p a).1 (p a).2) (fun q => D q.1 q.2) (fun q => O q.1) → PTime e S →
      OApprox e (fun a => A (p a) (μ a) (g a) (D a) (S a)) O

/-- If the distinguisher works for `parts n` errors from `P_μ`, then for some guess the attempt lists the secret with
probability at least `4 / 5`. The bounds have a little slack, which the grid uses up. -/
def Attempt.Succeeds (A : Attempt Guess Index) (c : ℕ) (least most : ℕ → ℝ) (parts : ℕ → ℕ) : Prop :=
  ∀ᶠ n : Nat.Primes in cofinite, ∀ (ℓ : ℕ) (μ : ℝ) (D : Distinguisher n ℓ),
    1 ≤ ℓ → least n ≤ parts n * μ → parts n * μ ≤ 3 * most n →
    ℓ / (2 * (n : ℝ) ^ c) ≤ decisionAdvantage D (poisson n (parts n * μ)) →
    ∀ s : R n, ∃ g, 4 / 5 ≤ (((sample (poisson n μ) s).iid (Index (n, ℓ))).bind (A (n, ℓ) μ g D)).pr (s ∈ ·)

/-- The reduction. For every two levels of the grid and every guess, add errors of the second level to the samples and make
the attempt at the first. Output a candidate that fits. -/
def Attempt.solver (A : Attempt Guess Index) (p : Nat.Primes × ℕ) (M : ℕ) (number : Index p → ℕ) (D : Distinguisher p.1 p.2)
    {m : ℕ} (S : Samples p.1 m) : Law (R p.1) :=
  guessAndVerify (S := S) fun x : Fin (4 * p.1.val * M + 1) × Fin (4 * p.1.val * M + 1) × Guess p =>
    ((poisson p.1 (x.2.1.val * mesh p.1 M)).iid (Index p)).bind fun y =>
      A p (x.1.val * mesh p.1 M) x.2.2 D (addErrors (select number S) y)

variable {A : Attempt Guess Index}

theorem Attempt.Implementable.solver (hA : A.Implementable) (guesses : Listed enc Guess) (indices : Listed enc Index)
    {M m : Nat.Primes × ℕ → ℕ} {number : ∀ p, Index p → ℕ} (hM : PTime enc M) (hm : PTime enc m)
    (hnumber : PTime enc number) :
    RingLPN.Implementable (X := fun p => Samples p.1 (m p)) fun p D S => A.solver p (M p) (number p) D S := by
  intro α e Q _ O p D S hp hD hS
  have guesses := guesses.pull p hp
  have indices := indices.pull p hp
  have hM := hM.pull p hp
  have hm := hm.pull p hp
  have hnumber := hnumber.pull p hp
  unfold Attempt.Implementable at hA
  unfold Attempt.solver guessAndVerify Fits select addErrors mesh
  ptime

/-- **An attempt gives a reduction.** -/
theorem searchToDecision_of_attempt {c : ℕ} {least most loss : ℕ → ℝ} {count : ℕ → ℕ → ℕ} {parts : ℕ → ℕ}
    (succeeds : A.Succeeds c least most parts) (implementable : A.Implementable)
    (guesses : Listed enc Guess) (indices : Listed enc Index) (counted : PTime enc fun p : Nat.Primes × ℕ => count p.1 p.2)
    (enough : ∀ᶠ n : Nat.Primes in cofinite, ∀ ℓ, ℓ ≤ n.val ^ c → 8 ≤ count n ℓ ∧ Fintype.card (Index (n, ℓ)) ≤ count n ℓ)
    (sizes : ∀ᶠ n : ℕ in atTop, 1 ≤ parts n ∧ parts n ≤ n ∧ 1 ≤ least n ∧ 4000 * most n ≤ n)
    (room : ∀ᶠ n in atTop, parts n ≤ loss n) : SearchToDecision c least most loss count := by
  obtain ⟨φ, hφ, -⟩ := indices.exists_equivFin
  obtain ⟨W, efficient, close⟩ := (implementable.solver guesses indices (number := fun p i => (φ p i).val)
    (M := fun p => 100 * count p.1 p.2 + p.1.val * (2 * p.1.val ^ c)) (by ptime) counted (by ptime)).exists_program
      (by ptime) (ε := 1 / 100) (by norm_num)
  refine ⟨W, efficient, ?_⟩
  filter_upwards [succeeds, enough, sizes.primes, room.primes, pr_not_fits_iff_le]
    with n succeeds enough ⟨K1, Kn, one, small⟩ room verifies
  intro ℓ w v D hℓ hleast hmost nonneg hv advantage s
  have power : (0 : ℝ) < (n : ℝ) ^ c := pow_pos cast_pos c
  have K1' : (1 : ℝ) ≤ parts n := by exact_mod_cast K1
  have gap : parts n * v ≤ w := (mul_le_mul_of_nonneg_right room nonneg).trans ((le_div_iff₀' (by linarith)).1 hv)
  obtain ⟨eight, card⟩ :=
    enough ℓ (by exact_mod_cast (div_le_one power).1 (advantage.trans (decisionAdvantage_le_one ..)))
  set M := 100 * count n ℓ + n * (2 * n ^ c) with hM
  have fine : parts n * (2 * n ^ c) ≤ M := (Nat.mul_le_mul_right _ Kn).trans (Nat.le_add_left ..)
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  -- Move to the grid. The distinguisher keeps half of its advantage.
  obtain ⟨u, u', above, below, decision, search⟩ := exists_levels (n := n) K1
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos two_pos (Nat.pow_pos n.2.pos))).trans fine) (one.trans hleast) (by linarith)
    nonneg gap
  have slight : ℓ * (parts n / M : ℝ) ≤ ℓ * (1 / (2 * (n : ℝ) ^ c)) := mul_le_mul_of_nonneg_left
    ((div_le_div_iff₀ M0 (by positivity)).2 (by rw [one_mul]; exact_mod_cast fine)) (Nat.cast_nonneg ℓ)
  have halves : ℓ / (n : ℝ) ^ c = ℓ * (1 / (2 * (n : ℝ) ^ c)) + ℓ / (2 * (n : ℝ) ^ c) := by field_simp; ring
  obtain ⟨g, ideal⟩ := succeeds ℓ _ D hℓ (hleast.trans above) (by linarith)
    (by linarith [decisionAdvantage_le_add decision D]) s
  -- Three errors of 1 / 100 remain: in the samples, in the verification, and in sampling from fair coins.
  have sampled := ((((close_sample search s).iid (Index (n, ℓ))).mono (δ := 1 / 100) (by
    rw [mul_one_div, div_le_div_iff₀ M0 (by norm_num)]
    exact_mod_cast (by omega))).bind_left (A (n, ℓ) (u.val * mesh n M) g D)).symm.pr_le (s ∈ ·)
  have verified := verifies v s nonneg (by linarith [le_mul_of_one_le_left nonneg K1'])
  have tossed := (Close.bind (samples (count n ℓ) (expectedWeight n v) s) (close (n, ℓ) D)).symm.pr_le (· = s)
  rw [iid_sample_conv, ← samples_map_select (φ := fun i => (φ (n, ℓ) i).val)
    (Fin.val_injective.comp (φ _).injective) (fun i => (φ _ i).2.trans_le card) (expectedWeight n v)] at sampled
  rw [samples, ← samples_map_select Fin.val_injective fun t : Fin 8 => t.2.trans_le eight] at verified
  refine le_of_add_le_add_right (le_trans (le_trans ?_ (le_pr_guessAndVerify _ _ s (u, u', g))) tossed)
  exact le_trans (by norm_num) (sub_le_sub (sub_le_iff_le_add.2 (ideal.trans sampled)) verified)

end RingLPN
