import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.Indist

/-!
# A hard core with a fixed number of preimages

Steps 1 and 2 of Proposition 14.4. A weakly one-way function is very hard to invert on some set of images that is not
too small, and we may assume that all these images have about `2 ^ i` preimages. On that set the input is hard to guess
from the image, by a further factor `2 ^ i`, and the image has about `ℓ - i` bits of entropy.

The paper finds the hard core by the minimax theorem. Answers can be checked, so a greedy choice is enough: the hard
core is the set on which some large circuit fails.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

variable {K X Y : Type} {s e t ℓ : ℕ} {δ : ℝ}

/-- If an image has at least `n` preimages, finding the true input is `n` times harder than finding any preimage. -/
theorem mul_pr_finds_le [Fintype X] [Nonempty X] [DecidableEq Y] (f : X → Y) (A : Y → X) {G : Y → Prop} {n : ℕ}
    (many : ∀ x, G (f x) → n ≤ #{x' | f x' = f x}) :
    n * ((unif X).pr fun x => G (f x) ∧ A (f x) = x) ≤ (unif X).pr fun x => G (f x) ∧ f (A (f x)) = f x := by
  classical
  rw [pr_unif, pr_unif, ← mul_div_assoc, ← Nat.cast_mul]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  refine mul_card_image_le_card_of_maps_to (f := fun x => A (f x)) (by simp +contextual) n fun x hx => ?_
  obtain ⟨good, found⟩ := (mem_filter.1 hx).2
  exact (many x good).trans (card_le_card fun x' hx' => by simp [(mem_filter.1 hx').2, good, found])

variable [Bits K] [Bits Y] [Faithful Y] {f : K → Str ℓ → Y} {keys : Law K}

/-- Two inverters combine into one that succeeds whenever either does: check the answer of the first. -/
theorem exists_either_inverts (eval : HasCirc (fun z : K × Str ℓ => f z.1 z.2) e) {A B : K × Y → Str ℓ}
    (hA : HasCirc A s) (hB : HasCirc B t) :
    ∃ C : K × Y → Str ℓ, HasCirc C (t + (2 * s + e + 2 * len Y + 3 * ℓ)) ∧
      ∀ w, f w.1 (A w) = w.2 ∨ f w.1 (B w) = w.2 → f w.1 (C w) = w.2 := by
  classical
  have check := (eval.comp₂ (IsProj.hasCirc (s := 0) IsProj.id.fst) hA).eqTest (IsProj.hasCirc (s := 0) IsProj.id.snd)
  refine ⟨_, (check.ite hA hB).mono ?_, fun w h => ?_⟩
  · simp only [len_fun, Fintype.card_fin, len_F2]; omega
  · by_cases first : f w.1 (A w) = w.2
    · simp [first]
    · simpa [first] using h

/-- Trying all inputs inverts any function. -/
theorem one_le_of_oneWayFamily {ε : ℝ} (hard : OneWayFamily keys f t ε)
    (eval : HasCirc (fun z : K × Str ℓ => f z.1 z.2) e) (large : 2 ^ ℓ * (e + 2 * len Y + 3 * ℓ) ≤ t) : 1 ≤ ε := by
  have search (T : Finset (Str ℓ)) : ∃ A : K × Y → Str ℓ, HasCirc A (#T * (e + 2 * len Y + 3 * ℓ)) ∧
      ∀ k, ∀ σ ∈ T, f k (A (k, f k σ)) = f k σ := by
    induction T using Finset.induction_on with
    | empty => exact ⟨_, (IsProj.const 0).hasCirc, by simp⟩
    | insert σ T new ih =>
      obtain ⟨B, hB, inverts⟩ := ih
      obtain ⟨C, hC, either⟩ := exists_either_inverts (s := 0) eval (IsProj.const σ).hasCirc hB
      exact ⟨C, hC.mono (by rw [card_insert_of_notMem new]; linarith), fun k =>
        (forall_mem_insert _ _ _).2 ⟨either (k, _) (.inl rfl), fun σ h => either (k, _) (.inr (inverts k σ h))⟩⟩
  obtain ⟨A, hA, inverts⟩ := search univ
  simpa [inverts] using hard A (hA.mono (by simpa using large))

/-- **Step 1.** There is a set of images of probability `δ`, of which every circuit of size `s` inverts at most a part
of probability `1 / t`. Otherwise `t` such circuits, each working where the earlier ones fail, would invert
everything. -/
theorem exists_hardCore_images (hard : OneWayFamily keys f (t * (2 * s + e + 2 * len Y + 3 * ℓ)) (1 - δ))
    (eval : HasCirc (fun z : K × Str ℓ => f z.1 z.2) e) (ht : 0 < t) (hδ : 0 < δ) :
    let images := keys.bind fun k => law fun σ => (k, f k σ)
    ∃ H : K × Y → Prop, δ ≤ images.pr H ∧
      ∀ A : K × Y → Str ℓ, HasCirc A s → (images.pr fun w => H w ∧ f w.1 (A w) = w.2) ≤ 1 / t := by
  intro images
  by_contra! easy
  have greedy (j : ℕ) (hj : j ≤ t) : ∃ B : K × Y → Str ℓ, HasCirc B (j * (2 * s + e + 2 * len Y + 3 * ℓ)) ∧
      j / t ≤ images.pr fun w => f w.1 (B w) = w.2 := by
    induction j with
    | zero => exact ⟨_, (IsProj.const 0).hasCirc, by simpa only [Nat.cast_zero, zero_div] using images.pr_nonneg _⟩
    | succ j ih =>
      obtain ⟨B, hB, success⟩ := ih (by omega)
      have fails : (images.pr fun w => f w.1 (B w) = w.2) ≤ 1 - δ := hard B (hB.mono (by gcongr; omega))
      obtain ⟨A, hA, gain⟩ := easy (fun w => ¬f w.1 (B w) = w.2) (by rw [Law.pr_not]; linarith)
      obtain ⟨C, hC, either⟩ := exists_either_inverts eval hA hB
      refine ⟨C, by rwa [Nat.succ_mul], le_trans ?_ (images.pr_mono
        (E := fun w => (¬f w.1 (B w) = w.2 ∧ f w.1 (A w) = w.2) ∨ f w.1 (B w) = w.2)
        fun w h => either w (h.imp_left And.right))⟩
      rw [images.pr_or_of_disjoint fun _ => And.left, Nat.cast_succ, add_div]
      linarith
  obtain ⟨B, hB, success⟩ := greedy t le_rfl
  have := success.trans (hard B hB)
  rw [div_self (by positivity)] at this
  linarith

/-- **Step 2.** Condition on the hard core and on the most likely number of preimages, up to a factor of 2. Then the
input is hard to predict from the image, and the image is hard to guess from the key. -/
theorem exists_regular_core {D : ℝ} (hard : OneWayFamily keys f (t * (2 * s + e + 2 * len Y + 3 * ℓ)) (1 - (ℓ + 1) / D))
    (eval : HasCirc (fun z : K × Str ℓ => f z.1 z.2) e) (ht : 0 < t) (hD : 0 < D) :
    ∃ (μ : Law (K × Str ℓ)) (i : ℕ), Unpredictable (μ.map fun z => ((z.1, f z.1 z.2), z.2)) s (D * (1 / t / 2 ^ i)) ∧
      ∀ g : K → Y, (μ.pr fun z => g z.1 = f z.1 z.2) ≤ D * (2 ^ (i + 1) / 2 ^ ℓ) := by
  classical
  obtain ⟨H, dense, core⟩ := exists_hardCore_images hard eval ht (by positivity)
  let ν := keys.prod (unif (Str ℓ))
  let G (i : ℕ) (k : K) (y : Y) := H (k, y) ∧ Nat.log 2 #{σ | f k σ = y} = i
  obtain ⟨i, -, likely⟩ : ∃ i ∈ range (ℓ + 1), 1 / D ≤ ν.pr fun z => G i z.1 (f z.1 z.2) := by
    refine exists_le_of_sum_le nonempty_range_add_one (le_trans ?_ (ν.pr_exists_mem_le _ _))
    rw [sum_const, card_range, nsmul_eq_mul, mul_one_div, Nat.cast_succ]
    refine dense.trans (ν.pr_mono (E := fun z => H (z.1, f z.1 z.2)) fun z hz => ⟨_, mem_range.2 ?_, hz, rfl⟩)
    exact Nat.lt_succ_of_le ((Nat.log_mono_right (card_le_univ _)).trans (by simp [Nat.log_pow]))
  have conditioned (E : K × Str ℓ → Prop) {p : ℝ} (h : (ν.pr fun z => G i z.1 (f z.1 z.2) ∧ E z) ≤ p) :
      (ν.cond fun z => G i z.1 (f z.1 z.2)).pr E ≤ D * p := by
    rw [Law.pr_cond (lt_of_lt_of_le (by positivity) likely)]
    exact (div_le_div₀ ((ν.pr_nonneg _).trans h) h (by positivity) likely).trans_eq (by field_simp)
  refine ⟨ν.cond fun z => G i z.1 (f z.1 z.2), i,
    fun A hA => conditioned (fun z => A (z.1, f z.1 z.2) = z.2) ?_, fun g => conditioned _ ?_⟩
  · rw [le_div_iff₀' (by positivity), Law.pr_prod, ← Law.ex_const_mul]
    refine le_trans (keys.ex_mono fun k => ?_) (core A hA)
    have := mul_pr_finds_le (f k) (fun y => A (k, y)) (G := G i k) (n := 2 ^ i) fun σ h =>
      h.2 ▸ Nat.pow_log_le_self 2 (card_ne_zero_of_mem (a := σ) (by simp))
    push_cast at this
    exact this.trans (Law.pr_mono _ (E' := fun σ => H (k, f k σ) ∧ f k (A (k, f k σ)) = f k σ) fun _ h => ⟨h.1.1, h.2⟩)
  · rw [Law.pr_prod]
    refine keys.ex_le_const fun k => ?_
    by_cases good : G i k (g k)
    · refine (Law.pr_mono _ (E' := fun σ => f k σ = g k) fun _ h => h.2.symm).trans ?_
      rw [pr_unif, show (Fintype.card (Str ℓ) : ℝ) = 2 ^ ℓ by simp, ← good.2]
      gcongr
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le
    · rw [Law.pr_eq_zero _ fun σ h => good (by rw [show g k = f k σ from h.2]; exact h.1)]
      positivity

end LpnToLwe
