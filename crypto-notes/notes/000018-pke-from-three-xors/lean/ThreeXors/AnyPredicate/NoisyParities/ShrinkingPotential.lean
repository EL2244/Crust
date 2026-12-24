import ThreeXors.Background.Library
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import Foundations.Circuit.OnBits
import Foundations.Prob.Characters
import Foundations.Prob.Pairwise

/-! # A random step that concentrates a distribution

The potential of a distribution on words is the sum of the square roots of all its probabilities but the largest. It
bounds the probability of missing the most likely word. A step multiplies each of those probabilities by 1 + g or 1 - g,
and the most likely word makes up the difference. On average over the step and its opposite, the distribution stays the
same, but the potential is multiplied by at most 1 - g²/16 (`wkMove.potential_shrinks`).

We keep track of denominators, so that every distribution can be sampled exactly from finitely many coins.

This belongs to step 2 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Classical

section
variable {W : Type} [Fintype W]

/-- Every value of p is an integer when multiplied by M. -/
def wkInt (M : ℕ) (p : W → ℝ) : Prop := ∀ c, ∃ n : ℤ, p c * M = n

/-- p is a probability distribution on W with common denominator M. -/
def wkIn (M : ℕ) (p : W → ℝ) : Prop := (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1 ∧ wkInt M p

/-- A sum of values with denominator M has denominator M. -/
theorem wkInt.sum {M : ℕ} {p : W → ℝ} (h : wkInt M p) (s : Finset W) : ∃ n : ℤ, (∑ c ∈ s, p c) * M = n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert c s hc ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := h c
    exact ⟨m + n, by rw [Finset.sum_insert hc, add_mul, hn, hm]; push_cast; rfl⟩

/-- A multiple of a common denominator is one too. -/
theorem wkIn.mul {M : ℕ} {p : W → ℝ} (h : wkIn M p) (k : ℕ) : wkIn (M * k) p := ⟨h.1, h.2.1, fun c => by
  obtain ⟨n, hn⟩ := h.2.2 c
  exact ⟨n * k, by push_cast; rw [← mul_assoc, hn]⟩⟩

/-- Counts that add up to N are the sizes of the fibers of a map on N coins. -/
theorem exists_map_with_fiber_sizes {N : ℕ} [NeZero N] (n : W → ℕ) (h : ∑ c, n c = N) :
    ∃ f : Fin N → W, ∀ c, ((unif (Fin N)).pr fun θ => f θ = c) = n c / N := by
  have cd : Fintype.card (Σ c, Fin (n c)) = N := by rw [Fintype.card_sigma, ← h]; simp
  have e : Fin N ≃ Σ c, Fin (n c) := Fintype.equivOfCardEq (by rw [cd, Fintype.card_fin])
  have : Nonempty (Σ c, Fin (n c)) := ⟨e 0⟩
  refine ⟨fun θ => (e θ).1, fun c => ?_⟩
  have l := congrArg (fun μ => μ.pr (· = c)) (law_equiv e Sigma.fst)
  refine l.trans ?_
  show ((unif (Σ c, Fin (n c))).pr fun σ => σ.1 = c) = _
  have : (univ.filter fun σ : Σ c, Fin (n c) => σ.1 = c) = univ.image (Sigma.mk c) := by
    ext ⟨c', i⟩
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro rfl; exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩; exact (congrArg Sigma.fst hj).symm
  rw [pr_unif, cd, this, card_image_of_injective _ sigma_mk_injective, card_univ, Fintype.card_fin]

/-- A coin with N values samples every distribution with denominator N exactly. -/
theorem exists_exact_sampler [Nonempty W] (N : ℕ) [NeZero N] :
    ∃ dr : (W → ℝ) → Fin N → W, ∀ p, wkIn N p → ∀ c, ((unif (Fin N)).pr fun θ => dr p θ = c) = p c := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have one (p : W → ℝ) : ∃ f : Fin N → W, wkIn N p → ∀ c, ((unif (Fin N)).pr fun θ => f θ = c) = p c := by
    by_cases h : wkIn N p
    swap
    · exact ⟨fun _ => Classical.arbitrary W, fun h' => absurd h' h⟩
    have nat (c : W) : ∃ n : ℕ, p c * N = n := by
      obtain ⟨n, hn⟩ := h.2.2 c
      have : (0 : ℝ) ≤ n := hn ▸ mul_nonneg (h.1 c) N0.le
      have n0 : 0 ≤ n := by exact_mod_cast this
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le n0
      exact ⟨m, by rw [hn]; simp⟩
    choose n hn using nat
    have s : ((∑ c, n c : ℕ) : ℝ) = N := by
      rw [Nat.cast_sum, ← Finset.sum_congr rfl fun c _ => hn c, ← Finset.sum_mul, h.2.1, one_mul]
    obtain ⟨f, hf⟩ := exists_map_with_fiber_sizes (N := N) n (by exact_mod_cast s)
    exact ⟨f, fun _ c => by rw [hf, ← hn, mul_div_assoc, div_self N0.ne', mul_one]⟩
  choose dr hd using one
  exact ⟨dr, hd⟩

/-- Numbers between 0 and m can be given signs so that their sum lies between -m and m. The signs are chosen
greedily. -/
theorem exists_balanced_signs (p : W → ℝ) (m : ℝ) (m0 : 0 ≤ m) (h0 : ∀ c, 0 ≤ p c) (hm : ∀ c, p c ≤ m) (s : Finset W) :
    ∃ f : W → ℝ, (∀ c, f c = p c ∨ f c = -p c) ∧ -m ≤ ∑ c ∈ s, f c ∧ ∑ c ∈ s, f c ≤ m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p, fun _ => .inl rfl, by rw [Finset.sum_empty]; linarith, by rw [Finset.sum_empty]; linarith⟩
  | insert c s hc ih =>
    obtain ⟨f, h1, h2, h3⟩ := ih
    have a := h0 c
    have b := hm c
    -- It is enough to find a sign for the new number that keeps the sum in range.
    have key (x : ℝ) (hx : x = p c ∨ x = -p c) (l : -m ≤ x + ∑ c ∈ s, f c) (u : x + ∑ c ∈ s, f c ≤ m) :
        ∃ f : W → ℝ, (∀ c, f c = p c ∨ f c = -p c) ∧ -m ≤ ∑ c ∈ insert c s, f c ∧ ∑ c ∈ insert c s, f c ≤ m := by
      have e : ∑ c' ∈ insert c s, (if c' = c then x else f c') = x + ∑ c ∈ s, f c := by
        rw [Finset.sum_insert hc, ite_eq_left rfl]
        exact congrArg _ (Finset.sum_congr rfl fun c' hc' => ite_eq_right fun q : c' = c => hc (q ▸ hc'))
      refine ⟨fun c' => if c' = c then x else f c', fun c' => ?_, e ▸ l, e ▸ u⟩
      by_cases q : c' = c
      · simp only [ite_eq_left q]; exact q ▸ hx
      · simp only [ite_eq_right q]; exact h1 c'
    -- The sign opposite to that of the sum so far does so.
    rcases le_total 0 (∑ c ∈ s, f c) with q | q
    · exact key _ (.inr rfl) (by linarith) (by linarith)
    · exact key _ (.inl rfl) (by linarith) (by linarith)

/-- A rule for the steps. For each distribution p, `top p` is a most likely word and `de p` is a direction in which to
move. The direction has total 0, is ±p at every other word, is at most p in absolute value at `top p`, and needs no new
denominator. -/
def wkMove (top : (W → ℝ) → W) (de : (W → ℝ) → W → ℝ) : Prop :=
  (∀ (p : W → ℝ) c, p c ≤ p (top p)) ∧
  ∀ p : W → ℝ, (∀ c, 0 ≤ p c) →
    ∑ c, de p c = 0 ∧ (∀ c, -p c ≤ de p c ∧ de p c ≤ p c) ∧ (∀ c, c ≠ top p → de p c = p c ∨ de p c = -p c) ∧
    ∀ M, wkInt M p → wkInt M (de p)

/-- A rule exists: balance the signs of the other words, and let the most likely word cancel what is left. -/
theorem wkMove_ex [Nonempty W] : ∃ top de, wkMove (W := W) top de := by
  -- Choose a most likely word for each distribution.
  have mx (p : W → ℝ) : ∃ t, ∀ c, p c ≤ p t := by
    obtain ⟨t, -, ht⟩ := Finset.exists_max_image univ p univ_nonempty
    exact ⟨t, fun c => ht c (mem_univ c)⟩
  choose top ht using mx
  have one (p : W → ℝ) : ∃ d : W → ℝ, (∀ c, 0 ≤ p c) →
      ∑ c, d c = 0 ∧ (∀ c, -p c ≤ d c ∧ d c ≤ p c) ∧ (∀ c, c ≠ top p → d c = p c ∨ d c = -p c) ∧
      ∀ M, wkInt M p → wkInt M d := by
    by_cases h : ∀ c, 0 ≤ p c
    swap
    · exact ⟨p, fun h' => absurd h' h⟩
    -- Give the other words signs whose sum is at most the largest probability in absolute value.
    obtain ⟨f, h1, h2, h3⟩ := exists_balanced_signs p _ (h (top p)) h (ht p) (univ.erase (top p))
    refine ⟨fun c => if c = top p then -∑ c ∈ univ.erase (top p), f c else f c,
      fun _ => ⟨?_, fun c => ?_, fun c hc => ?_, fun M hM c => ?_⟩⟩
    -- The direction has total 0.
    · rw [← Finset.add_sum_erase univ _ (mem_univ (top p)), ite_eq_left rfl,
        Finset.sum_congr rfl fun c hc => ite_eq_right (mem_erase.1 hc).1, neg_add_cancel]
    -- It is nowhere larger than p in absolute value.
    · by_cases q : c = top p
      · simp only [ite_eq_left q]; rw [q]; constructor <;> linarith
      · simp only [ite_eq_right q]
        have := h c
        rcases h1 c with e | e <;> rw [e] <;> constructor <;> linarith
    · simp only [ite_eq_right hc]; exact h1 c
    -- Its values are signed sums of those of p, so they have the same denominator.
    · have fi : wkInt M f := fun c => by
        obtain ⟨n, hn⟩ := hM c
        rcases h1 c with e | e
        · exact ⟨n, e ▸ hn⟩
        · exact ⟨-n, by rw [e, neg_mul, hn]; push_cast; rfl⟩
      by_cases q : c = top p
      · obtain ⟨n, hn⟩ := fi.sum (univ.erase (top p))
        exact ⟨-n, by simp only [ite_eq_left q]; rw [neg_mul, hn]; push_cast; rfl⟩
      · simp only [ite_eq_right q]; exact fi c
  choose de hd using one
  exact ⟨top, de, ht, hd⟩

variable {top : (W → ℝ) → W} {de : (W → ℝ) → W → ℝ}

/-- A step of length g between -1 and 1 gives a distribution again. Its denominator is multiplied by that of g. -/
theorem wkMove.step (mv : wkMove top de) {M k : ℕ} {p : W → ℝ} (h : wkIn M p) {g : ℝ} (l : -1 ≤ g) (u : g ≤ 1) (n : ℤ)
    (hn : g * k = n) : wkIn (M * k) fun c => p c + g * de p c := by
  obtain ⟨total, bounded, -, denom⟩ := mv.2 p h.1
  refine ⟨fun c => ?_, ?_, fun c => ?_⟩
  · have b := bounded c
    have e : p c + g * de p c = ((1 + g) * (p c + de p c) + (1 - g) * (p c - de p c)) / 2 := by ring
    have b1 : 0 ≤ (1 + g) * (p c + de p c) := mul_nonneg (by linarith) (by linarith [b.1])
    have b2 : 0 ≤ (1 - g) * (p c - de p c) := mul_nonneg (by linarith) (by linarith [b.2])
    show 0 ≤ p c + g * de p c
    rw [e]; linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, total, h.2.1, mul_zero, add_zero]
  · obtain ⟨x, hx⟩ := h.2.2 c
    obtain ⟨y, hy⟩ := denom M h.2.2 c
    refine ⟨x * k + n * y, ?_⟩
    push_cast
    rw [← hx, ← hy, ← hn]; ring

/-- The potential of a distribution, which measures how far it is from being concentrated on its most likely word. -/
def rootPotential (top : (W → ℝ) → W) (p : W → ℝ) : ℝ := ∑ c ∈ univ.erase (top p), √(p c)

/-- Leaving out any word in place of the most likely one gives an upper bound on the potential. -/
theorem wkMove.potential_le_sum_erase (mv : wkMove top de) (p : W → ℝ) (t : W) :
    rootPotential top p ≤ ∑ c ∈ univ.erase t, √(p c) := by
  have a := Finset.add_sum_erase univ (fun c => √(p c)) (mem_univ t)
  have b := Finset.add_sum_erase univ (fun c => √(p c)) (mem_univ (top p))
  have c := Real.sqrt_le_sqrt (mv.1 p t)
  unfold rootPotential
  linarith

/-- The concavity of the square root, with the gain that one step makes at one word. -/
theorem sqrt_add_sqrt_of_step_le {x g : ℝ} (x0 : 0 ≤ x) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    √(x + g * x) + √(x - g * x) ≤ 2 * (1 - g ^ 2 / 16) * √x := by
  have s0 := Real.sqrt_nonneg x
  have s := Real.sq_sqrt x0
  have g2 : g ^ 2 ≤ 1 := by nlinarith
  have a : √(x + g * x) ≤ √x * (1 + g / 2) := Real.sqrt_le_iff.2 ⟨by positivity, by
    have : 0 ≤ x * (g ^ 2 / 4) := by positivity
    have e : x * (1 + g / 2) ^ 2 = x + g * x + x * (g ^ 2 / 4) := by ring
    rw [mul_pow, s, e]; linarith⟩
  have b : √(x - g * x) ≤ √x * (1 - g / 2 - g ^ 2 / 8) := Real.sqrt_le_iff.2 ⟨mul_nonneg s0 (by linarith), by
    have : 0 ≤ x * (g ^ 3 / 8 + g ^ 4 / 64) := by positivity
    have e : x * (1 - g / 2 - g ^ 2 / 8) ^ 2 = x - g * x + x * (g ^ 3 / 8 + g ^ 4 / 64) := by ring
    rw [mul_pow, s, e]; linarith⟩
  have e : 2 * (1 - g ^ 2 / 16) * √x = √x * (1 + g / 2) + √x * (1 - g / 2 - g ^ 2 / 8) := by ring
  linarith

/-- On average over its two signs, a step of length g multiplies the potential by at most 1 - g²/16. -/
theorem wkMove.potential_shrinks (mv : wkMove top de) {p : W → ℝ} (h : ∀ c, 0 ≤ p c) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    (rootPotential top fun c => p c + g * de p c) + (rootPotential top fun c => p c + -g * de p c) ≤
      2 * (1 - g ^ 2 / 16) * rootPotential top p := by
  -- Bound both new potentials by leaving out the old top word, and compare them word by word.
  refine (add_le_add (mv.potential_le_sum_erase _ (top p)) (mv.potential_le_sum_erase _ (top p))).trans ?_
  unfold rootPotential
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have r := sqrt_add_sqrt_of_step_le (h c) g0 g1
  rcases (mv.2 p h).2.2.1 c (mem_erase.1 hc).1 with e | e <;> rw [e]
  · rw [show p c + -g * p c = p c - g * p c by ring]; exact r
  · rw [show p c + -g * -p c = p c + g * p c by ring, show p c + g * -p c = p c - g * p c by ring, add_comm]; exact r

theorem wkIn.le_one {M : ℕ} {p : W → ℝ} (h : wkIn M p) (c : W) : p c ≤ 1 :=
  h.2.1 ▸ Finset.single_le_sum (fun c _ => h.1 c) (mem_univ c)

/-- The potential bounds the probability of drawing a word other than `top p`. -/
theorem wkIn.err {M : ℕ} {p : W → ℝ} (h : wkIn M p) : 1 - p (top p) ≤ rootPotential top p := by
  have a := Finset.add_sum_erase univ p (mem_univ (top p))
  have b : ∑ c ∈ univ.erase (top p), p c ≤ rootPotential top p := Finset.sum_le_sum fun c _ =>
    Real.le_sqrt_of_sq_le (by have := h.1 c; have := h.le_one c; nlinarith)
  have := h.2.1
  linarith

/-- The potential is at most the number of words. -/
theorem wkIn.potential_le_card {M : ℕ} {p : W → ℝ} (h : wkIn M p) : rootPotential top p ≤ Fintype.card W := by
  have a := Finset.add_sum_erase univ (fun c => √(p c)) (mem_univ (top p))
  have b : ∑ c, √(p c) ≤ ∑ c : W, (1 : ℝ) := Finset.sum_le_sum fun c _ => Real.sqrt_le_one.2 (h.le_one c)
  have c := Real.sqrt_nonneg (p (top p))
  have d : ∑ c : W, (1 : ℝ) = Fintype.card W := by simp
  unfold rootPotential
  linarith
end

end NoisyParity
