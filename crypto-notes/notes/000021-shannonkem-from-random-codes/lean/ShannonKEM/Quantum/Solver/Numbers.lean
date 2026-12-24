import Mathlib
import ShannonKEM.Quantum.Solver.SquareRootBounds
/-!
# The conditions as inequalities that the kernel can evaluate

Binomial coefficients are written as quotients of products, and (π / 8)² is rounded down to 0.154. The
length `n` of the code cancels between the loss and the baseline: the solver's guesses cost it no margin,
since Prange's algorithm has to make them too.
-/
namespace ShannonKEM.KEM.Solver
open Nat (fast_choose)
variable {P : Params} {p : SD} {w bits floor : ℕ} {scales : List (ℕ × ℚ)} {most δ : ℚ}

/-- The factor by which the solver's own gates raise the cost of a batch of `2^ω` runs. -/
def overhead (ω : ℕ) : ℚ := 513 / 512 + 1 / (64 * 2 ^ ω)

section
variable (P p w bits floor scales most δ) (ℓ e c columns guesses width : ℕ) (l : Layers) (cap loss : ℚ)

abbrev FitsCheck : Prop :=
  P.k + e + (ℓ + c) = p.r ∧
  (c ≤ 400 ∧ p.r < 2 ^ 18 ∧ 2 ^ 17 ≤ p.n ∧ p.n + 1 < 2 ^ 19 ∧ P.k + e + columns ≤ p.n ∧ 0 < P.k + e ∧
    p.t ≤ p.n) ∧ fast_choose (P.k + e + columns) p.t * 2 ^ 8 ≤ fast_choose p.n p.t ∧
  p.n * (guesses * fast_choose (P.k + P.k) P.t) * 2 ^ 12 ≤ fast_choose p.n p.t ∧
  ((P.k + ℓ + e) / width < min w 256 ∧ 0 < w ∧ c ≤ w ∧ w ≤ 2 ^ 10) ∧ p.t ≤ p.r ∧ P.t ≤ P.k + P.k

/-- Each layer's cost covers the price of its scale. -/
abbrev PricesCheck : Prop := ∀ r ∈ l.scales, 1 ≤ r.2 ∧ ∃ s ∈ scales, s.1 = r.1 ∧ 0 < s.2 ∧
  s.2 * overhead s.1 ≤ r.2 * overhead l.ω

/-- A step for one guess has the squared size `runsTerm t² + rowsTerm`. -/
def runsTerm : ℚ :=
  (353 / 1000 * fast_choose p.n p.t + 7 / 2 * fast_choose (P.k + e + columns) p.t +
    280 * (p.n * (guesses * fast_choose (P.k + P.k) P.t))) * overhead l.ω * 2 ^ bits /
    (154 / 1000 * (fast_choose p.n p.t / fast_choose p.r p.t)) / fast_choose (P.k + P.k) P.t

def rowsTerm : ℚ := (2 ^ 22 * fast_choose p.n p.t + 2 ^ 44 * fast_choose (P.k + e + columns) p.t) *
  (1 / 2 ^ c + (P.k + e) / 2 ^ (ℓ + c)) / fast_choose (P.k + P.k) P.t

abbrev SizeCheck (a f : ℚ) : Prop :=
  0 ≤ a ∧ 0 < f ∧ 0 ≤ cap ∧ a * most ^ 2 + f ≤ cap ^ 2 ∧ loss ^ 2 * a ≤ δ ^ 2 ∧ loss ^ 2 * f ≤ 1 / 2 ^ floor

end

theorem hasSquareRootBound {ℓ e c columns guesses width : ℕ} {l : Layers} {cap loss : ℚ}
    {Steps : ℝ → ℝ → Prop} (fits : FitsCheck P p w ℓ e c columns guesses width)
    (prices : PricesCheck scales l) (size : SizeCheck floor most δ cap loss
      (runsTerm P p bits e columns guesses l) (rowsTerm P p ℓ e c columns))
    (steps : ∀ N Θ d : ℝ,
      PaysFor p P.k ℓ e c columns (guesses * secrets P) width w l scales N (Θ ^ 2 * secrets P) →
      0 ≤ Θ → Θ ≤ cap → loss * Θ ≤ d → Steps N d) : p.HasSquareRootBound Steps bits most δ floor := by
  intro t d t0 t1 d0 hd
  rw [FitsCheck, ← Nat.choose_eq_fast_choose] at fits
  obtain ⟨rows, sizes, rare, rarer, blocks, light, short⟩ := fits
  simp only [SizeCheck, ← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)] at size
  push_cast at size
  generalize ha : (runsTerm P p bits e columns guesses l : ℝ) = a,
    hf : (rowsTerm P p ℓ e c columns : ℝ) = f at size
  obtain ⟨a0, f0, cap0, capped, main, rest⟩ := size
  have square := Real.sq_sqrt (show 0 ≤ a * t ^ 2 + f by positivity)
  have count : (0 : ℝ) < secrets P := Nat.cast_pos.2 (Nat.choose_pos short)
  refine steps _ √(a * t ^ 2 + f) d ⟨⟨rows, sizes, rare, rarer⟩, blocks, by rw [square]; positivity, ?_⟩
    (Real.sqrt_nonneg _) ((Real.sqrt_le_left cap0).2
      (by linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le t1 2) a0]))
    (abs_le_of_sq_le_sq' (by
      rw [mul_pow, square]; linarith [mul_le_mul_of_nonneg_right main (sq_nonneg t)]) d0).2
  intro r hr
  obtain ⟨r1, s, hs, same, s0, price⟩ := prices r hr
  replace r1 : (1 : ℝ) ≤ r.2 := by exact_mod_cast r1
  replace s0 : (0 : ℝ) < s.2 := Rat.cast_pos.2 s0
  replace price : (s.2 * overhead s.1 : ℝ) ≤ r.2 * overhead l.ω := by exact_mod_cast price
  have prange : 0 < p.prange :=
    div_pos (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (Nat.cast_pos.2 (Nat.choose_pos light))
  have baseline : 154 / 1000 * p.prange ≤ p.quantumBaseline :=
    mul_le_mul_of_nonneg_right (by nlinarith only [Real.pi_gt_d2]) prange.le
  have base0 : 0 < p.quantumBaseline := by linarith only [prange, baseline]
  refine ⟨s, hs, same, by positivity, ?_⟩
  rw [runsTerm, ← Nat.choose_eq_fast_choose] at ha
  rw [rowsTerm, ← Nat.choose_eq_fast_choose] at hf
  rw [square, stepSize, show 513 / 512 + 1 / (64 * (2 ^ s.1 : ℕ) : ℝ) = overhead s.1 by simp [overhead],
    add_mul (a * t ^ 2), mul_add (r.2 : ℝ)]
  push_cast at ha hf ⊢
  rw [div_eq_iff count.ne'] at ha hf
  refine add_le_add ?_ (hf.trans_le (le_mul_of_one_le_left (by positivity) r1))
  rw [mul_right_comm a, ← ha, ← SD.prange]
  obtain ⟨x, x0, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ 353 / 1000 * p.n.choose p.t + 7 / 2 * (P.k + e + columns).choose p.t +
      280 * (p.n * (guesses * (P.k + P.k).choose P.t)) = x := ⟨_, by positivity, rfl⟩
  have o0 : (0 : ℝ) ≤ overhead l.ω := Rat.cast_nonneg.2 (by unfold overhead; positivity)
  simp only [secrets, hx]
  calc _ = x * 2 ^ bits * t ^ 2 * (s.2 * overhead s.1 / p.quantumBaseline) := by field_simp
    _ ≤ x * 2 ^ bits * t ^ 2 * (r.2 * overhead l.ω / (154 / 1000 * p.prange)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div₀ (mul_nonneg (by linarith) o0) price (by positivity) baseline) (by positivity)
    _ = _ := by ring

/-- The key steps, with `e` eliminated columns and `c` spare rows. -/
theorem keySteps_of_check (e c : ℕ) (l : Layers) (cap loss : ℚ)
    (sizes : p.t = P.t ∧ P.t ≤ P.k + P.k ∧ P.k + P.ℓA ≤ 2 ^ 19 := by decide +kernel)
    (fits : FitsCheck P p w 0 e c P.k 1 262144 := by decide +kernel)
    (prices : PricesCheck scales l := by decide +kernel)
    (size : SizeCheck floor most δ cap loss (runsTerm P p bits e P.k 1 l) (rowsTerm P p 0 e c P.k) := by
      decide +kernel)
    (suit : l.Suit cap := by decide +kernel) (losses : KeyLoss P l cap loss := by decide +kernel) :
    p.HasSquareRootBound (P.KeySteps p w scales) bits most δ floor :=
  hasSquareRootBound fits prices size fun _ _ _ paid =>
    keySteps sizes (by rwa [Nat.one_mul] at paid) suit losses

/-- The slot steps, with `ρ² + 1` eliminated columns, `c` spare rows and at most `q²` guesses. -/
theorem slotSteps_of_check (ρ c q M j : ℕ) (l : Layers) (cap g loss : ℚ)
    (sizes : p.t = P.t + 1 ∧ P.t ≤ P.k + P.k ∧ P.k + P.slots ≤ 2 ^ 19 ∧
      M + (ρ ^ 2 + 1) = q ^ 2 ∧ M ≤ P.slots := by decide +kernel)
    (fits : FitsCheck P p w P.ℓA (ρ ^ 2 + 1) c (P.k + (M + 1)) (q ^ 2) 1088 := by decide +kernel)
    (prices : PricesCheck scales l := by decide +kernel)
    (size : SizeCheck floor most δ cap loss (runsTerm P p bits (ρ ^ 2 + 1) (P.k + (M + 1)) (q ^ 2) l)
      (rowsTerm P p P.ℓA (ρ ^ 2 + 1) c (P.k + (M + 1))) := by decide +kernel)
    (suit : l.Suit (cap / (max ρ 1 : ℕ)) := by decide +kernel)
    (losses : SlotLoss P l M ρ q j cap (cap / (max ρ 1 : ℕ)) g loss := by decide +kernel) :
    p.HasSquareRootBound (P.SlotSteps p w scales) bits most δ floor :=
  hasSquareRootBound fits prices size fun _ _ _ paid => slotSteps sizes paid suit losses

end ShannonKEM.KEM.Solver
