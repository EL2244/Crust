import PRFDepth.Distinguisher.Asymptotic
/-!
# A generator whose output is too long has no reduction

The same goes for any game that can be broken with one call to the distinguisher. The output is too long once it exceeds
`σ ^ r n` by a constant factor, which is Theorem 4.2.
-/
noncomputable section
namespace PRFDepth
open Cryptography Shared Filter

variable {m : ℕ → ℕ} {g : Construction m}

/-- Infinitely often, the output is longer than lies can explain. -/
def Construction.TooLong (g : Construction m) : Prop := ∃ H : g.Bounds, ∃ᶠ n in atTop, H.Long n

/-- Suppose that an adversary for `G` puts the question `ask` to a distinguisher for `g` and returns `reply`, and that this
breaks `G` wherever the distinguisher works. A reduction could do that itself, so the adversary is just as useless. -/
theorem Construction.TooLong.defeats (H : g.TooLong) {G : Game m} {c : ℕ} (hc : c ≠ 0)
    (ask : ∀ n, G.Input n → g.prgGame.Input n) (reply : ∀ n, G.Input n → Bool → G.Output n)
    (breaks : ∀ᶠ n in atTop, ∀ f T, g.AcceptsOutputs f T → acceptance T n ≤ 1 / 2 →
      1 / 4 ≤ G.advantage f n fun x => reply n x (T n (ask n x))) : G.Defeats c (pseudorandomness m) := by
  intro R hR
  obtain ⟨H, often⟩ := H
  choose R' polynomial same using fun i => (hR i).imitate (G' := g.prgGame) ask reply
  obtain ⟨f, T, accepts, rejects, useless⟩ := H.exists_useless R' polynomial
  refine ⟨f, fun n x => reply n x (T n (ask n x)), ?_, fun i => not_not.2 (same i f T ▸ useless i)⟩
  refine (often.and_eventually (rejects.and (breaks.and (eventually_ge_atTop 4)))).mono
    fun n ⟨long, rejects, breaks, large⟩ => ?_
  exact (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large.trans (Nat.le_self_pow hc n))).trans
    (breaks f T accepts (rejects long))

theorem Construction.TooLong.defeats_prg (H : g.TooLong) : g.prgGame.Defeats 1 (pseudorandomness m) := by
  refine H.defeats one_ne_zero (fun _ u => u) (fun _ _ b => b) (.of_forall fun n f T accepts half => ?_)
  have : g.prgGame.advantage f n (T n) = 1 - acceptance T n := by simp [gap, acceptance, accepts n]
  exact le_of_le_of_eq (by linarith) this.symm

/-- **The rough bound.** From the length 100 on, a lie costs at least half of `k` bits, so `ρ = 2 σ` will do. -/
theorem exists_rough_bounds {r w l σ calls : ℕ → ℕ} (within : g.Within r w l) (polynomial : PolyBounded calls)
    (hσ : ∀ n, 1 ≤ σ n) (hm : ∀ n k, 1 ≤ k → k ≤ l n → m k ≤ σ n * k) : ∃ H : g.Bounds,
    ∀ n ≥ 1, r n * w n ≤ calls n → (2 * σ n) ^ r n * (g.keyLength n + n) ≤ g.outputLength n → H.Long n := by
  let H : g.Bounds :=
    { r, w, l, calls, within, polynomial
      short _ := 10 ^ 2
      ρ n := 2 * σ n
      subpolynomial := .const _
      one_le n := by exact_mod_cast (by have := hσ n; omega : 1 ≤ 2 * σ n)
      costly n k large hl := by
        have stretch : (m k : ℝ) ≤ σ n * k := by exact_mod_cast hm n k (by omega) hl
        have room : 10 * √(k : ℝ) ≤ k := by exact_mod_cast mul_sqrt_le large
        linarith [mul_le_mul_of_nonneg_left room (σ n).cast_nonneg] }
  refine ⟨H, fun n pos few long => ⟨few, ?_⟩⟩
  have root : √(n : ℝ) ≤ n := by simpa using mul_sqrt_le (c := 1) pos
  show (2 * σ n : ℝ) ^ r n * _ ≤ _
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl root) (by positivity)).trans (by exact_mod_cast long)

/-- **The sharp bound.** With `n ^ o(1)` rounds we can forbid lies below a length of order `(C r) ^ 2`, for a large constant
`C`. Then `ρ = σ (1 + η)` with `η = 1 / (2 C (r + 1))`, so that `ρ ^ r` is close to `σ ^ r`. -/
theorem tooLong_of_stretch {σ γ : ℝ} {r : ℕ → ℕ} (hσ : 1 ≤ σ) (hm : ∀ᶠ k : ℕ in atTop, m k ≤ σ * k + 1)
    (seeds : ∀ n, g.keyLength n = n) (rounds : g.HasRounds r) (few : ExponentAtMost r 0) (hγ : 0 < γ)
    (long : ∃ᶠ n in atTop, (1 + γ) * σ ^ r n * n < g.outputLength n) : g.TooLong := by
  obtain ⟨w, l, hw, -, within⟩ := rounds
  obtain ⟨K, hm⟩ := eventually_atTop.1 hm
  obtain ⟨C, hC⟩ := exists_nat_gt (max 1 (3 / γ))
  obtain ⟨one, big⟩ := max_lt_iff.1 hC
  have pos : (0 : ℝ) < C := by linarith
  let η (n : ℕ) : ℝ := 1 / (2 * C * (r n + 1))
  have η_pos (n : ℕ) : 0 < η n := by positivity
  have η_mul (n : ℕ) : 2 * (r n + 1) * η n = 1 / C := by simp only [η]; field_simp
  have inv_le : (1 : ℝ) / C ≤ 1 := (div_le_one pos).2 one.le
  have η_le (n : ℕ) : η n ≤ 1 := by nlinarith [η_mul n, η_pos n, (r n).cast_nonneg (α := ℝ)]
  refine ⟨⟨r, w, l, fun n => n * w n, fun n => (22 * C * (r n + 1)) ^ 2 + (K + 1), fun n => σ * (1 + η n), within,
    by fun_prop, (((few.add_const le_rfl 1).const_mul _).pow_small 2).add_const le_rfl _,
    fun n => one_le_mul_of_one_le_of_one_le hσ (by linarith [η_pos n]), fun n k hk _ => ?_⟩, ?_⟩
  · have root : 1 ≤ √(k : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ^ 2 ≤ k))
    have slack : 11 * √(k : ℝ) ≤ η n * k :=
      le_of_eq_of_le (by simp only [η]; push_cast; field_simp; ring)
        (mul_le_mul_of_nonneg_left (mul_sqrt_le (c := 22 * C * (r n + 1)) (by omega)) (η_pos n).le)
    have : (k + 1 : ℝ) ≤ (1 + η n) * (k - 5 * √(k : ℝ)) := by
      linarith [mul_le_of_le_one_left (Real.sqrt_nonneg k) (η_le n)]
    linarith [hm k (by omega), mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ σ)]
  · refine (long.and_eventually ((eventually_poly_le_self few .id).and (eventually_ge_atTop (C ^ 2)))).mono
      fun n ⟨long, hr, large⟩ => ⟨Nat.mul_le_mul_right _ hr, le_trans ?_ long.le⟩
    have rounds : (1 + η n) ^ r n ≤ 1 + 1 / C :=
      (Real.one_add_pow_le_one_add_two_mul (η_pos n).le (by linarith [η_mul n, η_pos n])).trans (by linarith [η_mul n, η_pos n])
    have seed : n + √(n : ℝ) ≤ (1 + 1 / C) * n :=
      (add_le_add le_rfl ((le_div_iff₀' pos).2 (mul_sqrt_le large))).trans_eq (by ring)
    have both : (1 + 1 / C : ℝ) * (1 + 1 / C) ≤ 1 + γ := by
      have : 3 * (1 / C : ℝ) ≤ γ := by rw [mul_one_div, div_le_iff₀' pos]; exact ((div_lt_iff₀ hγ).1 big).le
      linarith [mul_le_of_le_one_left (one_div_pos.2 pos).le inv_le]
    have power : 0 ≤ σ ^ r n := pow_nonneg (by linarith) _
    calc _ = σ ^ r n * ((1 + η n) ^ r n * (n + √(n : ℝ))) := by rw [seeds, mul_pow, mul_assoc]
      _ ≤ σ ^ r n * ((1 + 1 / C) * ((1 + 1 / C) * n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul rounds seed (by positivity) (by positivity)) power
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right both (mul_nonneg power n.cast_nonneg)]

end PRFDepth
