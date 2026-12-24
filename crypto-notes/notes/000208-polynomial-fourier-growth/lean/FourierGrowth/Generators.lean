import FourierGrowth.Generators.Parameters
import FourierGrowth.Polynomials
import FourierGrowth.Circuits
/-!
# Pseudorandom generators (Section 6.2)

Theorems 1.1 and 1.2 are fed to the generator of Chattopadhyay, Hatami, Hosseini and Lovett. The paper quotes their
theorem, and the folder `Generators` proves it:

* `Walk`: a random walk to a corner of the cube fools every function of small Fourier growth, if each step is guided by
  a string that fools short parities;
* `ShortParities`: such a string, from four elements of a small field;
* `Algorithm`: the walk takes polynomial time;
* `Parameters`: its error and the length of its seed.
-/
noncomputable section
namespace FourierGrowth
open Complexity Real Generators

/-- Run `G` with the parameter `base r` in place of `r`. -/
def Generator.withBase (G : Generator) (base : ℕ → ℕ) (computed : PolyTime base) : Generator where
  seedLength n r m := G.seedLength n (base r) m
  output n r m seed := G.output n (base r) m seed
  seedLength_polyTime := by polytime [G.seedLength_polyTime]
  output_polyTime := by polytime [G.output_polyTime]

/-- **The theorem of Chattopadhyay, Hatami, Hosseini and Lovett**, for the base b = A·r^e. An explicit generator with
seed length O(b² log(n/ε) (log log n + log(b/ε))) fools every function whose restrictions have L_{1,k} ≤ b^k. -/
theorem generator_of_growth {A : ℕ} (hA : 0 < A) (e : ℕ) :
    ∃ (G : Generator) (C : ℝ), ∀ n r m : ℕ, 2 ≤ n → 1 ≤ r → 1 ≤ m →
      G.seedLength n r m ≤ C * (r : ℝ) ^ (e * 2) * (logb 2 n + m) * (logb 2 (logb 2 n) + logb 2 r + m) ∧
      ∀ f, HasGrowth f (A * (r : ℝ) ^ e) → Fools (G.outputLaw n r m) f (1 / 2 ^ m) := by
  obtain ⟨F⟩ := nonempty_fields
  obtain ⟨C, hC, short⟩ := polarizingWalk_seedLength F
  refine ⟨(polarizingWalk F).withBase (fun r => A * r ^ e) (by polytime),
    C * A ^ 2 * (1 + logb 2 A + e), fun n r m hn hr hm => ?_⟩
  have hb : 0 < A * r ^ e := Nat.mul_pos hA (Nat.pow_pos hr)
  refine ⟨(short n _ m hn hb hm).trans ?_, fun f growth => polarizingWalk_fools F hb hm (by push_cast; exact growth)⟩
  have log_n : 1 ≤ logb 2 n := one_le_logb one_lt_two (by exact_mod_cast hn)
  have log_base : logb 2 (logb 2 n) + logb 2 (A * r ^ e : ℕ) + m ≤
      (1 + logb 2 A + e) * (logb 2 (logb 2 n) + logb 2 r + m) := by
    have loglog_n : 0 ≤ logb 2 (logb 2 n) := logb_nonneg one_lt_two log_n
    have log_r : 0 ≤ logb 2 r := logb_nonneg one_lt_two (Nat.one_le_cast.2 hr)
    have log_A : 0 ≤ logb 2 A := logb_nonneg one_lt_two (Nat.one_le_cast.2 hA)
    have one : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    rw [Nat.cast_mul, Nat.cast_pow, logb_mul (by positivity) (by positivity), logb_pow]
    linarith [mul_nonneg log_A (by linarith : 0 ≤ logb 2 (logb 2 n) + logb 2 r + m - 1),
      mul_nonneg (e.cast_nonneg (α := ℝ)) (by linarith : 0 ≤ logb 2 (logb 2 n) + m)]
  refine (mul_le_mul_of_nonneg_left log_base (by positivity)).trans_eq ?_
  push_cast
  ring

/-- The case in which the generator is given the base itself. -/
theorem generator_from_growth : GeneratorFromGrowth := by
  obtain ⟨G, C, spec⟩ := generator_of_growth one_pos 1
  refine ⟨G, C, fun n b m hn hb hm => ?_⟩
  obtain ⟨short, fools⟩ := spec n b m hn hb hm
  exact ⟨short, fun f growth => fools f (by rwa [Nat.cast_one, one_mul, pow_one])⟩

/-- **A generator for polynomials**: by Theorem 1.1, the base is 11d². -/
theorem generator_for_polynomials : GeneratorForPolynomials := by
  obtain ⟨G, C, spec⟩ := generator_of_growth (A := 11) (by norm_num) 2
  refine ⟨G, C, fun n d m hn hd hm => ?_⟩
  obtain ⟨short, fools⟩ := spec n d m hn (by omega) hm
  exact ⟨short, fun K _ f degree => fools f fun fixed => (polynomial_growth K n d _ hd (degree.restrict fixed)).2⟩

/-- **A generator for circuits**: Theorem 1.2 gives the base `b` for `f`, and so `2b` for (-1)^f. -/
theorem generator_for_circuits : GeneratorForCircuits := by
  obtain ⟨G, C, spec⟩ := generator_of_growth (A := 2) (by norm_num) 1
  refine ⟨G, C, fun n b m hn hb hm => ?_⟩
  obtain ⟨short, fools⟩ := spec n b m hn hb hm
  refine ⟨short, fun p s h f hp hh hs circuit base => fools f ?_⟩
  have growth : HasGrowth f _ := circuit_growth_restrict hp hh (by rwa [Fintype.card_fin]) circuit
  have log_s : 0 ≤ logb 2 s := logb_nonneg one_lt_two (Nat.one_le_cast.2 (by omega))
  exact growth.mono (by positivity) (by push_cast; linarith)

/-- A crude bound on the seed length of the walk, for n ≤ s. -/
theorem seed_bound_le {n s b m : ℕ} (hn : 2 ≤ n) (hs : n ≤ s) (hb : 1 ≤ b) (C : ℝ) :
    C * (b : ℝ) ^ 2 * (logb 2 n + m) * (logb 2 (logb 2 n) + logb 2 b + m) ≤
      2 * |C| * (b : ℝ) ^ 3 * (logb 2 s + m) ^ 2 := by
  have one : (1 : ℝ) ≤ b := Nat.one_le_cast.2 hb
  have nonneg : (0 : ℝ) ≤ m := m.cast_nonneg
  have log_n : 1 ≤ logb 2 n := one_le_logb one_lt_two (by exact_mod_cast hn)
  have log_s : logb 2 n ≤ logb 2 s := logb_natCast_le_logb_natCast one_le_two hs
  have loglog_n := logb_nonneg one_lt_two log_n
  have log_b := logb_nonneg one_lt_two one
  have last : logb 2 (logb 2 n) + logb 2 b + m ≤ 2 * b * (logb 2 s + m) := by
    linarith [logb_two_le_self (zero_le_one.trans log_n), logb_two_le_self (zero_le_one.trans one),
      mul_nonneg (sub_nonneg.2 one) (by linarith : 0 ≤ logb 2 s + m - 1)]
  calc _ ≤ |C| * (b : ℝ) ^ 2 * (logb 2 s + m) * (2 * b * (logb 2 s + m)) := by
        have := zero_le_one.trans (log_n.trans log_s)
        gcongr
        exact le_abs_self C
    _ = _ := by ring

/-- **A polylogarithmic seed**: take b = (25p² t)^(2h). -/
theorem polylogarithmic_seed : PolylogarithmicSeed := by
  intro p h hp hh
  obtain ⟨G, C, spec⟩ := generator_for_circuits
  refine ⟨G.withBase (fun t => (25 * p ^ 2 * t) ^ (2 * h)) (by polytime),
    2 * |C| * ((25 * (p : ℝ) ^ 2) ^ (2 * h)) ^ 3, 6 * h + 2, fun n t m hn hs hm => ?_⟩
  have pos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
  have log_s : logb 2 (2 ^ t : ℕ) = t := by
    rw [Nat.cast_pow, logb_pow, Nat.cast_ofNat, logb_self_eq_one one_lt_two, mul_one]
  have hb : 1 ≤ (25 * p ^ 2 * t) ^ (2 * h) := Nat.pow_pos (by have := hp.pos; positivity)
  obtain ⟨short, fools⟩ := spec n _ m hn hb hm
  refine ⟨short.trans ((seed_bound_le hn (le_of_max_le_left hs) hb C).trans ?_),
    fun f circuit => fools p _ h f hp hh hs circuit (by rw [log_s]; push_cast; exact le_rfl)⟩
  have : (t : ℝ) ≤ t + m := le_add_of_nonneg_right m.cast_nonneg
  rw [log_s]
  calc _ ≤ 2 * |C| * ((25 * (p : ℝ) ^ 2 * (t + m)) ^ (2 * h)) ^ 3 * (t + m : ℝ) ^ 2 := by push_cast; gcongr
    _ = _ := by
      rw [mul_pow _ (t + m : ℝ)]
      generalize (t + m : ℝ) = L, (25 * (p : ℝ) ^ 2) ^ (2 * h) = A
      ring

end FourierGrowth
