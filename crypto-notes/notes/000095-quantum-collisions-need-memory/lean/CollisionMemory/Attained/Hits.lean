import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic
import Shared.Quantum.Algorithms.Amplification

/-!
# How many positions hit a table

A fraction of about `s/N` of the positions have a value that occurs in a table of `s` values. The exact fraction is random, but
its first two moments show that a fixed number of rounds of Grover's search, of order `√(N/s)`, succeeds with constant
probability.
-/

noncomputable section
namespace CollisionMemory.Search
open Finset Function Real
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- A value that has not been looked at lies in `V` with probability `|V|/N`. -/
theorem ex_mem (x : X) (V : (X → Y) → Finset Y) (h : (X → Y) → ℝ) (hV : ∀ f y, V (update f x y) = V f)
    (hh : ∀ f y, h (update f x y) = h f) :
    ((unif (X → Y)).ex fun f => if f x ∈ V f then h f else 0) =
      (unif (X → Y)).ex fun f => (V f).card / Fintype.card Y * h f := by
  rw [unif_fun]
  refine (Law.ex_pi_update (fun _ : X => unif Y) x _).trans (Law.ex_congr _ fun f => ?_)
  simp only [hV, hh, update_self]
  rw [ex_unif, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, div_mul_eq_mul_div]

/-- The indicator that `x` hits the table. -/
def hit (T : Finset X) (x : X) (f : X → Y) : ℝ := if f x ∈ T.image f then 1 else 0

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
theorem hit_nonneg (T : Finset X) (x : X) (f : X → Y) : 0 ≤ hit T x f := by unfold hit; split_ifs <;> norm_num

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem image_update {T : Finset X} {x : X} (outside : x ∉ T) (f : X → Y) (y : Y) : T.image (update f x y) = T.image f :=
  image_congr fun t mem => update_of_ne (fun eq : t = x => outside (eq ▸ mem)) _ _

theorem ex_hit {T : Finset X} {x : X} (outside : x ∉ T) :
    (unif (X → Y)).ex (hit T x) = 1 - (1 - 1 / Fintype.card Y) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [show hit (∅ : Finset X) x = fun _ : X → Y => 0 from funext fun _ => by simp [hit]]
  | insert t T fresh ih =>
    rw [mem_insert, not_or] at outside
    have first := ex_mem t (fun f : X → Y => {f x}) (fun f => 1 - hit T x f) (fun f y => by rw [update_of_ne outside.1])
      fun f y => by simp only [hit, image_update fresh, update_of_ne outside.1]
    have split (f : X → Y) : hit (insert t T) x f = hit T x f + if f t ∈ ({f x} : Finset Y) then 1 - hit T x f else 0 := by
      simp only [hit, image_insert, mem_insert, mem_singleton, eq_comm (a := f t)]
      by_cases h : f x = f t
      · rw [ite_eq_left (Or.inl h), ite_eq_left h, add_sub_cancel]
      · simp only [h, false_or, ite_false, add_zero]
    rw [Law.ex_congr _ split, Law.ex_add, first, card_insert_of_notMem fresh]
    simp only [card_singleton, Nat.cast_one, Law.ex_const_mul, Law.ex_sub, Law.ex_const, ih outside.2]
    ring

theorem ex_hit_mul_le {T : Finset X} {x : X} (outside : x ∉ T) {h : (X → Y) → ℝ} (nonneg : ∀ f, 0 ≤ h f)
    (hh : ∀ f y, h (update f x y) = h f) :
    ((unif (X → Y)).ex fun f => hit T x f * h f) ≤ T.card / Fintype.card Y * (unif (X → Y)).ex h := by
  simp only [hit, ite_mul, one_mul, zero_mul]
  rw [ex_mem x (fun f => T.image f) h (image_update outside) hh, ← Law.ex_const_mul]
  exact Law.ex_mono _ fun f => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.2 card_image_le) (Nat.cast_nonneg _)) (nonneg f)

/-- The first two moments of the number of hits in `R`. -/
theorem moments_hits_in {T R : Finset X} (apart : ∀ x ∈ R, x ∉ T) (small : T.card ≤ Fintype.card Y) {p : ℝ}
    (hp : p = T.card / Fintype.card Y) :
    R.card * p / 2 ≤ ((unif (X → Y)).ex fun f => ∑ x ∈ R, hit T x f) ∧
      ((unif (X → Y)).ex fun f => (∑ x ∈ R, hit T x f) ^ 2) ≤ (R.card * p) ^ 2 + R.card * p := by
  have N_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have p_nonneg : 0 ≤ p := hp ▸ div_nonneg (Nat.cast_nonneg _) N_pos.le
  constructor
  · have each (x) (hx : x ∈ R) : p / 2 ≤ (unif (X → Y)).ex (hit T x) := by
      have := one_sub_pow_le_one_sub_half (x := 1 / Fintype.card Y) (n := T.card) (by positivity)
        (by rw [mul_one_div, div_le_one N_pos]; exact Nat.cast_le.2 small)
      rw [mul_one_div, ← hp] at this
      rw [ex_hit (apart x hx)]
      linarith
    rw [Law.ex_sum]
    refine le_trans ?_ (sum_le_sum each)
    rw [sum_const, nsmul_eq_mul, mul_div_assoc]
  · have one {x} (hx : x ∈ R) : (unif (X → Y)).ex (hit T x) ≤ p := by
      simpa only [mul_one, Law.ex_const, ← hp] using
        ex_hit_mul_le (Y := Y) (apart x hx) (h := fun _ => 1) (fun _ => zero_le_one) fun _ _ => rfl
    have two (x) (hx : x ∈ R) (x') (hx' : x' ∈ R) :
        ((unif (X → Y)).ex fun f => hit T x f * hit T x' f) ≤ p * p + if x = x' then p else 0 := by
      split_ifs with h
      · refine le_add_of_nonneg_of_le (mul_self_nonneg p) (le_trans (Law.ex_mono _ fun f => ?_) (one hx))
        unfold hit
        split_ifs <;> norm_num
      · refine (ex_hit_mul_le (apart x hx) (hit_nonneg T x') fun f y => ?_).trans ?_
        · simp only [hit, image_update (apart x hx), update_of_ne (Ne.symm h)]
        · rw [← hp, add_zero]
          exact mul_le_mul_of_nonneg_left (one hx') p_nonneg
    simp only [sq, sum_mul_sum, Law.ex_sum]
    refine (sum_le_sum fun x hx => (sum_le_sum (two x hx)).trans_eq (b := _) (c := R.card * (p * p) + p) ?_).trans_eq ?_
    · rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, ite_eq_left hx]
    · rw [sum_const, nsmul_eq_mul]
      ring

/-- The number of hits has mean at least `s/4` and mean square at most `2s²`. -/
theorem moments_hits {T : Finset Y} (pos : 1 ≤ T.card) (half : 2 * T.card ≤ Fintype.card Y) :
    T.card / 4 ≤ ((unif (Y → Y)).ex fun f => ∑ x ∈ Tᶜ, hit T x f) ∧
      ((unif (Y → Y)).ex fun f => (∑ x ∈ Tᶜ, hit T x f) ^ 2) ≤ 2 * T.card ^ 2 := by
  have N_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have s_pos : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 pos
  have s_le : 2 * (T.card : ℝ) ≤ Fintype.card Y := by exact_mod_cast half
  have rest : (Tᶜ.card : ℝ) = Fintype.card Y - T.card := by rw [card_compl, Nat.cast_sub (card_le_univ T)]
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = T.card / Fintype.card Y := ⟨_, rfl⟩
  have p_nonneg : 0 ≤ p := by rw [hp]; positivity
  have scale : p * Fintype.card Y = T.card := by rw [hp, div_mul_cancel₀ _ N_pos.ne']
  have few : Tᶜ.card * p ≤ T.card := by rw [rest]; nlinarith
  obtain ⟨mean, meanSquare⟩ := moments_hits_in (R := Tᶜ) (fun _ => mem_compl.1) (card_le_univ T) hp
  refine ⟨le_trans ?_ mean, meanSquare.trans ?_⟩
  · rw [rest]
    linarith [mul_le_mul_of_nonneg_left s_le p_nonneg]
  · linarith [mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg _) p_nonneg) few,
      le_mul_of_one_le_left (zero_le_one.trans s_pos) s_pos]

/-- A table of at most `N ^ (1/3)` positions leaves half of them to be searched. -/
theorem two_mul_le_of_cube_le {s N : ℕ} (two_le : 2 ≤ N) (cube : s ^ 3 ≤ N) : 2 * s ≤ N := by
  rcases Nat.lt_or_ge s 2 with small | large
  · omega
  · exact le_trans (Nat.mul_le_mul_right s (large.trans (Nat.le_self_pow two_ne_zero s))) cube

/-- Until the search overshoots, `m` steps multiply the probability `q` of a hit by about `m²`. -/
theorem exists_angle {q m : ℝ} (q_nonneg : 0 ≤ q) (q_le : q ≤ 1) (m_nonneg : 0 ≤ m) :
    ∃ θ, q = sin θ ^ 2 ∧ (m ^ 2 * q - (m ^ 2 * q) ^ 2) / 4 ≤ sin (m * θ) ^ 2 := by
  obtain ⟨θ, low, high, sine⟩ : ∃ θ, 0 ≤ θ ∧ θ ≤ π / 2 ∧ sin θ = √q :=
    ⟨arcsin √q, arcsin_nonneg.2 (sqrt_nonneg _), arcsin_le_pi_div_two _,
      sin_arcsin (le_trans (by norm_num) (sqrt_nonneg _)) (sqrt_le_one.2 q_le)⟩
  have eq : q = sin θ ^ 2 := by rw [sine, sq_sqrt q_nonneg]
  refine ⟨θ, eq, ?_⟩
  rw [eq, ← mul_pow]
  have half : 1 / 2 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  rcases le_total 1 (m * sin θ) with far | near
  · linarith [sq_nonneg (sin (m * θ)), le_self_pow₀ (one_le_pow₀ (n := 2) far) two_ne_zero]
  have angle : m * θ ≤ π / 2 := by
    have := (mul_le_mul_of_nonneg_left (mul_le_sin low high) m_nonneg).trans near
    rw [mul_left_comm, div_mul_eq_mul_div, div_le_one pi_pos] at this
    linarith
  have large : m * sin θ / 2 ≤ sin (m * θ) := by
    linarith [mul_le_sin (mul_nonneg m_nonneg low) angle, mul_le_mul_of_nonneg_right half (mul_nonneg m_nonneg low),
      mul_le_mul_of_nonneg_left (sin_le low) m_nonneg]
  linarith [pow_le_pow_left₀ (by rw [sine]; positivity) large 2, sq_nonneg ((m * sin θ) ^ 2)]

/-- If the random probability `q` of a hit is typically of order `p`, then a fixed number of rounds succeeds with constant
probability. -/
theorem exists_rounds {Ω : Type} (μ : Law Ω) {q : Ω → ℝ} {p : ℝ} (p_pos : 0 < p) (q_nonneg : ∀ ω, 0 ≤ q ω)
    (q_le : ∀ ω, q ω ≤ 1) (mean : p / 2 ≤ μ.ex q) (meanSquare : (μ.ex fun ω => q ω ^ 2) ≤ 3 * p ^ 2) :
    ∃ (n : ℕ) (θ : Ω → ℝ), n ≤ √p⁻¹ / 16 ∧ (∀ ω, q ω = sin (θ ω) ^ 2) ∧
      1 / 10000 ≤ μ.ex fun ω => sin ((2 * n + 1) * θ ω) ^ 2 := by
  have x_nonneg := sqrt_nonneg p⁻¹
  have square : √p⁻¹ ^ 2 * p = 1 := by rw [sq_sqrt (by positivity), inv_mul_cancel₀ p_pos.ne']
  generalize √p⁻¹ = x at *
  obtain ⟨n, below, above⟩ : ∃ n : ℕ, n ≤ x / 16 ∧ x / 16 < n + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  choose θ angle amplified using fun ω => exists_angle (q_nonneg ω) (q_le ω) (m := 2 * n + 1) (by positivity)
  refine ⟨n, θ, below, angle, ?_⟩
  have low : 1 / 256 ≤ (2 * n + 1) ^ 2 * p := by
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show x / 16 ≤ 2 * n + 1 by linarith) 2) p_pos.le]
  rcases Nat.eq_zero_or_pos n with rfl | n_pos
  · -- With no rounds, the table is so large that a random position hits it.
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, ← angle] at low ⊢
    exact le_trans (by linarith) mean
  have n_real : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n_pos
  have high : (2 * n + 1) ^ 2 * p ≤ 1 / 16 := by
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show 2 * n + 1 ≤ x / 4 by linarith) 2) p_pos.le]
  have u_nonneg := sq_nonneg (2 * n + 1 : ℝ)
  generalize (2 * n + 1 : ℝ) ^ 2 = u at low high amplified u_nonneg
  refine le_trans ?_ (Law.ex_mono _ amplified)
  simp only [mul_pow]
  rw [Law.ex_div_const, Law.ex_sub, Law.ex_const_mul, Law.ex_const_mul]
  linarith [mul_le_mul_of_nonneg_left mean u_nonneg, mul_le_mul_of_nonneg_left meanSquare (sq_nonneg u),
    mul_le_mul_of_nonneg_left high (mul_nonneg u_nonneg p_pos.le)]

/-- This applies to a search among the positions in `R`, if we expect at least half a hit there. -/
theorem exists_rounds_of_table {T R : Finset X} (apart : ∀ x ∈ R, x ∉ T) (small : T.card ≤ Fintype.card Y)
    (large : Fintype.card Y ≤ 2 * (R.card * T.card)) (nonempty : R.Nonempty) :
    ∃ (n : ℕ) (θ : (X → Y) → ℝ), n ≤ √(Fintype.card Y / T.card) / 16 ∧
      (∀ f, (unifOn R nonempty).pr (fun x => x ∈ R ∧ f x ∈ T.image f) = sin (θ f) ^ 2) ∧
      1 / 10000 ≤ (unif (X → Y)).ex fun f => sin ((2 * n + 1) * θ f) ^ 2 := by
  have N_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have r_pos : (0 : ℝ) < R.card := Nat.cast_pos.2 (card_pos.2 nonempty)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = T.card / Fintype.card Y := ⟨_, rfl⟩
  have half : 1 ≤ 2 * (R.card * p) := by
    rw [hp, ← mul_div_assoc, ← mul_div_assoc, one_le_div N_pos]
    exact_mod_cast large
  obtain ⟨mean, meanSquare⟩ := moments_hits_in apart small hp
  have fraction (f : X → Y) :
      (unifOn R nonempty).pr (fun x => x ∈ R ∧ f x ∈ T.image f) = (∑ x ∈ R, hit T x f) / R.card := by
    rw [Law.pr_eq, ex_unifOn]
    exact congrArg (· / _) (sum_congr rfl fun x hx => if_congr (and_iff_right hx) rfl rfl)
  rw [← inv_div (T.card : ℝ), ← hp]
  refine exists_rounds _ (lt_of_mul_lt_mul_left (by linarith) r_pos.le) (fun _ => Law.pr_nonneg _ _)
    (fun _ => Law.pr_le_one _ _) ?_ ?_ <;> simp only [fraction, div_pow, Law.ex_div_const]
  · exact (le_div_iff₀ r_pos).2 (by linarith)
  · exact (div_le_iff₀ (pow_pos r_pos 2)).2 (by linarith [mul_le_mul_of_nonneg_left half (zero_le_one.trans half)])

end CollisionMemory.Search
