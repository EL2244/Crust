import SearchToDecision.Cancellation.Conditioning
import SearchToDecision.Cancellation.Domination

/-!
# The bound on the form (Lemma 11.11)

The sum of the squares of the entries of the form is the mean of its values at the vectors `φ_b`, with the frequency `b`
weighted by the local Fourier weight. Each of these values is small, except on a set that is exponentially small given any short
list of frequencies. By domination, such sets carry little Fourier weight. This saves a small power `Q` of `N` over the trivial
bound `N²`.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix
open Fintype (card)

/-- The Hoeffding bound is as small as domination requires. -/
theorem hoeffding_beats_domination {q Q N : ℝ} {n : ℕ} (hq : 4 ≤ q) (qQ : q ≤ Q) (hn : n ≤ Q) (hN : Q ^ 11 ≤ N) :
    Q ^ 4 * (q ^ 2 * (2 * Real.exp (-((N / Q ^ 3) ^ 2 / (2 * N))))) ≤ (1 / (20 * Q ^ 4)) ^ n := by
  have Q4 : 4 ≤ Q := hq.trans qQ
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have power : Q ^ 7 ≤ Real.exp (7 * Q) := calc
    Q ^ 7 ≤ Real.exp Q ^ 7 := by gcongr; linarith [Real.add_one_le_exp Q]
    _ = _ := (Real.exp_nat_mul Q 7).symm
  have deviation : 32 * Q ^ 2 ≤ (N / Q ^ 3) ^ 2 / (2 * N) := calc
    32 * Q ^ 2 = 4 ^ 3 * Q ^ 8 / (2 * Q ^ 6) := by field
    _ ≤ Q ^ 3 * Q ^ 8 / (2 * Q ^ 6) := by gcongr
    _ ≤ N / (2 * Q ^ 6) := by rw [← pow_add]; gcongr
    _ = _ := by field
  have base : Real.exp (-(7 * Q)) ≤ 1 / (20 * Q ^ 4) := calc
    Real.exp (-(7 * Q)) ≤ 1 / (Q ^ 3 * Q ^ 4) := by rw [Real.exp_neg, ← one_div, ← pow_add]; gcongr
    _ ≤ 1 / (20 * Q ^ 4) := by gcongr; grw [← Q4]; norm_num
  calc _ ≤ Q ^ 4 * (Q ^ 2 * (Q * Real.exp (-(32 * Q ^ 2)))) := by gcongr; linarith
    _ = Q ^ 7 * Real.exp (-(32 * Q ^ 2)) := by ring
    _ ≤ Real.exp (-(7 * Q)) ^ n := by
      grw [power, ← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith
    _ ≤ _ := by gcongr

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] [DecidableEq ι] (α : Fˣ) (ν : Law (Matrix ρ ι F))
  (u : Matrix ρ ι F → ℝ) (l : Fˣ) (C : Finset ι)

/-- The squared Frobenius norm of the form on the columns `C`. -/
def formNorm (Y : Matrix ρ ι F) : ℝ := ∑ c ∈ C, ∑ c' ∈ C, entry α ν u l c c' Y ^ 2

theorem formNorm_nonneg (Y : Matrix ρ ι F) : 0 ≤ formNorm α ν u l C Y := by unfold formNorm; positivity

theorem ex_sq_sum_columnDiff (Y : Matrix ρ ι F) (x : ι → ℝ) :
    ((ν.prod (unif _)).ex fun ω => (∑ c ∈ C, x c * columnDiff α u Y ω c l) ^ 2) =
      ∑ c ∈ C, ∑ c' ∈ C, x c * x c' * entry α ν u l c c' Y := by
  rw [Law.ex_sum_sq _ C fun c ω => x c * columnDiff α u Y ω c l]
  simp only [mul_mul_mul_comm (x _) _ (x _), Law.ex_const_mul, entry]

variable [DecidableEq ρ]

theorem formNorm_eq (Y : Matrix ρ ι F) :
    formNorm α ν u l C Y = ν.ex fun R => ∑ b : Step F ρ ι, ‖derivative u (Y + R) b‖ ^ 2 * formAlong α ν u l C b Y := calc
  _ = (ν.prod (unif _)).ex fun ω => (ν.prod (unif _)).ex fun ω' =>
        (∑ c ∈ C, columnDiff α u Y ω c l * columnDiff α u Y ω' c l) ^ 2 := by
    simp only [ex_sq_sum_columnDiff, Law.ex_sum, Law.ex_mul_const]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sq _
  _ = _ := by
    simp only [formAlong, ← Law.ex_const_mul, ← Law.ex_sum]
    rw [ν.ex_comm]
    exact Law.ex_congr _ fun ω => (Law.ex_prod ..).trans (ν.ex_congr fun R => mean_sq_sum_columnDiff α u l Y R C _)

variable {ν u} [Nonempty ι]

/-- Where the entries are uniform, the form is large along `b` only if sums over matching columns are large at the neighbors. -/
theorem formAlong_le_largeSum (bounded : ∀ Y, |u Y| ≤ 1) {σ : List (Step F ρ ι)} {b : Step F ρ ι} (hb : b ∈ σ) {Q : ℝ}
    (short : (card F : ℝ) ^ σ.length ≤ Q) (hN : Q ^ 11 ≤ card ι) {Y : Matrix ρ ι F}
    (uniform : ∀ c c', UniformAt (1 / card ι) 1 (entry α ν u l c c') Y) :
    formAlong α ν (T 1 u) l C b Y / (card ι : ℝ) ^ 2 - 2 / Q ≤
      Q ^ 4 * 𝔼 s, largeSum α ν u l (card ι / Q ^ 3) (matching σ C Y s) (Y + rankOne s) := by
  have N0 : (0 : ℝ) < card ι := Nat.cast_pos.2 Fintype.card_pos
  have Q1 : 1 ≤ Q := (one_le_pow₀ (by exact_mod_cast Fintype.card_pos)).trans short
  have chance : 1 / Q ^ 2 ≤ matchChance σ := by
    have : 0 ≤ matchChance σ := Law.pr_nonneg _ _
    grw [div_le_iff₀' (by positivity), le_matchChance σ, short]
  have p0 : 0 < matchChance σ := lt_of_lt_of_le (by positivity) chance
  -- Move the form to a neighbor, let the step to it select the columns, and bound the form there by the tail of the sum.
  have shear := (formAlong_le_matching α ν (T 1 u) l C hb Y).trans (Law.ex_mono _ fun s => form_T_le α ν u l _ Y)
  have conditioned := (le_div_iff₀' p0).2 (form_matching_neighbor σ C (by positivity) uniform)
  have tail := Law.ex_mono (unif _) fun s =>
    form_le_largeSum (α := α) (ν := ν) (l := l) (matching σ C Y s) bounded (card ι / Q ^ 3) (Y + rankOne s)
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul] at tail
  have nonneg : 0 ≤ 𝔼 s, largeSum α ν u l (card ι / Q ^ 3) (matching σ C Y s) (Y + rankOne s) :=
    Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  generalize (𝔼 s, largeSum α ν u l (card ι / Q ^ 3) (matching σ C Y s) (Y + rankOne s)) = β at tail nonneg ⊢
  clear uniform
  generalize (card ι : ℝ) = N at *
  rw [sub_le_iff_le_add', div_le_iff₀ (by positivity)]
  calc _ ≤ ((N / Q ^ 3) ^ 2 + N ^ 2 * β + N ^ 2 * (1 / N) / matchChance σ) / matchChance σ ^ 2 :=
        (le_div_iff₀' (by positivity)).2 (by linarith)
    _ ≤ ((N / Q ^ 3) ^ 2 + N ^ 2 * β + N ^ 2 * (1 / N) / (1 / Q ^ 2)) / (1 / Q ^ 2) ^ 2 := by gcongr
    _ = (1 / Q ^ 2 + Q ^ 6 / N + Q ^ 4 * β) * N ^ 2 := by field
    _ ≤ (1 / Q ^ 1 + Q ^ 10 / Q ^ 11 + Q ^ 4 * β) * N ^ 2 := by gcongr <;> norm_num
    _ = _ := by field

/-- **Lemma 11.11 (bound on the form).** On the set `G` where the entries of the form of `u` are Gowers-uniform, the form of
`T u` is small on average. -/
theorem mean_formNorm_le (hq : 4 ≤ card F) (isotropic : Isotropic ν) (bounded : ∀ Y, |u Y| ≤ 1) {A : Finset ι}
    (marked : Marked u A) (outside : ∀ c ∈ C, c ∉ A) {J : ℕ} {Q : ℝ} (hJ : J ≠ 0) (hQ : Q = (card F : ℝ) ^ J)
    (hN : Q ^ 11 ≤ card ι) (G : Matrix ρ ι F → Prop) [DecidablePred G]
    (uniform : ∀ Y, G Y → ∀ c c', UniformAt (1 / card ι) 1 (entry α ν u l c c') Y) :
    𝔼 Y, (if G Y then formNorm α ν (T 1 u) l C Y / (card ι : ℝ) ^ 2 else 0) ≤ 3 / Q := by
  classical
  have q4 : (4 : ℝ) ≤ card F := by exact_mod_cast hq
  have qQ : card F ≤ Q := hQ ▸ le_self_pow₀ (by linarith) hJ
  have Q0 : 0 < Q := by linarith
  have margin : 0 ≤ 2 / Q := by positivity
  -- The amount by which the form along `b` exceeds the bound that we expect.
  let w (b Y) := if G Y then max (formAlong α ν (T 1 u) l C b Y / (card ι : ℝ) ^ 2 - 2 / Q) 0 else 0
  have w0 (b Y) : 0 ≤ w b Y := by positivity
  have w_le {b Y x} (x0 : 0 ≤ x) (le : G Y → formAlong α ν (T 1 u) l C b Y / (card ι : ℝ) ^ 2 - 2 / Q ≤ x) : w b Y ≤ x := by
    by_cases h : G Y
    · exact (ite_eq_left h).trans_le (max_le (le h) x0)
    · exact (ite_eq_right h).trans_le x0
  have w1 (b Y) : w b Y ≤ 1 := w_le zero_le_one fun _ =>
    (sub_le_self _ margin).trans (div_le_one_of_le₀ (formAlong_le C (abs_T_le 1 bounded) b Y) (sq_nonneg _))
  have dominated (R : Matrix ρ ι F) : weightOn w (T 1 fun Z => u (Z + R)) ≤ 1 / Q := by
    refine domination _ hq hQ (hoeffding_beats_domination q4 qQ ?_ hN) w0 w1 (fun σ short b hb g g0 invariant => ?_)
      (ex_sq_le_one _ fun _ => bounded _)
    · rw [hQ, Nat.cast_pow]
      gcongr
      omega
    let tail (Y) := 𝔼 s, largeSum α ν u l (card ι / Q ^ 3) (matching σ C Y s) (Y + rankOne s)
    have below (Y) : w b Y ≤ Q ^ 4 * tail Y :=
      w_le (mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)) fun h =>
        formAlong_le_largeSum α l C bounded hb (hQ ▸ pow_le_pow_right₀ (by linarith) short) hN (uniform Y h)
    calc 𝔼 Y, g Y * w b Y ≤ 𝔼 Y, g Y * (Q ^ 4 * tail Y) := Law.ex_mono _ fun Y => mul_le_mul_of_nonneg_left (below Y) (g0 Y)
      _ = Q ^ 4 * 𝔼 Y, g Y * tail Y := by simp only [mul_left_comm (g _), Law.ex_const_mul]
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact smallGiven_largeSum α l (by omega) isotropic bounded marked outside (by positivity) σ g g0 invariant
  have pointwise (Y) : (if G Y then formNorm α ν (T 1 u) l C Y / (card ι : ℝ) ^ 2 else 0) ≤
      ν.ex fun R => 2 / Q + ∑ b ∈ Finset.univ.erase 0, ‖derivative (T 1 u) (Y + R) b‖ ^ 2 * w b Y := by
    split_ifs with h
    · rw [formNorm_eq, ← Law.ex_div_const]
      refine ν.ex_mono fun R => ?_
      have total : ∑ b ∈ Finset.univ.erase 0, ‖derivative (T 1 u) (Y + R) b‖ ^ 2 ≤ 1 :=
        (variance_eq_sum_fourierWeight _).ge.trans (variance_le_one _ fun _ => abs_T_le 1 bounded _)
      grw [← mul_le_of_le_one_left margin total]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), formAlong_zero, mul_zero, zero_add, Finset.sum_div, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      gcongr with b
      grw [mul_div_assoc, ← mul_add, show w b Y = _ from ite_eq_left h, ← le_max_left, add_sub_cancel]
    · exact Law.ex_nonneg _ _ fun R => by positivity
  grw [Law.ex_mono _ pointwise, Law.ex_comm]
  refine ν.ex_le_const fun R => ?_
  have translated (Y b) : derivative (T 1 u) (Y + R) b = derivative (T 1 fun Z => u (Z + R)) Y b := by
    simp only [derivative, T_translate, add_right_comm Y R]
  simp only [Law.ex_add, Law.ex_const, Law.ex_sum, translated]
  exact (add_le_add le_rfl (dominated R)).trans_eq (by ring)

end SearchToDecision.Cancellation
