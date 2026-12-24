import ShannonKEM.Quantum.Solver.Bounds
import ShannonKEM.Quantum.Solver.Hybrids
/-!
# All key steps, and all slot steps

With `ℓ` vectors, the key steps lose a factor of about `ℓ`. A slot step that tests `g` guesses is `√g` times
smaller than a key step. The number of guesses is `q²` at first. It falls to `ρ² + 1`, the number of
eliminated columns, as the uniform slots run out. So the steps for `L` slots lose a factor of about
`L / q + q - 2 ρ`.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Function
set_option linter.unusedSectionVars false

/-! ## The sums of the sizes -/

theorem sum_inv_sqrt_le (r n : ℕ) : ∑ m ∈ range n, 1 / √(m + (r + 1) : ℕ) ≤ 2 * √(n + r : ℕ) - 2 * √r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : 1 / √(n + r + 1 : ℕ) ≤ 2 * √(n + r + 1 : ℕ) - 2 * √(n + r : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith [sq_nonneg (√(n + r + 1 : ℕ) - √(n + r : ℕ)), Real.sq_sqrt (Nat.cast_nonneg (n + r)),
        Real.sq_sqrt (Nat.cast_nonneg (n + r + 1)), Nat.cast_add_one (R := ℝ) (n + r)]
    rw [sum_range_succ, ← Nat.add_assoc, Nat.add_right_comm n 1]
    linarith

theorem sum_inv_le {p : ℕ} (p0 : 0 < p) (n j : ℕ) (h : (n + p : ℝ) ≤ (17 / 16) ^ j * p) :
    ∑ m ∈ range n, 1 / ((m + p : ℕ) : ℝ) ≤ 1 / p + j / 16 := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 p0
  have all (n : ℕ) : ∑ m ∈ range n, 1 / ((m + p : ℕ) : ℝ) + 1 / (n + p) ≤
      1 / p + (Real.log (n + p) - Real.log p) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + p) / (n + 1 + p) by positivity)
      rw [Real.log_div (by positivity) (by positivity),
        show (n + p : ℝ) / (n + 1 + p) - 1 = -(1 / (n + 1 + p)) by field_simp; ring] at step
      rw [sum_range_succ, Nat.cast_add n, Nat.cast_succ]
      linarith
  have total := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) pos.ne', Real.log_pow] at total
  linarith [all n, show 0 ≤ 1 / (n + p : ℝ) by positivity, mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 17 / 16 by norm_num)) (Nat.cast_nonneg (α := ℝ) j)]

/-- The first `M` terms, and then `r` equal ones. -/
theorem sum_min (f : ℕ → ℝ) (M r : ℕ) :
    ∑ m ∈ range (M + r), f (min m M) = ∑ m ∈ range M, f m + r * f M := by
  rw [sum_range_add, sum_congr rfl (s₂ := range M) (g := f)
      fun m h => congrArg f (min_eq_left (mem_range.1 h).le),
    sum_congr rfl (s₂ := range r) (g := fun _ => f M) fun m _ => congrArg f (min_eq_right (by omega))]
  simp

/-! ## The hybrid arguments -/

variable {α β ι P : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι] [DecidableEq ι]
  [Fintype P] [DecidableEq P] {test : (α ⊕ ι → Bits (α ⊕ β)) → ℝ} {t : ℕ} [Nonempty (Sparse (α ⊕ α) t)]

variable (α ι t) in
/-- Independent uniform vectors of weight `t`. -/
def sparseVectors : Law (ι → Bits (α ⊕ α)) := Law.pi fun _ => law (Subtype.val : Sparse (α ⊕ α) t → _)

variable (test) in
/-- The test's rate on a uniform matrix and the syndromes of vectors drawn from `μ`. -/
def onSyndromes (μ : Law (ι → Bits (α ⊕ α))) : ℝ :=
  (unif (α → Bits (α ⊕ β))).ex fun C => μ.ex fun e => test (C ⧺ fun i => syn C (e i))

theorem hybrid_univ (μ : Law (ι → Bits (α ⊕ α))) : μ.ex (hybrid test univ) = onSyndromes test μ := by
  rw [onSyndromes, Law.ex_comm]
  unfold hybrid hybridAt
  simp only [mem_univ, ite_true, Law.ex_const]

theorem hybrid_empty (μ : Law (ι → Bits (α ⊕ α))) : μ.ex (hybrid test ∅) = (unif _).ex test := by
  rw [ex_append test, Law.ex_comm]
  unfold hybrid hybridAt
  simp only [notMem_empty, ite_false, Law.ex_const]

theorem ex_redraw (j : ι) (φ : (ι → Bits (α ⊕ α)) → ℝ) :
    (unif (Sparse (α ⊕ α) t)).ex (fun f => (sparseVectors α ι t).ex fun e => φ (update e j f.1)) =
      (sparseVectors α ι t).ex φ :=
  (Law.ex_comm _ _ _).trans
    (Law.ex_pi_update (fun _ : ι => law (Subtype.val : Sparse (α ⊕ α) t → _)) j φ).symm

variable (mem : ∀ M, 0 ≤ test M ∧ test M ≤ 1) {n : ℕ} (hn : Fintype.card (Sparse (α ⊕ α) t) = n)
  {ϑ b : ℕ → ℝ}
include mem hn

section Key
variable (bound : StepBound P test t (Fintype.card α) n n ϑ b)
include bound

theorem key_steps (b0 : 0 ≤ b n) : Below (Fintype.card ι * ϑ n) (Fintype.card ι * b n)
    (onSyndromes test (sparseVectors α ι t)) ((unif _).ex test) := by
  have value_mem T := ex_mem (sparseVectors α ι t) (hybrid_mem mem T)
  have := (below_of_steps (value := fun T => (sparseVectors α ι t).ex (hybrid test T))
    (ϑ := fun _ => ϑ n) (e := fun _ => b n) (b := fun _ => 3 * ϑ n ^ 2) (value_mem _).1 fun T m h => by
      obtain ⟨j, hj⟩ : ∃ j, j ∉ T := not_forall.1 fun all => by
        rw [eq_univ_of_forall all, card_univ] at h; omega
      have step := Moves.ex (sparseVectors α ι t) (hybrid_mem mem T · |>.1) (key_step mem hn bound hj)
      obtain ⟨⟨_, up⟩, _, down⟩ := Moves.exists_below (μ := .pure ()) (ν := unif (Sparse (α ⊕ α) t))
        (p := fun x => (sparseVectors α ι t).ex fun e => hybrid test (insert j T) (update e j x.2.1))
        ⟨step.up, step.down⟩ b0 (value_mem T).1 fun _ => (ex_mem _ fun _ => hybrid_mem mem _ _).1
      simp only [ex_redraw] at up down
      exact ⟨⟨j, hj, up⟩, j, hj, down⟩).1
  simpa only [sum_const, card_range, nsmul_eq_mul, hybrid_univ, hybrid_empty] using this

/-- A step bounds the mean of the positive part of the change, so the vectors need not be uniform. -/
theorem key_steps_of_density {μ : Law (ι → Bits (α ⊕ α))} {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (dense : ∀ φ : _ → ℝ, (∀ e, 0 ≤ φ e) → μ.ex φ ≤ ρ * (sparseVectors α ι t).ex φ) :
    |onSyndromes test μ - (unif _).ex test| ≤ Fintype.card ι * (ρ * ϑ n) := by
  have change (j : ι) (d : (ι → Bits (α ⊕ α)) → ℝ)
      (h : ∀ e, (unif (Sparse (α ⊕ α) t)).ex (fun f => max (d (update e j f.1)) 0) ≤ ϑ n) :
      μ.ex d ≤ ρ * ϑ n := by
    refine (μ.ex_mono fun e => le_max_left (d e) 0).trans <|
      (dense _ fun _ => le_max_right ..).trans (mul_le_mul_of_nonneg_left ?_ ρ0)
    rw [← ex_redraw j, Law.ex_comm]
    exact Law.ex_le_const _ h
  rw [← hybrid_univ, ← hybrid_empty μ, ← card_univ]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have step := key_step mem hn bound hj
    have up := change j (fun e => hybrid test (insert j T) e - hybrid test T e) fun e => by
      simpa only [hybrid_update test hj] using (step e).up.trans (min_le_left ..)
    have down := change j (fun e => hybrid test T e - hybrid test (insert j T) e) fun e => by
      simpa only [hybrid_update test hj] using (step e).down.trans (min_le_left ..)
    rw [μ.ex_sub] at up down
    rw [card_insert_of_notMem hj, Nat.cast_succ]
    exact (abs_sub_le _ (μ.ex (hybrid test T)) _).trans (by linarith [abs_sub_le_iff.2 ⟨up, down⟩])

end Key

/-- The slot steps, with at most `M` further columns. The step that leaves `m` slots uniform tests
`min m M + |P|` guesses. -/
theorem slot_steps [Nonempty P] {M : ℕ} (b0 : ∀ n, 0 ≤ b n)
    (bound : StepBound P test (t + 1) (Fintype.card α + (M + 1)) (Fintype.card P * n)
      ((M + Fintype.card P) * n) ϑ b) :
    let total (f : ℕ → ℝ) := ∑ m ∈ range (Fintype.card ι), f ((min m M + Fintype.card P) * n)
    Below (total ϑ) (total b) (onSyndromes test (sparseVectors α ι t)) ((unif _).ex test) ∧
    Below (total ϑ) (total (3 * ϑ · ^ 2)) ((unif _).ex test) (onSyndromes test (sparseVectors α ι t)) := by
  have value_mem T := ex_mem (sparseVectors α ι t) (hybrid_mem mem T)
  rw [← hybrid_univ, ← hybrid_empty (sparseVectors α ι t)]
  refine below_of_steps (value := fun T => (sparseVectors α ι t).ex (hybrid test T)) (value_mem _).1
    fun T m h => ?_
  obtain ⟨O, free, size⟩ := exists_subset_card_eq (s := Tᶜ) (n := min m M + 1)
    (by rw [card_compl]; omega)
  have apart (j) (hj : j ∈ O) : j ∉ T := mem_compl.1 (free hj)
  obtain ⟨j, hj⟩ : O.Nonempty := card_pos.1 (by omega)
  have step := Moves.ex (sparseVectors α ι t) (hybrid_mem mem T · |>.1)
    (slot_step mem ⟨j, hj⟩ bound apart (by omega) (n := (min m M + Fintype.card P) * n)
      (by rw [Fintype.card_prod, card_guess, hn, size]; rfl)
      ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩)
  rw [← unif_prod_unif] at step
  obtain ⟨⟨g, up⟩, g', down⟩ := step.exists_below (b0 _) (value_mem T).1
    fun _ => (ex_mem _ fun _ => hybrid_mem mem _ _).1
  simp only [ex_redraw] at up down
  exact ⟨⟨_, apart _ g.vector.2, up⟩, _, apart _ g'.vector.2, down⟩

/-- **The slot steps together have the size `loss Θ`**, if one with `g` guesses has the size `k θ + K θ²`
for `θ = Θ / √g`. The numbers `S₁` and `S₂` bound the sums of `1 / √g` and of `1 / g`. -/
theorem slot_steps_alike {M ρ q j : ℕ} {k K e Θ θ S₁ S₂ g loss : ℝ} (hP : Fintype.card P = ρ ^ 2 + 1)
    (hq : M + (ρ ^ 2 + 1) = q ^ 2) (enough : M ≤ Fintype.card ι)
    (hj : (q ^ 2 : ℝ) ≤ (17 / 16) ^ j * (ρ ^ 2 + 1))
    (nonneg : 0 ≤ k ∧ 0 ≤ K ∧ 0 ≤ e ∧ 0 ≤ Θ ∧ 0 ≤ θ ∧ 0 ≤ g) (hθ : Θ ^ 2 ≤ θ ^ 2 * (ρ ^ 2 + 1))
    (h₁ : S₁ = 2 * (q - ρ) + (Fintype.card ι - M) / q)
    (h₂ : S₂ = 1 / (ρ ^ 2 + 1) + j / 16 + (Fintype.card ι - M) / q ^ 2)
    (main : k * S₁ + K * Θ * S₂ + g ≤ loss) (fall : 3 * (k + K * θ) ^ 2 * S₂ ≤ g ^ 2)
    (rise : 0 ≤ loss ∧ e * S₂ ≤ (loss + g) ^ 2)
    (bound : StepBound P test (t + 1) (Fintype.card α + (M + 1)) (Fintype.card P * n)
      ((M + Fintype.card P) * n) (fun i => k * √(Θ ^ 2 * n / i) + K * (Θ ^ 2 * n / i))
      fun i => e * (Θ ^ 2 * n / i)) :
    Alike (loss * Θ) (onSyndromes test (sparseVectors α ι t)) ((unif _).ex test) := by
  obtain ⟨k0, K0, e0, Θ0, θ0, g0⟩ := nonneg
  obtain ⟨loss0, rise⟩ := rise
  have : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (hn ▸ Fintype.card_pos)
  obtain ⟨up, down⟩ := slot_steps mem hn (fun _ => by positivity) bound
  have square (i : ℕ) : Θ ^ 2 * n / (i * n : ℕ) = Θ ^ 2 * (1 / i) := by
    rw [Nat.cast_mul, mul_div_mul_right _ _ n0.ne', mul_one_div]
  have root (i : ℕ) : √(Θ ^ 2 * (1 / i)) = Θ * (1 / √i) := by
    rw [Real.sqrt_mul (sq_nonneg Θ), Real.sqrt_sq Θ0, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have each (i : ℕ) : 3 * (k * √(Θ ^ 2 * (1 / (i + (ρ ^ 2 + 1) : ℕ))) +
      K * (Θ ^ 2 * (1 / (i + (ρ ^ 2 + 1) : ℕ)))) ^ 2 ≤
      3 * (k + K * θ) ^ 2 * (Θ ^ 2 * (1 / (i + (ρ ^ 2 + 1) : ℕ))) := by
    have small : Θ ^ 2 * (1 / (i + (ρ ^ 2 + 1) : ℕ)) ≤ θ ^ 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      push_cast
      linarith [mul_nonneg (sq_nonneg θ) (Nat.cast_nonneg i)]
    obtain ⟨x, x0, hx⟩ : ∃ x, 0 ≤ x ∧ Θ ^ 2 * (1 / (i + (ρ ^ 2 + 1) : ℕ)) = x ^ 2 :=
      ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).symm⟩
    rw [hx] at small ⊢
    have := (abs_le_of_sq_le_sq' small θ0).2
    calc _ = 3 * (k + K * x) ^ 2 * x ^ 2 := by rw [Real.sqrt_sq x0]; ring
      _ ≤ _ := by gcongr
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le enough
  have hq' : (M + (ρ ^ 2 + 1) : ℝ) = q ^ 2 := by exact_mod_cast hq
  have first : ∑ m ∈ range (Fintype.card ι), 1 / √(min m M + (ρ ^ 2 + 1) : ℕ) ≤ S₁ := by
    have := (Real.sqrt_le_left (x := (M + ρ ^ 2 : ℕ)) q.cast_nonneg).2 (by push_cast; linarith)
    have start := sum_inv_sqrt_le (ρ ^ 2) M
    rw [Nat.cast_pow, Real.sqrt_sq ρ.cast_nonneg] at start
    rw [h₁, hr, sum_min fun m => 1 / √(m + (ρ ^ 2 + 1) : ℕ), hq, Nat.cast_pow,
      Real.sqrt_sq q.cast_nonneg, Nat.cast_add M r, add_sub_cancel_left, mul_one_div]
    linarith
  have second : ∑ m ∈ range (Fintype.card ι), 1 / ((min m M + (ρ ^ 2 + 1) : ℕ) : ℝ) ≤ S₂ := by
    rw [h₂, hr, sum_min fun m => 1 / ((m + (ρ ^ 2 + 1) : ℕ) : ℝ), hq, Nat.cast_pow, Nat.cast_add M r,
      add_sub_cancel_left, mul_one_div]
    exact add_le_add ((sum_inv_le (Nat.succ_pos _) M j (by push_cast; linarith)).trans_eq (by simp))
      le_rfl
  simp only [hP, square] at up down
  have size := add_le_add (mul_le_mul_of_nonneg_left first (mul_nonneg k0 Θ0))
    (mul_le_mul_of_nonneg_left second (mul_nonneg K0 (sq_nonneg Θ)))
  have higher := up.sqrt_le_add (g := (loss + g) * Θ) (by positivity) (by
    simp only [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left second (mul_nonneg e0 (sq_nonneg Θ)),
      mul_le_mul_of_nonneg_left rise (sq_nonneg Θ)])
  have lower := down.sqrt_le_add (g := g * Θ) (by positivity) (by
    refine (sum_le_sum fun m _ => each (min m M)).trans ?_
    simp only [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left second (show 0 ≤ 3 * (k + K * θ) ^ 2 * Θ ^ 2 by positivity),
      mul_le_mul_of_nonneg_left fall (sq_nonneg Θ)])
  replace up := up.le
  replace down := down.le
  simp only [root, sum_add_distrib, ← mul_sum] at up down higher lower
  replace main := mul_le_mul_of_nonneg_right main Θ0
  have := mul_nonneg g0 Θ0
  exact ⟨abs_sub_le_iff.2 ⟨by linarith only [up, size, main, this],
    by linarith only [down, size, main, this]⟩, by linarith only [lower, size, main],
    by linarith only [higher, size, main]⟩

end ShannonKEM.KEM.Solver
