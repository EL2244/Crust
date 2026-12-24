import OneUnknown.Statements
import OneUnknown.SameDimension.Guessing
import OneUnknown.SameDimension.Divergence
import OneUnknown.SameDimension.Labels

/-!
# No more unknowns (Theorem 6.2)

The advantage of a solver for LWR is nearly its mean response to correct labels (`advantage_le_response`). The square of
that is at most four times its mean square response to nearly correct labels (`sq_ex_correct_le`). If one error is
guessed, this is the mean square gap of a solver for LWE (`gap_withLabels`), which guessing two more errors turns into
an advantage (`guessAndAsk_real`).
-/

noncomputable section
namespace OneUnknown
open Matrix

variable {n m q p η : ℕ} [NeZero q] [NeZero p] {ψ : Law ℤ}

/-- `m` samples with errors from `χ`, and three spare ones with errors from `φ`: one before them and two after. -/
def withSpares (m : ℕ) (χ φ : Law (ZMod q)) (s : Fin n → ZMod q) :=
  twoBlocks (.pi (Fin.cons φ fun _ : Fin m => χ : Fin (m + 1) → Law (ZMod q))) (φ.iid (Fin 2)) s

/-- The reduction draws `v` uniformly, and runs the program of Lemma 8.3 on `D_v`. -/
def sameDimension (o : ℤ) (x₀ : ZMod q) (D : Solver (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)) Bool)
    (x : Samples (Fin (m + 1)) (Fin n) q × Samples (Fin 2) (Fin n) q) : Law Bool := do
  let v ← unif (Fin m → ZMod q)
  guessAndAsk (withLabels D o x₀ v) x₀ x

omit [NeZero p] in
/-- Step 3: the advantage of the reduction bounds the mean square response to nearly correct labels. -/
theorem sq_response_le (two : 2 ≤ n) (o : ℤ) (χ φ : Law (ZMod q)) (x₀ : ZMod q)
    (D : Solver (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)) Bool) :
    φ.mass x₀ ^ 3 / 2 * (𝔼 s : _, 𝔼 v : _, 𝔼 e ← χ.iid (Fin m), response D s (roundTo p o ∘ v) (v - e) ^ 2) -
      2 * ν q ^ (n - 1) ≤ decision (unif _) (withSpares m χ φ) (sameDimension o x₀ D) := by
  let errors := Law.pi (Fin.cons φ fun _ : Fin m => χ : Fin (m + 1) → Law (ZMod q))
  let real := (unif (Fin n → ZMod q)).bind (withSpares m χ φ)
  calc _ = 𝔼 v : _, (φ.mass x₀ ^ 2 / 2 * (𝔼 s : _, φ.mass x₀ *
            𝔼 e ← χ.iid (Fin m), gap (withLabels D o x₀ v) s (Fin.cons x₀ e) ^ 2) - 2 * ν q ^ (n - 1)) := by
        rw [Law.ex_comm]
        simp only [gap_withLabels, Law.ex_sub, Law.ex_const, Law.ex_const_mul]
        ring
    _ ≤ 𝔼 v : _, (φ.mass x₀ ^ 2 / 2 * (𝔼 s : _, 𝔼 e ← errors, gap (withLabels D o x₀ v) s e ^ 2) -
          2 * ν q ^ (n - 1)) := by
      gcongr with v s
      rw [ex_pi_cons]
      exact φ.mass_mul_le_ex (φ := fun a => 𝔼 e ← χ.iid (Fin m), gap _ s (Fin.cons a e) ^ 2)
        (fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _) x₀
    _ ≤ 𝔼 v : _, (real.ex (accepts (guessAndAsk (withLabels D o x₀ v) x₀)) -
          (unif _).ex (accepts (guessAndAsk (withLabels D o x₀ v) x₀))) :=
      Law.ex_mono _ fun v => by
        rw [guessAndAsk_random, le_sub_iff_add_le', ← add_sub_assoc]
        exact guessAndAsk_real errors _ two φ x₀
    _ ≤ _ := by
      rw [Law.ex_sub, Law.ex_comm, Law.ex_comm (unif (Fin m → ZMod q))]
      exact le_abs_self _

/-- The theorem for spare samples with any errors `φ`. -/
theorem from_three_spares (two : 2 ≤ n) (some : 1 ≤ m) (narrow : Narrow η ψ) (median : MedianZero ψ)
    (coarse : 2 * m * η * p ≤ q) (o : ℤ) {φ : Law (ZMod q)} {x₀ : ZMod q} {θ : ℝ} (positive : 0 < θ)
    (likely : 1 / θ ≤ φ.mass x₀) :
    Reduces (decision (unif (Fin n → ZMod q)) (withSpares m (modulo q ψ) φ))
      (LWR n m q p o) ⟨max q p, 90 * (m + 1) * (n + 1), 2, 1⟩
      fun ε => (√(8 * θ ^ 3 * (ε + 2 * ν q ^ (n - 1))) + ν q ^ n) / (1 - ν q) := by
  have : Fact (q ≤ max q p) := ⟨le_max_left _ _⟩
  have : Fact (p ≤ max q p) := ⟨le_max_right _ _⟩
  refine .intro (sameDimension o x₀) (by program; cost) fun D ε h => ?_
  rw [le_div_iff₀' (sub_pos.2 ν_lt_one)]
  refine (advantage_le_response D o).trans (add_le_add (Real.abs_le_sqrt ?_) le_rfl)
  have measured := (sq_response_le two o _ φ x₀ D).trans h
  set square := 𝔼 s : _, 𝔼 v : _, 𝔼 e ← (modulo q ψ).iid (Fin m), response D s (roundTo p o ∘ v) (v - e) ^ 2
  have nonneg : 0 ≤ square :=
    Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _
  calc _ ≤ 𝔼 s : _, (𝔼 v : _, response D s (roundTo p o ∘ v) v) ^ 2 := Law.ex_sq_le _ _
    _ ≤ 4 * square := by
      rw [← Law.ex_const_mul]
      exact Law.ex_mono _ fun s => sq_ex_correct_le narrow median some coarse _
    _ ≤ (θ * φ.mass x₀) ^ 3 * (4 * square) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ ((div_le_iff₀' positive).1 likely))
    _ = 8 * θ ^ 3 * (φ.mass x₀ ^ 3 / 2 * square) := by ring
    _ ≤ _ := by gcongr; linarith

/-- For part (a), three more samples serve as the spares. -/
theorem spares_from_samples {Q : ℕ} (ψ : Law ℤ) :
    Reduces (LWE n (m + 3) q ψ) (decision (unif (Fin n → ZMod q)) (withSpares m (modulo q ψ) (modulo q ψ))) ⟨Q, 0, 1, 1⟩
      fun ε => ε := by
  have same : (Fin.cons (modulo q ψ) fun _ => modulo q ψ : Fin (m + 1) → _) = fun _ => modulo q ψ :=
    Fin.cons_self_tail fun _ => _
  unfold withSpares
  rw [LWE_eq, same]
  exact (deal _ _ (Fin (m + 1)) (Fin 2) (by simp)).decision.mono le_rfl fun ε => (add_zero ε).le

/-- For part (b), the reduction makes up three uniform samples. They are LWE samples with uniform errors. -/
theorem uniform_spares {Q : ℕ} [Fact (q ≤ Q)] (ψ : Law ℤ) :
    Reduces (LWE n m q ψ) (decision (unif (Fin n → ZMod q)) (withSpares m (modulo q ψ) (unif _))) ⟨Q, 3 * (n + 1), 1, 1⟩
      fun ε => ε := by
  let append (x : Samples (Fin m) (Fin n) q) := (unif (Sample (Fin n) q)).bind fun first =>
    (unif (Samples (Fin 2) (Fin n) q)).map fun last => (stack (Fin.cons first (row x)), last)
  have appended (χ : Law (ZMod q)) (s) : (samples (χ.iid (Fin m)) s).bind append = withSpares m χ (unif _) s := by
    rw [withSpares, twoBlocks, ← unif_fun, samples_unif, samples_pi, samples_pi, Law.pi_finCons,
      Fin.cons_zero, sample_unif]
    exact Law.bind_comm (Law.pi _) (unif _) _
  have random := appended (unif _) 0
  rw [withSpares, show (Fin.cons (unif (ZMod q)) fun _ => unif _ : Fin (m + 1) → _) = fun _ => unif (ZMod q) from
    Fin.cons_self_tail fun _ => _, ← unif_fun, ← unif_fun, ← unif_pi, samples_unif, twoBlocks_unif] at random
  rw [LWE_eq]
  exact .of_eq append (by unfold append; program; cost) (Law.bind_congr (unif _) (appended _)) random

/-- **Theorem 6.2.** -/
theorem same_dimension_rounding : SameDimensionRounding := by
  intro n m q p η _ _ o ψ two some narrow median coarse
  have : Fact (q ≤ max q p) := ⟨le_max_left _ _⟩
  refine ⟨fun θ positive ⟨x₀, likely⟩ => ?_, ?_⟩
  · exact ((spares_from_samples ψ).trans (from_three_spares two some narrow median coarse o positive likely)).mono
      (by cost) fun _ => le_rfl
  · exact ((uniform_spares ψ).trans (from_three_spares (x₀ := 0) (θ := q) two some narrow median coarse o
      (Nat.cast_pos.2 (NeZero.pos q)) (by rw [mass_unif, ZMod.card]))).mono (by cost) fun _ => le_rfl

end OneUnknown
