import LovaszSchrijver.Induction.GoodFrames
import LovaszSchrijver.Cells.Removal
import LovaszSchrijver.Cells.Quantiles

/-!
# Good cells (Section 6.2)

We remove a few columns, choose the thresholds, choose the quantiles, and reweight, in this order. Each step has to be far
more precise than the losses of those before it, so each has its own scale. All the scales are powers of one number `N`,
with absolute exponents. (Here `N` and `M` are not the paper's.) A cell is good if every step succeeds on it.
-/

noncomputable section

namespace LSLowerBound
open Finset

/-- The precision of each step of the preparation, and a bound `sets` on the number of narrow sets. -/
structure Scales (N : ℝ) where
  (removal thresholds basic quantiles tests sets : ℝ)
  large : 100 ≤ N
  removal_eq : removal = N ^ 11
  thresholds_eq : thresholds = removal ^ 151
  basic_eq : basic = thresholds ^ 65
  quantiles_eq : quantiles = basic ^ 46
  tests_eq : tests = quantiles ^ 34
  sets_eq : sets = N ^ 50000

variable {N ε : ℝ} {k : ℕ}

theorem Scales.increasing (M : Scales N) : 100 ≤ M.removal ∧ M.removal ≤ M.thresholds ∧ M.thresholds ≤ M.basic ∧
    M.basic ≤ M.quantiles ∧ M.quantiles ≤ M.tests := by
  have next {a b : ℝ} {n : ℕ} (e : b = a ^ (n + 1)) (h : 100 ≤ a) : a ≤ b := e ▸ le_self_pow₀ (by linarith) n.succ_ne_zero
  have h₀ := M.large.trans (next M.removal_eq M.large)
  have h₁ := next M.thresholds_eq h₀
  have h₂ := next M.basic_eq (by linarith)
  have h₃ := next M.quantiles_eq (by linarith)
  exact ⟨h₀, h₁, h₂, h₃, next M.tests_eq (by linarith)⟩

theorem Scales.le_removal (M : Scales N) {n : ℕ} (hn : n ≤ 10) : 100 * N ^ n ≤ M.removal := by
  have := M.large
  rw [M.removal_eq, pow_succ' N 10]
  gcongr
  linarith

theorem Scales.one_le_sets (M : Scales N) : 1 ≤ M.sets := M.sets_eq ▸ one_le_pow₀ (by linarith [M.large])

/-- Only the squares and the dimension count lose a factor that grows with the number of narrow sets. -/
theorem Scales.sets_le (M : Scales N) : N ^ 10 * M.sets ^ 2 ≤ M.basic := by
  rw [M.sets_eq, M.basic_eq, M.thresholds_eq, M.removal_eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by linarith [M.large]) (by norm_num)

theorem Scales.precise_removal (M : Scales N) (hε : ε ≤ 1 / M.tests ^ 100) : ε ≤ 1 / (M.removal ^ 3) ^ 100 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := M.increasing
  have : M.removal ^ 3 ≤ M.thresholds := M.thresholds_eq ▸ pow_le_pow_right₀ (by linarith) (by norm_num)
  exact hε.trans (by gcongr 1 / ?_ ^ _; exact this.trans (h₂.trans (h₃.trans h₄)))

variable {V X Y ι Ω : Type} [Fintype X] {violates : V → X → Y → Prop} {Γ : Sequence violates}

/-- A flat function has little of its weight on a set of small density. -/
theorem Flat.share_le {M : ℝ} {C : Law Y} {v : Y → ℝ} (flat : Flat M C v) (pos : 0 < M) (nonneg : ∀ y, 0 ≤ v y)
    {A : Y → Prop} [DecidablePred A] (thin : C.pr A ≤ 1 / M ^ 46) : (C.ex fun y => if A y then v y else 0) ≤ 2 / M * C.ex v := by
  have mean := C.ex_nonneg v nonneg
  have : 0 ≤ M ^ 45 * C.ex v := by positivity
  calc _ ≤ spikes C v (M ^ 45) + M ^ 45 * C.ex v * C.pr A := by
        rw [spikes, C.pr_eq, ← C.ex_const_mul (M ^ 45 * C.ex v), ← C.ex_add]
        exact C.ex_mono fun y => by split_ifs <;> linarith [nonneg y]
    _ ≤ C.ex v / M + M ^ 45 * C.ex v * (1 / M ^ 46) := by gcongr; exact flat
    _ = _ := by field_simp; norm_num

/-- The events that make the cell `σ` good, where `J f` is the junta that approximates the test function `f`. -/
def GoodCell (M : Scales N) (R : Preparation Γ) (π : Y → ℝ) (k : ℕ) (cell : (ι → Bool) → Law Y)
    (J : R.tests → (ι → Bool) → ℝ) (σ : ι → Bool) : Prop :=
  Pruned cell k (1 / M.removal ^ 150) Γ.length (fun i => (Γ.node i).b) R.S σ ∧
  (∀ ψ ∈ Γ.data, Slices R.Θ ψ (cell σ) (1 / M.thresholds)) ∧
  (∀ ψ ∈ Γ.data, Slices R.Q ψ (cell σ) (1 / M.quantiles)) ∧
  (cell σ).pr (π · ≠ 1) ≤ 1 / M.removal ^ 150 / 2 ∧
  (∀ φ : R.basic, Flat M.basic (cell σ) fun y => φ.1 y * π y) ∧
  ∀ f : R.tests, |cellAverage cell π f σ - J f σ| ≤ 4 / M.tests * J f σ

theorem goodFrame_of_goodCells [Fintype ι] (M : Scales N) {R : Preparation Γ} {π : Y → ℝ} (π0 : ∀ y, 0 ≤ π y)
    {cell : (ι → Bool) → Law Y} {J : R.tests → (ι → Bool) → ℝ} (junta : ∀ f, ConicalJunta k (J f))
    (rare : ((unif (ι → Bool)).pr fun σ => ¬GoodCell M R π k cell J σ) ≤ 1 / N ^ 4 / 2) :
    GoodFrame R π k N (1 / (N ^ 3 * M.sets)) cell {σ | GoodCell M R π k cell J σ} := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := M.increasing
  have large := M.large
  refine ⟨rare, fun σ hσ => hσ.1.start, ?thresholds, ?slices, fun f hf => ⟨J ⟨f, hf⟩, junta _, ?juntas⟩⟩
  case thresholds =>
    -- The prefix of `y` is dense. Rounding to a threshold and reweighting each lose only a part of it.
    rintro σ ⟨pruned, slices, -, changed, -⟩ i hi y hy survives
    have dense := pruned.dense i hi y hy survives
    have fine : 1 / M.thresholds < 1 / M.removal ^ 150 / 2 := by
      rw [M.thresholds_eq, pow_succ _ 150, ← div_div]; gcongr; linarith
    have pos : 0 < 1 / M.removal ^ 150 := by positivity
    generalize 1 / M.removal ^ 150 = θ at dense fine changed pos
    obtain ⟨t, ht, below, rounded⟩ := (slices _ (Γ.b_mem_data hi)).round_down (R.S i) (r := (Γ.node i).b y) (by linarith)
    obtain ⟨y', hy', inside, one⟩ := (cell σ).exists_of_pr_lt (E := fun y => y ∈ R.S i ∧ (Γ.node i).b y ≤ t)
      (F := (π · ≠ 1)) (by linarith)
    refine ⟨t, ht, below, lt_of_lt_of_le ?_
      ((cell σ).mass_mul_le_ex (fun y => mul_nonneg (Preparation.region_nonneg y) (π0 y)) y')⟩
    simpa [Preparation.region, inside, not_not.1 one] using Law.mass_pos hy'
  case slices =>
    rintro σ ⟨-, -, slices, -, flat, -⟩ φ hφ ψ hψ lo hi gap
    have nonneg (y) := mul_nonneg (Preparation.basic_nonneg φ hφ y) (π0 y)
    refine ((flat ⟨φ, hφ⟩).share_le (by linarith) nonneg (M.quantiles_eq ▸ slices ψ hψ lo hi gap)).trans
      (mul_le_mul_of_nonneg_right ?_ (Law.ex_nonneg _ _ nonneg))
    have sets := M.one_le_sets
    calc _ ≤ 2 / (N ^ 10 * M.sets ^ 2) := by gcongr; exact M.sets_le
      _ = (1 / (N ^ 3 * M.sets)) ^ 2 / (N ^ 4 / 2) := by field_simp
      _ ≤ _ := by gcongr; linarith [le_self_pow₀ (by linarith : 1 ≤ N) four_ne_zero]
  case juntas =>
    rintro σ ⟨-, -, -, -, -, close⟩
    refine (close ⟨f, hf⟩).trans (mul_le_mul_of_nonneg_right ?_ ((junta _).nonneg σ))
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith [M.le_removal (n := 4) (by norm_num)]

end LSLowerBound
