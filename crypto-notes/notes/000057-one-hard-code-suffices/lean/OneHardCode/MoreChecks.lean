import OneHardCode.MoreChecks.Polynomials
import OneHardCode.MoreChecks.Syndromes
import OneHardCode.MoreChecks.CodeLength
import OneHardCode.MoreChecks.Embedding
import Shared.LinearAlgebra.GrowthTactic

/-!
# Step 3: more checks

Suppose that block decoding is hard with `K` block rows and `K ^ μ` blocks. As long as `μ` stays away from 1, one round lowers
it by a constant factor:

1. the table of blocks becomes a polynomial of low degree, with fewer coefficients (`polynomialDecoding`);
2. the given code makes the error sparse again, for a structured matrix (`PolynomialDecoding.structured`);
3. two smaller uniform instances make the matrix uniform again (`StructuredBlocks.embed`).

All sizes are powers of `t = 2 ^ s`, and this file chooses the exponents. The exponent `c` of the number of errors grows in each
round, but it is fixed before the exponent `a` of the block rows, so every loss of the form `O(c)` is harmless.
-/

namespace OneHardCode
open Complexity Fintype Filter

variable {C a a₁ a₃ n n' n₁ n₃ e j c r : ℕ}

/-- **The second part of a round.** The number of blocks hardly grows. -/
theorem PolynomialDecoding.structured (h : PolynomialDecoding a n e c) (family : CodeFamily C) :
    StructuredBlocks a (e + 2 * c + 6) c := by
  -- Intervals of `2nb + 1` variables give at most `t` lists of degrees.
  obtain ⟨b, hb⟩ := (show ∀ᶠ b : ℕ in atTop, 2 * n * b + 2 ≤ 2 ^ b by growth).exists
  obtain ⟨N, code⟩ := family.tensorCode e (2 * n * b + 1)
  refine fun m => h.mono fun l h => h.reduce₂ code (N + m + e + 2 * c + 4) (fun N ε => (3 * N ^ 3 + 1) * (N ^ 3 * ε) + N * ε)
    (fun _ _ _ _ => by negligible) ?_
  filter_upwards [eventually_ge_atTop (2 * b)] with s hs ε scale ε₁ le₁ ⟨k, total, hard⟩ ε₂ le₂ ⟨d, x, _, r, w, code⟩ Y _ _
  obtain ⟨X, _, degrees, hard⟩ := (hard.mono le₁).tensors (κ := Fin (x * 2 ^ (2 * n * b + 1))) (l := 2 * n * b + 1) (by omega)
    (total.trans_lt code.covers) (by simp)
  have : card X ≤ 2 ^ s := by
    refine degrees.trans ((Nat.pow_le_pow_left hb _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos ?_)))
    have : 2 * b * (n * s / (2 * n * b + 1)) ≤ s :=
      (Nat.mul_div_le_mul_div_assoc _ _ _).trans (Nat.div_le_of_le_mul (by linarith [s.zero_le]))
    linarith
  obtain ⟨code, -, rows, _, ones, _, long, products⟩ := code
  exact ⟨_, inferInstance, by powers scale, (hard.structured (code.mono le₂) (by simpa using rows) ones scale.nonneg
    (by powers scale) (by powers scale) (by powers scale) (by simpa using long) (products.trans scale.le) (by powers scale)).mono
    (by powers scale) le_rfl⟩

/-- The masks of the third part. An instance with `t ^ a₃` block rows hides a secret matrix that is about `t ^ a₃` times as tall
as it is wide. -/
theorem BlockDecoding.tallMasks (hard : BlockDecoding a₃ n₃ c) (minRank : MinRankIsHard) (j : ℕ) (thin : r + c + 3 ≤ a)
    (stretch : a ≤ r + a₃) (room : 2 * c + 1 ≤ a₃) (rows : r + 6 * c + 9 ≤ a₁) :
    ∀ᶠ l in atTop, Negligibly fun s ε => ∀ (G : Type) [Fintype G], card G ≤ (2 ^ s) ^ (j + 2 * c + 1) →
      ∃ (R : Type) (_ : Fintype R) (π : Law (Matrix (Fin ((2 ^ s) ^ (a + l))) R F2))
        (ν : Law (Fin ((2 ^ s) ^ n₃) → Matrix (Fin ((2 ^ s) ^ (l + 2 * c + 1 + c))) (Fin ((2 ^ s) ^ (l + 2 * c + 1))) F2)),
        2 * card R ≤ (2 ^ s) ^ (a₁ + l) ∧ (∀ S ∈ ν.support, BlockSparse ((2 ^ s) ^ c) S) ∧
          TallMasks G π ν ((2 ^ s) ^ (l + 6 * c + 8)) ε := by
  obtain ⟨l₀, hard⟩ := eventually_atTop.1 hard
  filter_upwards [eventually_ge_atTop (l₀ + j)] with l hl
  let N := a + a₃ + l + j + n₃ + 4 * c + 1
  refine (hard (l + 2 * c + 1) (by omega)).reduce₂ (minRank.powers N) N (fun N ε => (2 * N + 4) * ε + 6 * (N + 1) * √ε)
    (fun _ _ _ _ => by negligible) (.of_forall fun s ε scale ε₁ le₁ hard ε₂ le₂ minRank G _ few => ?_)
  obtain ⟨u, hu, π, ν, sparse, masks⟩ := (HardErrors.weaken hard le₁).tallMasks (M := Fin ((2 ^ s) ^ (a + l))) (G := G)
    (R₀ := Fin ((2 ^ s) ^ (a₃ + l + 2 * c))) (r := Fin ((2 ^ s) ^ (r + l + c + 2))) (g := 2 ^ s)
    (Pseudorandom.mono (by apply minRank <;> powers scale) le₂) ((2 ^ s) ^ (l + 6 * c + 8)) (by powers scale) scale.lower
  have := scale.nonneg
  refine ⟨_, inferInstance, π, ν, by powers scale, sparse, fun A _ fits => Near.mono (masks A fits) ?_⟩
  gcongr (2 * ((?_ : ℕ) : ℝ) + 4) * ε + 6 * (((?_ : ℕ) : ℝ) + 1) * √ε <;> powers scale

/-- **The third part of a round.** The short instance has `t ^ a₁` block rows, and the masks make it `t ^ a₃` times as tall. -/
theorem StructuredBlocks.embed (structured : StructuredBlocks a j c) (minRank : MinRankIsHard) (short : BlockDecoding a₁ n₁ c)
    (masks : BlockDecoding a₃ n₃ c) (thin : r + c + 3 ≤ a) (stretch : a ≤ r + a₃) (room : 2 * c + 1 ≤ a₃)
    (rows : r + 6 * c + 9 ≤ a₁) (blocks₁ : n₁ + 2 * c + 2 ≤ n) (blocks₃ : j + n₃ + 2 * c + 2 ≤ n) :
    BlockDecoding a n (5 * c + 7) := by
  filter_upwards [structured n, short, masks.tallMasks minRank j thin stretch room rows] with l structured short tall
  refine structured.reduce₃ short tall (a + 4 * l + 6 * n) (fun N ε => (4 * N + 5) * (4 * √ε + ε)) (fun _ _ _ _ => by negligible)
    (.of_forall fun s ε scale ε₁ le₁ structured ε₂ le₂ short ε₃ le₃ tall => ?_)
  have : Nonempty (Fin ((2 ^ s) ^ (2 * c + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty (Fin ((2 ^ s) ^ n₁)) := ⟨⟨0, by positivity⟩⟩
  have hε := scale.nonneg
  have le : ε ≤ 4 * √ε + ε := le_add_of_nonneg_left (by positivity)
  obtain ⟨J, _, few, structured⟩ := structured (Fin ((2 ^ s) ^ (2 * c + 1)) × Fin ((2 ^ s) ^ n₁)) (by powers scale)
  obtain ⟨R, _, π, ν, half, sparse, masks⟩ := tall (Fin ((2 ^ s) ^ (2 * c + 1)) × J) (by powers scale)
  have grouped := (HardErrors.weaken short le₂).grouped (Γ := Fin ((2 ^ s) ^ (2 * c + 1))) (by powers scale)
    (half.trans (card_fin _).ge)
  have embedded := (structured.mono le_rfl (le₁.trans le)).embed (n := (2 ^ s) ^ (a + 4 * l + 6 * n))
    (grouped.mono (le_add_of_nonneg_right hε)) (fun A _ fits => Near.mono (masks A (fits.trans (by powers scale))) (le₃.trans le))
    sparse (by powers scale) (by powers scale) (by simp only [dim_prod, dim_fun, dim_matrix]; powers scale)
  exact embedded.mono le_rfl (by powers scale) (by powers scale) le_rfl (by powers scale) le_rfl

theorem BlockDecoding.mono (h : BlockDecoding a n c) (le : n ≤ n') : BlockDecoding a n' c :=
  Eventually.mono h fun _ h => h.mp <| .of_forall fun s _ h =>
    HardErrors.mono h le_rfl (by simpa using Nat.pow_le_pow_right (by positivity) le) le_rfl le_rfl le_rfl le_rfl

theorem BlocksAreHard.mono {μ μ' : ℝ} (h : BlocksAreHard μ) (le : μ ≤ μ') : BlocksAreHard μ' :=
  Exists.imp (fun _ h => h.mono fun _ h => h.imp fun _ h => ⟨h.1.trans (by gcongr), h.2⟩) h

/-- **One round** (Proposition 17.1). For `K` block rows, the structured matrix has `K ^ (η μ)` blocks. The short instance gets
`K ^ ((1 + η) / 2)` block rows and the masks get `K ^ ((1 - η) / 2)`, so that each brings about `K ^ ((1 + η) μ / 2)` blocks. -/
theorem one_round (family : CodeFamily C) (minRank : MinRankIsHard) {μ₀ : ℝ} (away : 1 < μ₀) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ μ ≥ μ₀, BlocksAreHard μ → BlocksAreHard (β * μ) := by
  obtain ⟨η, η0, η1, lower⟩ := polynomialDecoding minRank (x := μ₀⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ away)
  refine ⟨(3 + η) / 4, by linarith, by linarith, fun μ hμ ⟨c, hard⟩ => ⟨5 * c + 7, ?_⟩⟩
  obtain ⟨a₀, hard⟩ := eventually_atTop.1 (hard.and (lower c))
  have one : 1 < μ := by linarith
  -- Every instance gets `t ^ k` times the rows that it needs.
  obtain ⟨k, hk⟩ : ∃ k, k = a₀ + 6 * c + 10 := ⟨_, rfl⟩
  have given (a : ℕ) : BlockDecoding (a + k) ⌈μ * (a + k : ℕ)⌉₊ c :=
    let ⟨_, le, h⟩ := (hard (a + k) (by omega)).1
    h.mono (Nat.cast_le.1 (le.trans (Nat.le_ceil _)))
  have gap : 0 < (1 - η) / 4 := by linarith
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop gap).eventually_ge_atTop (3 * k + 4 : ℝ)] with a large
  have slack : (4 * c + 8 : ℝ) ≤ k := by norm_cast; omega
  have c0 := c.cast_nonneg (α := ℝ)
  have tall : c ≤ a := (Nat.cast_le (α := ℝ)).1 (by linarith [mul_nonneg η0 a.cast_nonneg])
  have wide : a + k ≤ ⌈μ * (a + k : ℕ)⌉₊ := Nat.cast_le.1 ((le_mul_of_one_le_left (Nat.cast_nonneg _) one.le).trans (Nat.le_ceil _))
  have polynomials := (hard ⌈μ * (a + k : ℕ)⌉₊ (by omega)).2 a (a + k) tall (by omega)
    ((le_inv_mul_iff₀ (by linarith)).2 (le_trans (by gcongr) (Nat.le_ceil _))) (given a)
  have up {x : ℝ} (h : 0 ≤ x) : ⌈x⌉₊ ≤ x + 1 := (Nat.ceil_lt_add_one h).le
  have scaled {x y : ℝ} (h : x ≤ y) : μ * x ≤ μ * y := mul_le_mul_of_nonneg_left h (by linarith)
  have k1 : (k : ℝ) ≤ μ * k := le_mul_of_one_le_left k.cast_nonneg one.le
  have short := up (x := (1 + η) / 2 * a) (by positivity)
  have masks := up (x := (1 - η) / 2 * a) (by linarith)
  refine ⟨⌊(3 + η) / 4 * μ * a⌋₊, Nat.floor_le (by positivity), (polynomials.structured family).embed (r := ⌈(1 + η) / 2 * a⌉₊)
    minRank (given ⌈(1 + η) / 2 * a⌉₊) (given ⌈(1 - η) / 2 * a⌉₊) ((Nat.cast_le (α := ℝ)).1 ?_) ((Nat.cast_le (α := ℝ)).1 ?_)
    (by omega) (by omega) (Nat.le_floor ?_) (Nat.le_floor ?_)⟩ <;> push_cast
  · linarith
  · linarith [Nat.le_ceil ((1 + η) / 2 * a), Nat.le_ceil ((1 - η) / 2 * a)]
  · linarith [up (x := μ * (⌈(1 + η) / 2 * a⌉₊ + k)) (by positivity), scaled short, scaled large]
  · linarith [up (x := μ * (⌈(1 - η) / 2 * a⌉₊ + k)) (by positivity), scaled masks, scaled large,
      up (x := η * ⌈μ * (a + k)⌉₊) (by positivity), mul_le_mul_of_nonneg_left (up (x := μ * (a + k)) (by positivity)) η0,
      mul_le_of_le_one_left (a := η) (b := μ * k) (by linarith) η1.le]

/-- **Step 3** (Corollary 17.2). If block decoding is hard with polynomially more blocks than block rows, then it is hard with
hardly more. -/
theorem more_checks (family : CodeFamily C) (minRank : MinRankIsHard) (start : ∃ μ, BlocksAreHard μ) :
    ∀ μ > 1, BlocksAreHard μ := by
  intro μ₀ away
  obtain ⟨β, pos, less, round⟩ := one_round family minRank away
  obtain ⟨μ, start⟩ := start
  obtain ⟨k, rounds⟩ := pow_unbounded_of_one_lt (μ / μ₀) ((one_lt_inv₀ pos).2 less)
  replace start := start.mono ((div_le_iff₀ (by linarith)).1 rounds.le)
  clear rounds
  induction k with
  | zero => simpa using start
  | succ k ih =>
    refine ih ((round _ (le_mul_of_one_le_left (by linarith) (one_le_pow₀ ((one_lt_inv₀ pos).2 less).le)) start).mono ?_)
    rw [pow_succ', mul_assoc, mul_inv_cancel_left₀ pos.ne']

end OneHardCode
