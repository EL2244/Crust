import ConcreteGap.Halves.Fluctuations

/-!
# One coloring for all intervals

Suppose that the intervals have been planned. Some outcome of the random coloring has a cut of about the expected size, and
exceeds none of the thresholds by much. We let the richer half, of the color `true`, take the later stage of each pair.
-/

noncomputable section
namespace ConcreteGap.BoxGraph
open Finset Classical

variable {V E : Type} [Fintype V] (G : BoxGraph V E) (C : Criterion) (q : ℝ) (T : ℕ → ℕ)

/-- The coloring suits the `i`-th stage from the end, whose interval is planned from `T (i + 1)` to `T i`. -/
structure Suits (color : V → Bool) (i : ℕ) : Prop where
  /-- The later stage of a pair reveals not much more than expected. -/
  later : i % 2 = 0 → 2 * G.revealed (C.δ (C.K - 1 - i)) color true (T (i + 1)) (T i) (T (i - 1)) ≤
    G.expected C.c (C.δ (C.K - 1 - i)) (T (i + 1)) (T i) (T (i - 1)) +
      (C.tail i).α * G.stageSpread (C.hints.redundancy * q) (T (i + 1)) (T i) (T (i - 1)) +
      (C.commonLoss + (C.tail i).offset C.Λ) * q
  /-- So would the earlier stage with an empty interval, but for the imbalance. -/
  idle : i % 2 = 1 → 2 * G.revealed (C.δ (C.K - 1 - i)) color false (T i) (T i) (T (i - 1)) ≤
    G.expected C.c (C.δ (C.K - 1 - i)) (T i) (T i) (T (i - 1)) +
      (C.idle i).α * G.stageSpread (C.hints.redundancy * q) (T i) (T i) (T (i - 1)) +
      (C.commonLoss + (C.idle i).offset C.Λ + C.hints.balance.α * C.spread + C.hints.balance.offset C.Λ) * q
  /-- So do the two together, wherever the boundary between them is moved. -/
  pair : i % 2 = 1 → ∀ τ ∈ Set.Icc (T (i + 1)) (T i),
    15 / 16 * (2 * G.revealed (C.δ (C.K - 1 - (i - 1))) color true τ (T (i - 1)) (T (i - 1 - 1))) +
        2 * G.revealed (C.δ (C.K - 1 - i)) color false (T (i + 1)) τ (T (i - 1)) ≤
      15 / 16 * G.expected C.c (C.δ (C.K - 1 - (i - 1))) (T i) (T (i - 1)) (T (i - 1 - 1)) +
        G.expected C.c (C.δ (C.K - 1 - i)) (T (i + 1)) (T i) (T (i - 1)) +
        (C.tail i).α * G.pairSpread (C.hints.redundancy * q) (T (i + 1)) (T i) (T (i - 1)) +
        0.0335 * (G.after G.bulk (T (i + 1)) - G.after G.bulk (T i)) +
        (31 / 16 * C.commonLoss + (C.tail i).offset C.Λ + (C.takeover i).offset C.Λ + 27 * C.Λ) * q

variable {G C q T} (R : G.RandomColoring C.c (C.Λ * q))

/-- What an outcome costs every stage, whichever half is the richer. -/
def RandomColoring.penalty (x : R.Ω) : ℝ :=
  R.unused 0 x - R.μ.ex (R.unused 0) + C.hints.δmax / 2 * |R.linear (G.inputs ·) x| +
    1 / 31 * |R.imbalance (C.hints.δmax / 2) x|

/-- The amount by which the imbalance exceeds its threshold. -/
def RandomColoring.lopsided (x : R.Ω) : ℝ :=
  max (R.imbalance (C.hints.δmax / 2) x - (C.hints.balance.α * (C.spread * q) + C.hints.balance.offset C.Λ * q)) 0

variable (range : C.InRange) (hq : 0 < q) (tidy : G.Tidy (C.hints.redundancy * q)) (antitone : Antitone T)
include range hq tidy antitone

/-- An outcome suits a stage unless the excesses `Z` of that stage and the common costs are large together. -/
theorem RandomColoring.exists_excess {i : ℕ} (hi : i < C.K) :
    ∃ Z : R.Ω → ℝ, (∀ x, 0 ≤ Z x) ∧ R.μ.ex Z ≤ C.excess i * q ∧ ∀ x ∈ R.μ.support, 0 ≤ R.imbalance (C.hints.δmax / 2) x →
      R.penalty x + R.lopsided x + Z x ≤ C.commonLoss * q → G.Suits C q T (R.color x) i := by
  obtain ⟨-, -, hΛ, -, δmax_le, -, ⟨-, -, idle_pos, -⟩, fractions, tails⟩ := range
  have reveals {j} (hj : j < C.K) {x} (possible : x ∈ R.μ.support) := R.two_mul_revealed_le (δ := C.δ j) (δmax := C.hints.δmax)
    tidy.valid ⟨mod_cast (fractions j hj).1, mod_cast (fractions j hj).2.1⟩ (by simpa using (Rat.cast_le (K := ℝ)).2 δmax_le)
    possible
  have red : colorSign true = 1 := rfl
  have blue : colorSign false = -1 := rfl
  have start := antitone (Nat.le_add_right i 1)
  have stop (i) := antitone (Nat.sub_le i 1)
  rw [Criterion.excess]
  split_ifs with even
  · refine ⟨_, fun _ => le_max_right _ _, R.stage_tail tidy hΛ hq (tails i hi).1 true start (stop i),
      fun x possible ahead good => ⟨fun _ => ?_, by omega, by omega⟩⟩
    have := reveals (j := C.K - 1 - i) (by omega) possible true (T (i + 1)) (T i) (T (i - 1))
    rw [red] at this
    replace good := (add_le_add (add_le_add le_rfl (le_max_right _ _)) (le_max_left _ _)).trans good
    rw [penalty, abs_of_nonneg ahead] at good
    linarith only [this, good, ahead]
  have idle := R.stage_tail tidy hΛ hq (t := C.idle i) idle_pos false le_rfl (stop i)
  have pair := R.pair_tail tidy hΛ hq (tails i hi).1 start (stop i) (stop (i - 1))
  obtain ⟨W, W_nonneg, W_mean, takeover⟩ := R.takeover_tail tidy hΛ hq (C.hints.takeover + (C.tail i).b) (T (i + 1)) (T i)
  rw [← Criterion.takeover] at W_mean takeover
  have name {X : R.Ω → ℝ} {z : ℝ} (h : R.μ.ex (fun x => max (X x) 0) ≤ z) :
      ∃ Z : R.Ω → ℝ, (∀ x, 0 ≤ Z x) ∧ R.μ.ex Z ≤ z ∧ ∀ x, X x ≤ Z x :=
    ⟨_, fun _ => le_max_right _ _, h, fun _ => le_max_left _ _⟩
  obtain ⟨I, I_nonneg, I_mean, idle⟩ := name idle
  obtain ⟨P, P_nonneg, P_mean, pair⟩ := name pair
  refine ⟨fun x => I x + 16 / 31 * (P x + W x), fun x => by linarith only [I_nonneg x, P_nonneg x, W_nonneg x], ?_,
    fun x possible ahead good => ?_⟩
  · rw [R.μ.ex_add, R.μ.ex_const_mul, R.μ.ex_add]
    push_cast
    linarith only [I_mean, P_mean, W_mean]
  rw [penalty, abs_of_nonneg ahead] at good
  have earlier := reveals (j := C.K - 1 - i) (by omega) possible false
  have later := reveals (j := C.K - 1 - (i - 1)) (by omega) possible true (T i) (T (i - 1)) (T (i - 1 - 1))
  rw [blue] at earlier
  rw [red] at later
  refine ⟨(absurd · even), fun _ => ?_, fun _ τ between => ?_⟩
  · linarith only [earlier (T i) (T i) (T (i - 1)), good, idle x, show _ ≤ R.lopsided x from le_max_left _ _,
      P_nonneg x, W_nonneg x, ahead]
  · have shortened := G.revealed_add_le (δ := C.δ (C.K - 1 - i))
      (mod_cast ((fractions _ (by omega)).2.1.trans δmax_le).trans (by norm_num)) (R.color x) false (T (i + 1)) between.2
      (le_refl (T (i - 1)))
    have extended (δ b d) : G.revealed δ (R.color x) true τ b d =
        G.revealed δ (R.color x) true (T i) b d + 0.667 * (G.work (R.color x) true τ - G.work (R.color x) true (T i)) := by
      unfold revealed
      ring
    rw [extended]
    linarith only [earlier (T (i + 1)) (T i) (T (i - 1)), later, shortened, good, pair x, takeover ⟨τ, between⟩ x, I_nonneg x,
      show 0 ≤ R.lopsided x from le_max_right _ _]

include R in
/-- **Some coloring suits all stages.** -/
theorem RandomColoring.exists_suits (gates : G.after G.gates 0 ≤ (C.S + C.ε) * q) (inputs : G.after G.inputs 0 ≤ (1 + C.ε) * q)
    (hε : 0 ≤ C.ε * q) : ∃ color, ∀ i < C.K, G.Suits C q T color i := by
  choose! Z nonneg mean suits using fun i (hi : i < C.K) => R.exists_excess range hq tidy antitone hi
  obtain ⟨hK, -, hΛ, three, δmax_le, -, ⟨balance_pos, absolute_pos, -⟩, fractions, -⟩ := range
  have δmax_nonneg : (0 : ℝ) ≤ C.hints.δmax := mod_cast (fractions 0 (by omega)).1.trans (fractions 0 (by omega)).2.1
  rw [← Rat.cast_le (K := ℝ)] at δmax_le three
  push_cast at δmax_le three
  have spread : (C.spread : ℝ) = C.S / 2 + 5 / 2 + 31 * C.hints.redundancy + 4 * C.ε := by rw [Criterion.spread]; push_cast; rfl
  have hO : R.μ.SubGaussian (R.imbalance (C.hints.δmax / 2)) (C.Λ * q * (C.spread * q)) :=
    (R.balanced _).mono <| mul_le_mul_of_nonneg_left ((tidy.imbalance_variance_le ⟨by linarith, by linarith⟩).trans
      (by rw [spread]; linarith only [gates, inputs, hε])) (by positivity)
  have hD : R.μ.SubGaussian (R.linear (G.inputs ·)) (C.Λ * q * (C.spread * q)) :=
    (R.balanced _).mono <| mul_le_mul_of_nonneg_left (tidy.inputs_variance_le.trans
      (by rw [spread]; linarith only [inputs, mul_le_mul_of_nonneg_right three hq.le])) (by positivity)
  have centered : R.μ.ex (R.imbalance (C.hints.δmax / 2)) = 0 := R.ex_linear _
  have lopsided : R.μ.ex R.lopsided ≤ C.hints.balance.excess C.Λ * q := by
    unfold lopsided
    simpa only [centered, sub_zero] using C.hints.balance.ex_excess_le balance_pos hΛ hq hO
  obtain ⟨x, possible, ahead, good⟩ := exists_good_outcome R.symmetric (C := R.penalty) (O := R.imbalance (C.hints.δmax / 2))
    (Z := fun x => R.lopsided x + ∑ i ∈ Finset.range C.K, Z i x)
    (fun x => by simp only [penalty, imbalance, R.unused_flip, R.linear_flip, abs_neg]) (R.linear_flip _)
    fun x => add_nonneg (le_max_right _ _) (sum_nonneg fun i hi => nonneg i (mem_range.1 hi) x)
  have total : R.μ.ex R.penalty + 2 * R.μ.ex (fun x => R.lopsided x + ∑ i ∈ Finset.range C.K, Z i x) ≤ C.commonLoss * q := by
    have stages := sum_le_sum fun i hi => mean i (mem_range.1 hi)
    rw [← sum_mul] at stages
    unfold penalty Criterion.commonLoss
    simp only [R.μ.ex_add, R.μ.ex_sub, R.μ.ex_const, R.μ.ex_const_mul, R.μ.ex_sum]
    push_cast
    linarith only [stages, lopsided, C.hints.absolute.ex_abs_le absolute_pos hΛ hq hO centered,
      mul_le_mul_of_nonneg_left (C.hints.absolute.ex_abs_le absolute_pos hΛ hq hD (R.ex_linear _)) δmax_nonneg]
  refine ⟨R.color x, fun i hi => suits i hi x possible ahead ?_⟩
  linarith only [good, total, single_le_sum (fun i hi => nonneg i (mem_range.1 hi) x) (mem_range.2 hi)]

end ConcreteGap.BoxGraph
