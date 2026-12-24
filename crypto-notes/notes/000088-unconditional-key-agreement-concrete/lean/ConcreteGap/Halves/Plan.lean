import ConcreteGap.Halves.Coloring
import ConcreteGap.Halves.Times

/-!
# The planned intervals are affordable

The criterion lets us plan intervals that cover the circuit. We then add up what each stage reveals under a coloring that
suits it.
-/

noncomputable section
namespace ConcreteGap.BoxGraph

variable {V E : Type} [Fintype V] (G : BoxGraph V E) (C : Criterion) (q : ℝ)

/-- The graph of a circuit to which the criterion applies, for a string of `q` bits. -/
structure Fits : Prop where
  holds : C.Holds
  pos : 0 < q
  tidy : G.Tidy (C.hints.redundancy * q)
  gates : G.after G.gates 0 ≤ C.S * q + 1
  inputs : G.after G.inputs 0 ≤ (1 + C.ε) * q
  large : 100 ≤ C.ε * q

/-- The gates that the circuit could have but has not. We imagine them at its end. -/
def spare : ℝ := C.S * q + 1 - G.after G.gates 0

/-- Intervals whose lengths follow the criterion. The `i`-th from the end runs from `T (i + 1)` to `T i`. -/
structure IsPlan (T : ℕ → ℕ) : Prop where
  antitone : Antitone T
  start : T C.K = 0
  behind : ∀ i, min ((C.covered i).1 : ℝ) C.S * q ≤
    G.spare C q + G.after G.inDegree (T (i - 1)) / 2 + 1.27 * G.unread (T (i - 1))
  short : ∀ i < C.K, C.price i * (G.after G.gates (T (i + 1)) - G.after G.gates (T i) +
      0.07 * (G.after G.bulk (T (i + 1)) - G.after G.bulk (T i))) ≤
    C.margin i (C.covered i).1 * q + C.gain i * (G.spare C q + G.after G.inDegree (T i) / 2) + 0.24 * G.unread (T (i - 1)) + 54

/-- The number of bits that the `i`-th stage from the end may reveal. One is set aside for the output. -/
def _root_.ConcreteGap.Criterion.allowance (i : ℕ) : ℝ := (1 - C.δ (C.K - 1 - i) - C.E (C.K - 1 - i)) * q - 1

variable {G C q} (fits : G.Fits C q)
include fits

theorem Fits.spare_nonneg : 0 ≤ G.spare C q := sub_nonneg.2 fits.gates

theorem Fits.remaining : Remaining (fun τ => G.spare C q + G.after G.gates τ + 0.07 * G.after G.bulk τ) G.unread
    fun τ => G.spare C q + G.after G.inDegree τ / 2 where
  m_nonneg τ := by unfold spare; linarith [G.after_nonneg G.gates τ, G.after_nonneg G.bulk τ, fits.gates]
  u_nonneg := G.unread_nonneg
  m_antitone _ _ le := by linarith [G.after_antitone G.gates le, G.after_antitone G.bulk le]
  u_antitone _ _ le := by unfold unread; linarith [G.after_antitone G.inputs le, G.after_antitone G.bulk le]
  y_antitone _ _ le := by linarith [G.after_antitone G.inDegree le]
  m_step τ := by
    have valid := fits.tidy.valid
    have gates := valid.after_le_succ (f := G.gates) (b := 21) (fun v => by have := valid.shape v; omega) τ
    have bulk := valid.after_le_succ (f := G.bulk) (b := 420)
      (fun v => by have := valid.shape v; unfold bulk redundancy capacity; split_ifs <;> omega) τ
    push_cast at gates bulk
    linarith
  m_le τ := by unfold unread; linarith [fits.tidy.valid.after_gates_le τ]

/-- **The plan.** -/
theorem Fits.exists_plan (last : ℕ) : ∃ T, T 0 = last ∧ G.IsPlan C q T := by
  obtain ⟨⟨-, ⟨le_c, c_le⟩, -, -, -, -, -, -, tails⟩, -, empty, -, covers⟩ := fits.holds
  have ranges (i) (hi : i < C.K) : 0 ≤ C.gain i ∧ C.gain i ≤ 0.18 ∧ 0.667 ≤ C.price i ∧ C.price i ≤ 0.7 := by
    unfold Criterion.gain Criterion.price
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [(tails i hi).1, (tails i hi).2, le_c, c_le]
  simp only [← Rat.cast_le (K := ℝ)] at ranges empty covers
  push_cast at ranges empty covers
  have bulk : G.after G.bulk 0 = 3 * G.after G.inputs 0 + 20 * G.after G.redundancy 0 := by
    simp [after_zero, bulk, Finset.sum_add_distrib, Finset.mul_sum]
  obtain ⟨T, antitone, stop, start, behind, short⟩ := fits.remaining.exists_times last C.K
    (Y := fun i => (C.covered i).2 * q) (margin := fun i => C.margin i (C.covered i).1 * q) (S := C.S * q)
    (by unfold spare; linarith only [G.after_nonneg G.bulk 0]) ranges (by simp [Criterion.covered])
    (fun i hi => by
      have : (C.price i : ℝ) ≠ 0 := ne_of_gt (by linarith only [(ranges i hi).2.2.1])
      rw [Criterion.covered]
      push_cast
      field_simp)
    (fun i hi => by
      rw [← min_mul_of_nonneg _ _ fits.pos.le, ← C.covered_fst]
      linarith only [mul_nonneg (empty i hi) fits.pos.le])
    (by
      unfold spare unread
      linarith only [mul_le_mul_of_nonneg_right covers fits.pos.le, bulk, fits.inputs, fits.tidy.redundant, fits.large, fits.pos,
        G.after_nonneg G.redundancy 0])
  exact ⟨T, stop, antitone, start, fun i => by rw [min_mul_of_nonneg _ _ fits.pos.le, C.covered_fst]; exact behind _,
    fun i hi => by linarith only [short i hi]⟩

/-- The expected count for a stage: there are `3 (S - q)` links, and gates or inputs that the circuit does not use only
help. -/
theorem Fits.expected_le {i : ℕ} (hi : i < C.K) (a b d : ℕ) :
    G.expected C.c (C.δ (C.K - 1 - i)) a b d + (C.commonLoss + C.surplus i) * q + 200 ≤
      2 * C.allowance q i + 0.667 * (G.after G.gates a - G.after G.gates b) -
        4 * C.c / 3 * (G.spare C q + G.after G.inDegree b / 2) - 0.38 * G.unread d := by
  obtain ⟨-, ⟨le_c, c_le⟩, -, -, δmax_le, -, -, fractions, -⟩ := fits.holds.1
  obtain ⟨δ_nonneg, δ_le, -⟩ := fractions (C.K - 1 - i) (by omega)
  rw [← Rat.cast_le (K := ℝ)] at le_c c_le δmax_le δ_nonneg δ_le
  push_cast at le_c c_le δmax_le δ_nonneg δ_le
  have c_nonneg : (0 : ℝ) ≤ C.c := by linarith only [le_c]
  have ε_nonneg : 0 ≤ C.ε * q := by linarith only [fits.large]
  rw [expected, fits.tidy.valid.links_eq, Criterion.surplus, Criterion.allowance, spare]
  push_cast
  linarith only [fits.large, c_le, mul_le_mul_of_nonneg_left fits.tidy.lacking c_nonneg, mul_nonneg δ_nonneg ε_nonneg,
    mul_le_mul_of_nonneg_left fits.gates c_nonneg, mul_nonneg c_nonneg ε_nonneg,
    mul_le_mul_of_nonneg_left fits.inputs (by linarith only [δ_le, δmax_le, c_le] : (0 : ℝ) ≤ 1 - C.δ (C.K - 1 - i) - 2 * C.c)]

theorem Fits.tail_range {i : ℕ} (hi : i < C.K) : (0 : ℝ) ≤ (C.tail i).α ∧ ((C.tail i).α : ℝ) ≤ 1 / 80 := by
  obtain ⟨-, -, -, -, -, -, -, -, tails⟩ := fits.holds.1
  exact ⟨mod_cast (tails i hi).1.le, by simpa using (Rat.cast_le (K := ℝ)).2 (tails i hi).2⟩

variable {T : ℕ → ℕ} (plan : G.IsPlan C q T) {color : V → Bool} {i : ℕ} (hi : i < C.K) (suits : G.Suits C q T color i)
include plan hi suits

/-- The later stage of a pair can afford its planned interval. -/
theorem Fits.later_le (even : i % 2 = 0) :
    G.revealed (C.δ (C.K - 1 - i)) color true (T (i + 1)) (T i) (T (i - 1)) ≤ C.allowance q i := by
  obtain ⟨α_nonneg, α_le⟩ := fits.tail_range hi
  have reveals := suits.later even
  have short := plan.short i hi
  rw [stageSpread] at reveals
  simp only [Criterion.margin, Criterion.gain, Criterion.price, Criterion.cushion, ite_eq_left even] at short
  push_cast at short
  have unread := G.unread_nonneg (T (i - 1))
  have bulk := sub_nonneg.2 (G.after_antitone G.bulk (plan.antitone (Nat.le_add_right i 1)))
  linarith only [reveals, short, fits.expected_le hi (T (i + 1)) (T i) (T (i - 1)), unread, bulk,
    mul_nonneg α_nonneg fits.spare_nonneg, mul_le_mul_of_nonneg_right α_le unread,
    mul_le_mul_of_nonneg_right α_le bulk]

/-- The earlier stage can afford an empty interval. -/
theorem Fits.idle_le (odd : i % 2 = 1) :
    G.revealed (C.δ (C.K - 1 - i)) color false (T i) (T i) (T (i - 1)) ≤ C.allowance q i := by
  obtain ⟨⟨-, ⟨le_c, c_le⟩, -, -, -, -, ⟨-, -, α_pos, α_le⟩, -⟩, -, -, canIdle, -⟩ := fits.holds
  obtain ⟨-, canIdle⟩ := canIdle i hi odd
  replace α_pos := α_pos.le
  rw [Criterion.cushion, show (C.idle i).α = C.hints.idle.α from rfl] at canIdle
  rw [← Rat.cast_le (K := ℝ)] at le_c c_le α_pos α_le canIdle
  push_cast at le_c c_le α_pos α_le canIdle
  have reveals := suits.idle odd
  rw [stageSpread, show (C.idle i).α = C.hints.idle.α from rfl] at reveals
  have unread := G.unread_nonneg (T (i - 1))
  have behind : min ((C.covered i).1 : ℝ) C.S * q ≤ G.spare C q + G.after G.inDegree (T i) / 2 + 1.27 * G.unread (T (i - 1)) := by
    linarith only [plan.behind i, G.after_antitone G.inDegree (plan.antitone (Nat.sub_le i 1))]
  linarith only [reveals, fits.expected_le hi (T i) (T i) (T (i - 1)), mul_le_mul_of_nonneg_right canIdle fits.pos.le, unread,
    mul_le_mul_of_nonneg_left behind (by linarith only [le_c, α_le] : (0 : ℝ) ≤ 4 * C.c / 3 - 3.75 * C.hints.idle.α),
    mul_nonneg α_pos fits.spare_nonneg, mul_le_mul_of_nonneg_right α_le unread,
    mul_le_mul_of_nonneg_right c_le unread]

/-- The two stages can afford their intervals together, wherever the boundary lies, with room for one box. -/
theorem Fits.pair_le (odd : i % 2 = 1) {τ : ℕ} (between : τ ∈ Set.Icc (T (i + 1)) (T i)) :
    15 / 16 * G.revealed (C.δ (C.K - 1 - (i - 1))) color true τ (T (i - 1)) (T (i - 1 - 1)) +
        G.revealed (C.δ (C.K - 1 - i)) color false (T (i + 1)) τ (T (i - 1)) + 15 ≤
      15 / 16 * C.allowance q (i - 1) + C.allowance q i := by
  have partner : i - 1 < C.K := by omega
  obtain ⟨α_nonneg, α_le⟩ := fits.tail_range hi
  obtain ⟨β_nonneg, β_le⟩ := fits.tail_range partner
  have recovered := (Rat.cast_le (K := ℝ)).2 (fits.holds.2.2.2.1 i hi odd).1
  have reveals := suits.pair odd τ between
  have earlier := plan.short i hi
  have later := plan.short (i - 1) partner
  rw [pairSpread] at reveals
  simp only [Criterion.margin, Criterion.gain, Criterion.price, Criterion.cushion, ite_eq_right (by omega : ¬i % 2 = 0),
    ite_eq_left (by omega : (i - 1) % 2 = 0), Nat.sub_add_cancel (by omega : 1 ≤ i)] at earlier later
  push_cast at earlier later recovered
  have unread := G.unread_nonneg (T (i - 1))
  have bulk := sub_nonneg.2 (G.after_antitone G.bulk (plan.antitone (Nat.le_add_right i 1)))
  have interval (f) := sub_nonneg.2 (G.after_antitone f (plan.antitone (Nat.sub_le i 1)))
  linarith only [reveals, earlier, later, fits.expected_le hi (T (i + 1)) (T i) (T (i - 1)),
    fits.expected_le partner (T i) (T (i - 1)) (T (i - 1 - 1)),
    mul_le_mul_of_nonneg_left (plan.behind i) (sub_nonneg.2 recovered),
    mul_nonneg α_nonneg fits.spare_nonneg, G.unread_nonneg (T (i - 1 - 1)),
    -- The surcharges cover the fluctuations that come from the inputs.
    unread, mul_le_mul_of_nonneg_right α_le unread, mul_le_mul_of_nonneg_right β_le unread,
    bulk, mul_le_mul_of_nonneg_right α_le bulk, interval G.bulk, mul_le_mul_of_nonneg_right α_le (interval G.bulk),
    mul_nonneg β_nonneg (interval G.bulk), mul_nonneg β_nonneg (interval G.gates)]

end ConcreteGap.BoxGraph
