import ThresholdCircuits.Regions.Stats

/-!
# The potential

This is the heart of the matter, the paper's bound on the congestion after tame stages. Keeping the least used of many
colours shrinks the traffic by more than the routers enlarge it (`traffic_shrinks`). The *potential* adds up the size of
a region, its work and its traffic, with weights that depend on the stage, and the gain in traffic covers the size and
the work that the stage adds (`sum_potential_next`).

We do not ask that every stage be tame. Routers that do badly have a large excess, and we add the excess to what the
potential is allowed to be. The *slack* is this allowance less the potential, and with greedy colours the total slack
stays nonnegative (`slack_next`).
-/

noncomputable section

namespace ThresholdCircuits.Stats

open Finset

variable {Gen Γ F V : Type} [Fintype Gen] [Fintype Γ] [Fintype F] [Fintype V] {keep : Gen → Prop} [DecidablePred keep]
  {n H a f c C₀ C N U : ℕ} {R R₁ : Rounds} {𝓡 : Router Γ (Stage.Rest keep) N} {old : V → F → Stats Gen}
  {o : V → 𝓡.Outcome}

/-- The potential of a region of `f` vertices, when the traffic has the weight `a`. -/
def potential (f a : ℕ) (d : Stats Gen) : ℕ := f * d.size + d.work + a * d.traffic

/-- The allowance of a region of `f` vertices, less its potential. -/
def slack (R : Rounds) (allowance f a : ℕ) (d : Stats Gen) : ℝ :=
  allowance * f ^ 2 + f * R.excess d.counters - d.potential f a

theorem sum_slack (R : Rounds) (c f a : ℕ) (d : V → Stats Gen) : ∑ v, (d v).slack R c f a =
    Fintype.card V * (c * f ^ 2) + f * R.excess (∑ v, (d v).counters) - (∑ v, (d v).potential f a : ℕ) := by
  simp [slack, sum_add_distrib, Rounds.excess_sum, mul_sum]

theorem slack_trim (d : Stats Gen) : (d.trim R.count).slack R c f a = d.slack R c f a := by
  rw [slack, R.excess_congr (κ := (d.trim R.count).counters) (κ' := d.counters) fun _ => Counters.append_of_lt]
  rfl

/-- A constant that covers what a stage adds, for the fibre `F` and routers with the constant `C`. -/
def overhead (F Gen : Type) [Fintype F] [Fintype Gen] (C : ℕ) : ℕ :=
  384 * C * Fintype.card F + 3 * Fintype.card (F × Gen × Bool) + 2048 * C + 16 * Fintype.card (Gen × Bool) + 3

/-! ## The work and the traffic of a stage

Here `U` is the old traffic of the kept colour. -/

theorem span_sq_le (old : F → Stats Gen) (volume : ℕ) :
    span old volume ^ 2 ≤ 3 * (volume ^ 2 + Fintype.card (F × Gen × Bool) * ∑ c, (old c).traffic + 1) := by
  have cauchy := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun q : F × Gen × Bool => (old q.1).length q.2 + 1)
  rw [card_univ, Fintype.sum_prod_type (f := fun q : F × Gen × Bool => _ ^ 2)] at cauchy
  unfold span traffic
  generalize ∑ q : F × Gen × Bool, ((old q.1).length q.2 + 1) = x at *
  linarith [two_mul_le_add_sq volume x, two_mul_le_add_sq volume 1, two_mul_le_add_sq x 1]

/-- The work of a stage is at most a constant times the old traffic. -/
theorem sum_span_sq_le (tame : 𝓡.Tame R₁ C₀ C (128 * Fintype.card F * U) o) (hc : overhead F Gen C ≤ c)
    (hU : U ≤ ∑ v, ∑ c, (old v c).traffic) :
    ∑ v, span (old v) (𝓡.volume (o v)) ^ 2 ≤ c * (∑ v, ∑ c, (old v c).traffic + Fintype.card V) := by
  refine (sum_le_sum fun v _ => span_sq_le ..).trans (le_trans ?_ (Nat.mul_le_mul_right _ hc))
  simp only [overhead, ← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  generalize ∑ v, ∑ c, (old v c).traffic = T at hU ⊢
  have work : ∑ v, 𝓡.volume (o v) ^ 2 ≤ C * (128 * Fintype.card F * T + Fintype.card V) := tame.work.trans (by gcongr)
  generalize ∑ v, 𝓡.volume (o v) ^ 2 = W at work ⊢
  clear * - work
  ring_nf at work ⊢
  omega

/-- What a router has delivered to a port goes on along at most 64 kept edges, in two directions. -/
theorem traffic_next_le (kept : Fintype.card {g // keep g} ≤ 64) (old : F → Stats Gen) (o : 𝓡.Outcome) :
    (next n H a 𝓡 old o).traffic ≤ 256 * 𝓡.traffic o + 2 * Fintype.card (Gen × Bool) := by
  refine (sum_le_sum (g := fun k => 2 * Stage.length 𝓡 o k ^ 2 + 2) fun k _ => ?_).trans ?_
  · simp only [next]
    linarith [two_mul_le_add_sq (Stage.length 𝓡 o k) 1]
  · rw [sum_add_distrib, ← mul_sum, Stage.sum_length_sq, sum_const, card_univ, smul_eq_mul,
      Fintype.card_prod {g // keep g}, Fintype.card_bool, Router.traffic]
    linarith [Nat.mul_le_mul_right (𝓡.received o ^ 2) kept, Nat.zero_le (∑ k, 𝓡.edge o k ^ 2)]

/-- **A greedy stage shrinks the traffic.** Merging `|F|` edges into one would multiply the traffic by `|F|`. If the
kept colour is little used, then the stage multiplies it by only `|F| / 8`. -/
theorem traffic_shrinks (tame : 𝓡.Tame R₁ C₀ C (128 * Fintype.card F * U) o) (hc : overhead F Gen C ≤ c)
    (kept : Fintype.card {g // keep g} ≤ 64) (greedy : 2 ^ 18 * C₀ * U ≤ ∑ v, ∑ c, (old v c).traffic) :
    ((8 * ∑ v, (next n H a 𝓡 (old v) (o v)).traffic : ℕ) : ℝ) ≤
      (Fintype.card F * ∑ v, ∑ c, (old v c).traffic + c * Fintype.card V : ℕ) +
        2048 * R₁.excess (∑ v, 𝓡.counters (o v)) := by
  have new := sum_le_sum (s := univ) fun v _ => traffic_next_le (n := n) (H := H) (a := a) kept (old v) (o v)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at new
  have const : (2048 * C + 16 * Fintype.card (Gen × Bool)) * Fintype.card V ≤ c * Fintype.card V :=
    Nat.mul_le_mul_right _ (by unfold overhead at hc; omega)
  have routed := tame.traffic
  replace greedy := Nat.mul_le_mul_left (Fintype.card F) greedy
  rw [← Nat.cast_le (α := ℝ)] at new const greedy
  push_cast at new const greedy routed ⊢
  linarith

/-! ## The potential after a stage -/

/-- **The potential grows only with the scale.** Here `e` is the excess of the routers. There is enough to spare to pay
for the old work once more, as we must for having lowered the weights. -/
theorem sum_potential_next {e : ℝ} (hF : 2 ≤ Fintype.card F) (ha : 0 < a) (haf : a ≤ f ^ 2)
    (work : ∑ v, span (old v) (𝓡.volume (o v)) ^ 2 ≤ c * (∑ v, ∑ c, (old v c).traffic + Fintype.card V))
    (shrinks : ((8 * ∑ v, (next n H a 𝓡 (old v) (o v)).traffic : ℕ) : ℝ) ≤
      (Fintype.card F * ∑ v, ∑ c, (old v c).traffic + c * Fintype.card V : ℕ) + 2048 * e) :
    ((∑ v, (next n H a 𝓡 (old v) (o v)).potential (f * Fintype.card F) (4 * c * (a * 4)) +
        ∑ v, ∑ i, (old v i).work : ℕ) : ℝ) ≤
      (Fintype.card F * ∑ v, ∑ i, (old v i).potential f (4 * c * a) +
        (1 + 2 * c + 2 * c ^ 2) * (f * Fintype.card F) ^ 2 * Fintype.card V : ℕ) + 4096 * c * a * e := by
  have mean := sum_le_sum (s := univ) fun v _ => two_mul_le_add_sq (f * Fintype.card F) (span (old v) (𝓡.volume (o v)))
  have size_eq (v : V) :
    (next n H a 𝓡 (old v) (o v)).size = ∑ c, (old v c).size + span (old v) (𝓡.volume (o v)) := rfl
  have work_eq (v : V) :
    (next n H a 𝓡 (old v) (o v)).work = ∑ c, (old v c).work + a * span (old v) (𝓡.volume (o v)) ^ 2 := rfl
  simp only [potential, size_eq, work_eq, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at mean ⊢
  -- What is left is an inequality between the totals.
  generalize ∑ v, (next n H a 𝓡 (old v) (o v)).traffic = T' at *
  generalize ∑ v, ∑ c, (old v c).traffic = T at *
  generalize ∑ v, span (old v) (𝓡.volume (o v)) ^ 2 = L₂ at *
  generalize ∑ v, span (old v) (𝓡.volume (o v)) = L₁ at *
  generalize ∑ v, ∑ c, (old v c).work = W
  generalize ∑ v, ∑ c, (old v c).size = S
  have key : f * Fintype.card F * L₁ + a * L₂ + 2 * W + 2 * c * a * (Fintype.card F * T + c * Fintype.card V) ≤
      Fintype.card F * (W + 4 * c * a * T) + (1 + 2 * c + 2 * c ^ 2) * (f * Fintype.card F) ^ 2 * Fintype.card V := by
    have : a ≤ (f * Fintype.card F) ^ 2 := haf.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2)
    linarith [Nat.le_mul_of_pos_left L₂ ha, Nat.mul_le_mul_left a work, Nat.mul_le_mul_right W hF,
      Nat.mul_le_mul_right (c * a * T) hF, Nat.mul_le_mul_right ((2 * c + 2 * c ^ 2) * Fintype.card V) this,
      Nat.zero_le (f * Fintype.card F * L₁), Nat.zero_le (c * a * T)]
  replace key := (Nat.cast_le (α := ℝ)).2 key
  have weighted := mul_le_mul_of_nonneg_left shrinks (by positivity : (0 : ℝ) ≤ 2 * c * a)
  push_cast at key weighted ⊢
  linarith

/-- The excess after a stage whose rounds `R₁` have their prices multiplied by `p`. -/
theorem excess_next {p : ℝ} (hp : 0 ≤ p) :
    (R.append (R₁.scale p hp)).excess (∑ v, (next R.count H a 𝓡 (old v) (o v)).counters) =
      R.excess (∑ v, ∑ c, (old v c).counters) +
        p * (R₁.excess (∑ v, 𝓡.counters (o v)) - R₁.total * (H * ∑ v, ∑ c, (old v c).work : ℕ)) := by
  simp only [next]
  rw [Stage.sum_counters, Stage.counters, Rounds.append_excess, Rounds.scale_excess, Rounds.excess_add,
    Rounds.excess_only_weight, ← mul_sum, Int.cast_neg, Int.cast_natCast, mul_neg, ← sub_eq_add_neg]
  simp only [Fintype.sum_prod_type]

/-- **A greedy stage keeps the total slack nonnegative,** if the allowance `A` grows by a constant. -/
theorem slack_next {A A' : ℕ} (tame : 𝓡.Tame R₁ C₀ C (128 * Fintype.card F * U) o)
    (greedy : (2 ^ 18 * C₀ + 1) * U ≤ ∑ v, ∑ c, (old v c).traffic) (kept : Fintype.card {g // keep g} ≤ 64)
    (hc : overhead F Gen C ≤ c) (hF : 2 ≤ Fintype.card F) (ha : 0 < a) (haf : a ≤ f ^ 2)
    (hA : A + (2 + 2 * c + 2 * c ^ 2) ≤ A') (price : R₁.total * (4096 * c * a * H : ℕ) ≤ 1)
    (before : -(Fintype.card (V × F) : ℝ) ≤ ∑ v, ∑ i, (old v i).slack R A f (4 * c * a)) :
    0 ≤ ∑ v, (next R.count H a 𝓡 (old v) (o v)).slack
      (R.append (R₁.scale ((4096 * c * a : ℕ) / (f * Fintype.card F : ℕ)) (by positivity)))
      A' (f * Fintype.card F) (4 * c * (a * 4)) := by
  have f0 : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have scale : ((f * Fintype.card F : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos f0 (by omega)).ne'
  rw [add_one_mul] at greedy
  have grows := sum_potential_next (n := R.count) (H := H) hF ha haf
    (sum_span_sq_le tame hc (le_add_self.trans greedy)) (traffic_shrinks tame hc kept (le_self_add.trans greedy))
  rw [← Fintype.sum_prod_type', sum_slack] at before
  simp only [Fintype.sum_prod_type, Fintype.card_prod] at before
  rw [sum_slack, excess_next, mul_add, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ scale]
  replace before := mul_le_mul_of_nonneg_left before (Fintype.card F).cast_nonneg
  replace price := mul_le_mul_of_nonneg_right price (∑ v, ∑ c, (old v c).work).cast_nonneg
  replace hA := Nat.mul_le_mul_right ((f * Fintype.card F) ^ 2 * Fintype.card V) hA
  have rounding := Nat.le_mul_of_pos_left (Fintype.card F ^ 2 * Fintype.card V) (pow_pos f0 2)
  rw [← Nat.cast_le (α := ℝ)] at hA rounding
  push_cast at grows before price hA rounding ⊢
  linarith only [grows, before, price, hA, rounding]

/-- The slack of a region, rounded up, is an integer of moderate size. -/
theorem Small.abs_slack_le {B Z A : ℕ} {d : Stats Gen} (h : d.Small B Z) (hR : R.total ≤ 1) (hB : B < N) (hA : A ≤ N)
    (hf : f ≤ N) (ha : a ≤ N) (hG : Fintype.card (Gen × Bool) + 5 ≤ N) (hZ : 0 < Z) :
    |⌈d.slack R A f a⌉| ≤ (N ^ 5 * Z : ℕ) := by
  have round {x : ℝ} {M : ℕ} (h : |x| ≤ M) : |⌈x⌉| ≤ M :=
    abs_le.2 ⟨(Int.cast_le (R := ℝ)).1 (by push_cast; exact (abs_le.1 h).1.trans (Int.le_ceil x)),
      Int.ceil_le.2 (by simpa using (abs_le.1 h).2)⟩
  have excess : |R.excess d.counters| ≤ (N * Z : ℕ) :=
    (R.abs_excess_le (h.counters.mono (Nat.mul_le_mul_right Z hB.le))).trans (mul_le_of_le_one_left (by positivity) hR)
  have potential : d.potential f a ≤ N * N + N ^ 3 + N * N ^ 3 := by
    unfold Stats.potential
    gcongr
    exacts [h.size_le.trans hB.le, h.work_le.trans (Nat.pow_le_pow_left hB.le 3), h.traffic_le hB (by omega)]
  have total : A * f ^ 2 + f * (N * Z) + d.potential f a ≤ N ^ 5 * Z := by
    have power {k} (hk : k ≤ 4) := Nat.pow_le_pow_right (show 0 < N by omega) hk
    calc _ ≤ N * N ^ 2 + N * (N * Z) + (N * N + N ^ 3 + N * N ^ 3) := by gcongr
      _ ≤ _ := by
        linarith only [@power 2 (by omega), @power 3 (by omega), Nat.mul_le_mul_right Z (@power 2 (by omega)),
          Nat.le_mul_of_pos_right (N ^ 4) hZ, Nat.mul_le_mul_right (N ^ 4 * Z) (le_add_self.trans hG)]
  refine round (le_trans ((abs_sub _ _).trans ?_) (Nat.cast_le.2 total))
  rw [Nat.cast_add, Nat.abs_cast, Nat.cast_add, Nat.cast_mul f]
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl
  · rw [abs_of_nonneg (by positivity)]
    simp
  · rw [abs_mul, Nat.abs_cast]
    gcongr

end ThresholdCircuits.Stats
