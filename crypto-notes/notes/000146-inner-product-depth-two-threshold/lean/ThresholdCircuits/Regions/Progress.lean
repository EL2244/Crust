import ThresholdCircuits.Regions.Next

/-!
# The invariant of the stages

After `j` stages the regions still expand the original tiling, their tiles are as their labels say, and the total slack
is nonnegative. Moreover there are few labels, and everything else is within the bound for that stage. We show that one
more stage preserves all this.
-/

noncomputable section

namespace ThresholdCircuits.Tower.State

open Finset

variable {𝒯 : Tower} {n N : ℕ} {Top Ω I : Type}

/-- After `j` stages, everything is within its bound. -/
structure IsSmall (S : 𝒯.State n Top N Ω) (P : 𝒯.Setting N) (j : ℕ) : Prop where
  bound_eq : S.bound = P.bound j
  branch : Fintype.card S.Branch ≤ P.bound j
  child : Fintype.card S.Child ≤ P.bound j
  place : Fintype.card S.Place ≤ P.bound j
  checks : Fintype.card S.Check ≤ P.c * j
  labels : Fintype.card S.Label ≤ labelBound P.c N P.few
  stats : ∀ d, (S.stats d).Small (P.bound j) P.unit
  check_le : ∀ d k, |S.check d k| ≤ (P.bound j * (N ^ 5 * P.unit) : ℕ)

/-- **The invariant.** The regions `S` are what `j` stages, with the rounds `R`, make of the function `T`. -/
structure Progress (S : 𝒯.State n Top N Ω) (P : 𝒯.Setting N) (j : ℕ) (R : Rounds) (cells : Ω → I → ℕ)
    (T : (Top → Ω) → ℤ) (s m : ℕ) : Prop where
  expands : ∀ y, Expands R.count (T y) (fun t : S.Term => ∑ v, (S.stats (t.2 v).1).counters) (S.value y) 1
  layer : ∀ b, IsLayer P.code (S.cells cells) (S.bound * N) s (P.c ^ 3 * m) S.stats fun ω d => S.entry b d ω.1 ω.2
  slack : ∀ b d, S.Valid b d → -(Fintype.card (𝒯.V n) : ℝ) ≤ ∑ v, P.slack j R (S.stats (d v))
  small : S.IsSmall P j

variable {S : 𝒯.State (n + 1) Top N Ω} {P : 𝒯.Setting N} {j : Fin P.J} {R : Rounds}

/-! ## Everything stays small -/

namespace IsSmall

variable (h : S.IsSmall P j) {i : 𝒯.Colour}

include h

theorem span_le (d : S.History P j i) :
    Stats.span (fun c => S.stats (d.1 c)) (((P.routers j).router i).volume d.2) ≤ P.c ^ 3 * P.bound j :=
  P.large.span_le (P.bound_pos j) (fun _ => (h.stats _).length_le) (((P.routers j).works i).volume_le _)

theorem nextStats (d : S.History P j i) : (S.nextStats P j R d).Small (P.bound (j + 1)) P.unit := by
  have lt := P.bound_lt (j := j + 1) j.2
  have room : 2 * (P.c ^ 3 * P.bound j) ≤ P.bound (j + 1) := by
    linarith only [P.bound_succ j, P.large.dwarfs 3 (P.bound j), P.large.dwarfs 4 (P.bound j), P.bound_pos (j + 1)]
  have cube : P.c ≤ P.c ^ 3 := Nat.le_self_pow three_ne_zero _
  refine .next (fun _ => h.stats _) (P.large.fiber.trans cube) (h.span_le d) (by positivity)
    (P.pow_le_bound P.four_le j) (((P.routers j).costs i).bounded _) room (Nat.add_le_add_left ?_ _)
  have height : P.c * S.bound ≤ N := (Nat.mul_le_mul cube h.bound_eq.le).trans (by omega)
  calc _ ≤ N * N * N ^ 3 := by gcongr
    _ = _ := by ring

theorem nextCheck (rounds : P.IsRounds j R) (d : S.History P j i) (k) :
    |S.nextCheck P j R d k| ≤ (P.bound (j + 1) * (N ^ 5 * P.unit) : ℕ) := by
  have sum {f : 𝒯.Fiber → ℤ} (le : ∀ c, |f c| ≤ (P.bound j * (N ^ 5 * P.unit) : ℕ)) :
      |∑ c, f c| ≤ (P.bound (j + 1) * (N ^ 5 * P.unit) : ℕ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => le c).trans ?_)
    rw [← Nat.cast_sum, Nat.cast_le, sum_const, P.bound_succ, mul_assoc]
    exact Nat.mul_le_mul_right _ (P.large.fiber.trans (Nat.le_self_pow (by norm_num) _))
  obtain k | _ | i' := k
  · exact sum fun _ => h.check_le _ k
  · exact (rounds.next.abs_slack_le j.2 (h.nextStats d)).trans
      (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (P.bound_pos _)))
  · have use (i d) : S.use i d ≤ P.bound j * (N ^ 5 * P.unit) :=
      calc _ ≤ (S.stats d).traffic := Stats.trafficOn_le _
        _ ≤ N ^ 3 := (h.stats d).traffic_le (P.bound_lt j.2.le) (by have := P.large.gen; have := P.const_le; omega)
        _ ≤ N ^ 5 := Nat.pow_le_pow_right P.width_pos (by norm_num)
        _ ≤ _ := (Nat.le_mul_of_pos_right _ P.unit_pos).trans (Nat.le_mul_of_pos_left _ (P.bound_pos _))
    exact sum fun c => abs_le.2 (by have := use i (d.1 c); have := use i' (d.1 c); omega)

/-- However many histories there are, there are few summaries. -/
theorem card_summaries (rounds : P.IsRounds j R) : Fintype.card (S.summaries P j R) ≤ labelBound P.c N P.few := by
  have all {Q : _ → Prop} (hQ : ∀ i (d : S.History P j i), Q (S.summary P j R d)) : ∀ p ∈ S.summaries P j R, Q p :=
    fun p hp => let ⟨i, d, e⟩ := (S.mem_summaries P j R).1 hp; e ▸ hQ i d
  have cube : P.bound (j + 1) ^ 3 ≤ N ^ 6 * P.unit :=
    calc _ ≤ N ^ 3 := Nat.pow_le_pow_left (P.bound_lt j.2).le 3
      _ ≤ N ^ 6 := Nat.pow_le_pow_right P.width_pos (by norm_num)
      _ ≤ _ := Nat.le_mul_of_pos_right _ P.unit_pos
  refine (card_labels_le (n := (P.nextRounds j R).count) _ (all fun _ _ _ late => ite_eq_right late)
    (all fun _ d => (h.nextStats d).trim _)
    (all fun _ d k => (h.nextCheck rounds d k).trans (Nat.cast_le.2 (P.range_le j.2))) cube (P.counters_le j.2)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)
  have stages : j + 1 ≤ Nat.log 2 N := j.2.trans_le P.stages_le_log
  rw [Fintype.card_sum, Fintype.card_option]
  linarith only [h.checks, rounds.next.count_le, Nat.mul_le_mul_right (j + 1) P.large.router, P.large.gen, P.four_le,
    P.large.colour, Nat.mul_le_mul_left P.c stages, Nat.zero_le (P.c * j)]

theorem next (rounds : P.IsRounds j R) : (S.next P j R).IsSmall P (j + 1) := by
  have grows {a b : ℕ} (ha : a ≤ P.c) (hb : b ≤ P.bound j) : a * b + P.c ≤ P.bound (j + 1) := by
    linarith only [Nat.mul_le_mul ha hb, Nat.le_mul_of_pos_right P.c (P.bound_pos j), P.large.dwarfs 1 (P.bound j),
      Nat.mul_le_mul_right (P.bound j) (P.pow_le_pow (a := 2) (b := 5)), P.bound_succ j, P.large.pos]
  have history (p : S.summaries P j R) := (S.mem_summaries P j R).1 p.2
  exact {
    bound_eq := (congrArg _ h.bound_eq).trans (P.bound_succ j).symm
    branch := ((Fintype.card_prod ..).trans (mul_comm ..)).trans_le
      (le_self_add.trans (grows P.large.colour.le h.branch))
    child := (Fintype.card_prod ..).trans_le (le_self_add.trans (grows P.large.fiber h.child))
    place := Fintype.card_sum.trans_le
      ((add_le_add (Fintype.card_prod ..).le P.large.spot).trans (grows P.large.fiber h.place))
    checks := Fintype.card_sum.trans_le (add_le_add h.checks (Fintype.card_option.trans_le P.large.colour))
    labels := h.card_summaries rounds
    stats p := let ⟨_, d, e⟩ := history p; show p.1.1.Small _ _ from e ▸ (h.nextStats d).trim _
    check_le p := let ⟨_, d, e⟩ := history p; show ∀ k, |p.1.2 k| ≤ _ from e ▸ h.nextCheck rounds d }

end IsSmall

/-! ## The invariant is preserved -/

namespace Progress

variable {cells : Ω → I → ℕ} {T : (Top → Ω) → ℤ} {s m : ℕ} (h : S.Progress P j R cells T s m)

include h

/-- **A greedy stage has a nonnegative slack** in every term that is not zero. -/
theorem slack_nonneg {y : Top → Ω} {b : S.Branch × 𝒯.Colour} {B' : ℕ}
    {x : 𝒯.V n → Tile (S.History P j b.2) 𝒯.Gen (Bits N) B'}
    (nonzero : tileValue 𝒯.act
      (fun v => stageEntry _ S.bound (S.entries b.1) (𝒯.stageInput n b.2 (S.input y b.1) v)) x ≠ 0)
    (greedy : S.Greedy b (𝒯.oldLabels n b.2 fun v => (x v).1)) :
    0 ≤ ∑ v, P.slack (j + 1) (P.nextRounds j R) (S.nextStats P j R (x v).1) := by
  have tame := stage_tame (entry := S.entries b.1) (h.layer b.1) ((P.routers j).works b.2) nonzero
  have share := (Nat.mul_le_mul_right _ P.colours).trans greedy.share_le
  rw [𝒯.sum_oldLabels n _ _ (S.use b.2), 𝒯.sum_oldLabels n _ _ fun d => (S.stats d).traffic] at share
  have before := h.slack _ _ greedy.1
  rw [𝒯.sum_oldLabels n _ _ fun d => P.slack j R (S.stats d), ← Fintype.card_congr (𝒯.host n b.2)] at before
  have weight : 4 ^ j.1 ≤ (Fintype.card 𝒯.Fiber ^ j.1) ^ 2 := by
    rw [← pow_mul, pow_mul']
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left 𝒯.two_le_card_fiber 2) j
  have allowance : P.c ^ 3 * (j + 1) + (2 + 2 * P.c + 2 * P.c ^ 2) ≤ P.c ^ 3 * (j + 1 + 1) := by
    linarith only [P.large.dwarfs 1 1, P.large.dwarfs 2 1, P.large.pos]
  have precision : 4096 * P.c * 4 ^ j.1 * (P.c * S.bound * N) ≤ P.c ^ 3 * P.bound j * 4 ^ j.1 * N := by
    rw [h.small.bound_eq]
    linarith only [P.large.dwarfs 2 (P.bound j * 4 ^ j.1 * N)]
  have price := (mul_le_mul_of_nonneg_left (Nat.cast_le.2 precision) (P.routers j).rounds.total_nonneg).trans
    (P.routers j).price_le
  exact Stats.slack_next tame share ((Fintype.card_subtype _).trans_le (𝒯.card_colour _)) P.large.overhead
    𝒯.two_le_card_fiber (by positivity) weight allowance price before

open Classical in
/-- In each branch, the new regions refine the greedy terms of the old ones. -/
theorem refines (y : Top → Ω) (b : S.Branch × 𝒯.Colour) :
    Refines R.count (P.routers j).rounds.count
      (fun x : 𝒯.V (n + 1) → Tile S.Label 𝒯.Gen (Bits N) S.bound => ∑ w, (S.stats (x w).1).counters)
      (fun x => (if S.Greedy b fun w => (x w).1 then 1 else 0) *
        tileValue 𝒯.act (fun w => S.entries b.1 (S.input y b.1 w)) x)
      (fun x : 𝒯.V n → Tile (S.summaries P j R) 𝒯.Gen (Bits N) (P.c ^ 5 * S.bound) => ∑ v, (x v).1.1.1.counters)
      (fun x => (S.next P j R).value y (b, x)) (2 ^ N)⁻¹ := by
  have bound := h.small.bound_eq
  have works : ((P.routers j).router b.2).Works (𝒯.step b.2 ·) (P.routers j).rounds P.C₀ P.C (P.c * S.bound) := by
    rw [bound]
    exact (P.routers j).works b.2
  have stage := stage_refines (entry := S.entries b.1) (r := R.count) (a := 4 ^ j.1) P.large (h.layer b.1)
    (bound ▸ h.small.stats) works (bound ▸ P.bound_pos j) (bound ▸ P.bound_lt j.2.le)
    (h.small.labels.trans P.labels_le) (S.input y b.1) (fun d => if S.Greedy b d then 1 else 0)
    fun d => by split_ifs <;> simp
  refine stage.regroup le_rfl fun φ hφ => ?_
  -- Undo the merging of the labels, and compare the terms that are not zero.
  have merged := sum_collapse (B := P.c ^ 5 * S.bound) (act := 𝒯.act) (S.label P j R (i := b.2))
    (entry := fun v => stageEntry _ S.bound (S.entries b.1) (𝒯.stageInput n b.2 (S.input y b.1) v))
    fun d => φ (∑ v, (d v).1.1.counters) * (S.next P j R).test b d
  refine .trans (sum_congr rfl fun x _ => ?_) (merged.trans (sum_congr rfl fun x _ => ?_))
  · rw [Regions.value_eq, Int.cast_mul, mul_assoc]
    rfl
  rw [Int.cast_mul, ← mul_assoc]
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun nonzero => congrArg₂ _ (hφ _ _ fun r hr => ?_) ?_)
  · simp only [Finset.sum_apply]
    exact sum_congr rfl fun v _ => Counters.append_of_lt hr
  · have valid := (S.valid_next_iff P j R b fun v => (x v).1).trans <| and_iff_left_of_imp fun greedy => by
      exact_mod_cast (h.slack_nonneg (Int.cast_ne_zero.1 nonzero) greedy).trans (sum_le_sum fun v _ => Int.le_ceil _)
    split_ifs with greedy
    exacts [congrArg _ (ite_eq_left (valid.2 greedy)), congrArg _ (ite_eq_right (mt valid.1 greedy))]

/-- The new regions expand the same function. -/
theorem expands_next (y : Top → Ω) :
    Expands (P.nextRounds j R).count (T y)
      (fun t : (S.next P j R).Term => ∑ v, ((S.next P j R).stats (t.2 v).1).counters) ((S.next P j R).value y) 1 := by
  have : Nonempty 𝒯.Colour := Fintype.card_pos_iff.1 (Nat.zero_lt_of_lt P.colours)
  have branches : Fintype.card (S.Branch × 𝒯.Colour) ≤ 2 ^ N :=
    calc _ ≤ P.bound j * P.c ^ 5 := (Fintype.card_prod ..).trans_le
          (Nat.mul_le_mul h.small.branch (P.large.colour.le.trans (Nat.le_self_pow (by norm_num) _)))
      _ = P.bound (j + 1) := by rw [P.bound_succ, mul_comm]
      _ ≤ _ := ((P.bound_lt j.2).trans N.lt_two_pow_self).le
  have mass : Fintype.card (S.Branch × 𝒯.Colour) * (2 ^ N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast branches
  refine (Expands.refine ?_ (h.refines y) mass).equiv (Equiv.sigmaEquivProd _ _) (fun _ => rfl) fun _ => rfl
  exact S.expands_greedy (h.expands y)

/-- The new tiles are as their labels say. -/
theorem layer_next (rounds : P.IsRounds j R) (hs : P.size ≤ s) (hm : P.degree ≤ m) (b : S.Branch × 𝒯.Colour) :
    IsLayer P.code ((S.next P j R).cells cells) (P.c ^ 5 * S.bound * N) (s * P.growth) (P.c ^ 3 * m)
      (S.next P j R).stats fun ω d => (S.next P j R).entry b d ω.1 ω.2 := by
  classical
  have letter := P.letter.mono hs hm
  have s0 := letter.size_pos
  have N0 := P.width_pos
  have small := (h.small.next rounds).stats
  have costs := ((P.routers j).costs b.2).mono (H' := P.C * P.c ^ 3 * P.bound j * N * 4 ^ j.1)
    (le_of_eq (by unfold Setting.bound; ring)) hs hm le_rfl
  have span (d : 𝒯.Fiber → S.Label) (o : ((P.routers j).router b.2).Outcome) :=
    calc _ ≤ P.c ^ 3 * P.bound j := h.small.span_le (d, o)
      _ ≤ P.c ^ 5 * P.bound j := Nat.mul_le_mul_right _ P.pow_le_pow
      _ < N := P.bound_succ j ▸ P.bound_lt j.2
  have stage := isLayer_stage (r := R.count) (H' := P.c * S.bound * N) (B := S.bound) P.large (h.layer b.1) costs letter
    (by positivity) (h.small.bound_eq ▸ P.bound_lt j.2.le) P.const_le span
  have histories : Fintype.card (S.History P j b.2) ≤ labelBound P.c N P.few ^ P.c * P.count := by
    rw [Fintype.card_prod, Fintype.card_fun]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left h.small.labels _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos _)) P.large.fiber)) costs.card_le
  have merged := IsLayer.collapse (stats := fun p : S.summaries P j R => p.1.1) (H' := N * P.c + N) (S.label P j R)
    ⟨stage.short, stage.abs_le, stage.cheap⟩ (by positivity) (Nat.mul_pos (pow_pos P.large.pos 3) letter.degree_pos)
    (fun p => ⟨(small p).size_pos, (small p).work_pos⟩)
    (histories.trans (by rw [pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left P.labels_le _) P.count_le))
  refine (merged.comp (cells' := (S.next P j R).cells cells)
    (fun ω => (fun c => (fun a => ω.1 (c, a), fun a => ω.2 (.inl (c, a))), fun s => ω.2 (.inr s))) ?_).mono ?_ ?_
  · rintro (⟨c, p | p⟩ | p)
    exacts [.inl ⟨.inl ((c, p.1), p.2), fun _ => rfl⟩, .inl ⟨.inr (.inl (c, p)), fun _ => rfl⟩,
      .inl ⟨.inr (.inr p), fun _ => rfl⟩]
  · exact h.small.bound_eq ▸ P.height_le j
  · unfold Setting.growth
    linarith only [Nat.mul_le_mul_right (N ^ (P.c + 6) * s) histories, Nat.mul_pos s0 P.count_pos]

/-- **One more stage preserves the invariant.** -/
theorem next (rounds : P.IsRounds j R) (hs : P.size ≤ s) (hm : P.degree ≤ m) :
    (S.next P j R).Progress P (j + 1) (P.nextRounds j R) cells T (s * P.growth) m where
  expands := h.expands_next
  layer := h.layer_next rounds hs hm
  slack _ _ := S.slack_of_valid P j R
  small := h.small.next rounds

end Progress

end ThresholdCircuits.Tower.State
