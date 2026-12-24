import EvaluationWithoutOT.Coin.Draws
import EvaluationWithoutOT.Background.Conditioning

/-!
# A cheater does not know when to quit

These are Steps 2 and 3 of Proposition 8.2, with only the dealer in view. The honest party has the role `j`. It enters
`r` phases, where `r` is up to the cheater, and outputs its backup bit of the last one.

Compare the session with an *idle* one, in which `τ` never comes and nothing leaks. The cheater acts alike in both until
`τ`, unless there is a leak by then. So he gains only if he stops the honest party just short of `τ`, which he cannot
foresee.
-/

noncomputable section
namespace EvaluationWithoutOT.Coin
open Classical Dealer Finset Function

variable (d : Dealer) (j : Role)

/-- Some leak occurs by the phase `v`. -/
def LeaksBy (v : ℕ) (x : Session) : Prop := ∃ l < d.levels, ∃ e < d.groups, x (.leak l e) ≤ v

/-- The two sessions look the same to the cheater as long as the honest party has not entered the phase `v`. -/
structure Alike (v : ℕ) (x y : Session) : Prop where
  tags : ∀ i, x (.tag i) = y (.tag i)
  own : ∀ w ≤ v, backup x (!j) w = backup y (!j) w
  past : ∀ w, w + 1 < v → backup x j w = backup y j w
  time : v ≤ x .time ∧ v ≤ y .time
  quiet : ¬LeaksBy d v x ∧ ¬LeaksBy d v y

/-- Whether the honest party enters a phase depends only on what the cheater has seen before. -/
def IsStoppingTime (r : Session → ℕ) : Prop :=
  ∀ v ≤ d.W, ∀ x y, Alike d j v x y → min (r x) (v + 1) = min (r y) (v + 1)

/-- The cheater wants the output `c`. -/
def gain (c b : Bool) : ℝ := if b = c then 1 / 2 else -1 / 2

/-- His gain if the honest party enters `r` phases. If it enters none, it tosses a coin of its own. -/
def gainAfter (c : Bool) (r : ℕ) (x : Session) : ℝ := if r = 0 then 0 else gain c (backup x j (r - 1))

/-- The bound on the bias: `2 / W` for hitting `τ`, and `1024 / W` for each leak. -/
def unfairness : ℝ := (2 + 1024 * (d.levels * d.groups)) / d.W

/-- The session with the same tags and coins, in which `τ` never comes and nothing leaks. -/
def idle (x : Session) : Session
  | .time | .leak _ _ => d.W + 1
  | .outcome => 0
  | a => x a

/-- The idle session, with the outcome as the cheater's backup bit of the phase `u`. -/
def idleAt (u : ℕ) (x : Session) : Session := idle d (update x (.coin (!j) u) (x .outcome))

variable {d j} {r : Session → ℕ} {u v : ℕ} {x y : Session}

theorem gain_range (c b : Bool) : -1 / 2 ≤ gain c b ∧ gain c b ≤ 1 / 2 := by unfold gain; split_ifs <;> norm_num

theorem gain_le_gain_add_one (c b b' : Bool) : gain c b ≤ gain c b' + 1 := by
  linarith [(gain_range c b).2, (gain_range c b').1]

theorem unfairness_nonneg (d : Dealer) : 0 ≤ unfairness d := by unfold unfairness; positivity

/-! ## The idle session -/

theorem Alike.mono (h : Alike d j v x y) (le : u ≤ v) : Alike d j u x y :=
  have later {x} : LeaksBy d u x → LeaksBy d v x := fun ⟨l, hl, e, he, h⟩ => ⟨l, hl, e, he, h.trans le⟩
  ⟨h.tags, fun w hw => h.own w (by omega), fun w hw => h.past w (by omega), h.time.imp le.trans le.trans,
    h.quiet.imp (mt later) (mt later)⟩

theorem idle_quiet (le : v ≤ d.W) : ¬LeaksBy d v (idle d x) := fun ⟨_, _, _, _, h⟩ => by simp only [idle] at h; omega

theorem backup_idle (le : v ≤ d.W) (i : Role) : backup (idle d x) i v = decide (x (.coin i v) = 1) :=
  ite_eq_left (Nat.lt_succ_of_le le)

/-- The cheater has seen neither his own future coins nor the honest party's latest ones. -/
theorem alike_idle (le : v ≤ d.W) (i : Role) (w b : ℕ) (unseen : if i = j then v ≤ w + 1 else v < w) :
    Alike d j v (idle d (update x (.coin i w) b)) (idle d x) := by
  refine ⟨by simp [idle], fun w' hw => ?_, fun w' hw => ?_, by simp only [idle]; omega, idle_quiet le, idle_quiet le⟩
  all_goals
    rw [backup_idle (by omega), backup_idle (by omega), update_of_ne]
    rintro ⟨⟩
    simp at unseen
    omega

theorem alike_zero (time : 0 < x .time) (quiet : ¬LeaksBy d 0 x) : Alike d j 0 x (idle d x) where
  tags _ := rfl
  own w hw := by rw [backup_idle (by omega)]; simp [backup, show w < x .time by omega]
  past := by simp
  time := by simp
  quiet := ⟨quiet, idle_quiet (Nat.zero_le _)⟩

/-- **The coupling.** If nothing leaks, the session looks idle until the honest party enters the phase `τ`. -/
theorem alike_idleAt (le : u ≤ d.W) (time : x .time = u) (quiet : ¬LeaksBy d u x) : Alike d j u x (idleAt d j u x) where
  tags := by simp [idleAt, idle]
  own w hw := by
    rw [idleAt, backup_idle (by omega)]
    rcases hw.lt_or_eq with lt | rfl
    · simp [backup, time, lt, lt.ne]
    · simp [backup, time]
  past w hw := by rw [idleAt, backup_idle (by omega)]; simp [backup, time, show w < u by omega]
  time := by simp only [idleAt, idle]; omega
  quiet := ⟨quiet, idle_quiet le⟩

/-- The cheater cannot tell the outcome from one more backup bit of his own. -/
theorem pr_idleAt (le : u ≤ d.W) (E : Session → Prop) :
    (d.service.sessionLaw.pr fun x => E (idleAt d j u x)) = d.service.sessionLaw.pr fun x => E (idle d x) := by
  rw [pr_redraw (a := .outcome) trivial, pr_redraw (a := .coin (!j) u) le]
  refine Law.ex_congr _ fun x => (bitLaw (1 / 2)).pr_congr fun b => Eq.to_iff (congrArg E (funext fun a => ?_))
  cases a <;> simp [idleAt, idle, update_apply]

/-! ## Leakage is unlikely before `τ` (Step 2) -/

/-- The leaks are independent of the idle session. -/
theorem pr_idle_leak (u : ℕ) (E : Session → Prop) : (d.service.sessionLaw.pr fun x => E (idle d x) ∧ LeaksBy d u x) ≤
    (d.service.sessionLaw.pr fun x => E (idle d x)) * (d.levels * d.groups * d.leakProb u) := by
  have union := d.service.sessionLaw.pr_exists_mem_le_card_mul (range d.levels ×ˢ range d.groups)
    (E := fun i (x : Session) => x (.leak i.1 i.2) ≤ u) (p := d.leakProb u) fun i hi =>
      ((d.pr_cell (a := .leak i.1 i.2) (by simpa [Visible] using hi) (· ≤ u)).trans (d.pr_leakLaw u)).le
  rw [d.indep.pr_and (T := {a | ∀ l e, a ≠ .leak l e})]
  · refine mul_le_mul_of_nonneg_left (le_trans (Law.pr_mono _ ?_) (union.trans_eq (by simp))) (Law.pr_nonneg ..)
    exact fun x ⟨l, hl, e, he, h⟩ => ⟨(l, e), by simp [hl, he], h⟩
  · exact fun x y e => congrArg E (funext fun a => by cases a <;> first | rfl | exact e _ (by simp))
  · exact fun x y e => by simp only [LeaksBy, fun l i => e (.leak l i) fun h => h l i rfl]

theorem quiet_at_start (possible : x ∈ d.service.sessionLaw.support) : ¬LeaksBy d 0 x :=
  Law.pr_eq_zero_iff.1
    (le_antisymm (by simpa [leakProb] using pr_idle_leak (d := d) 0 fun _ => True) (Law.pr_nonneg ..)) x possible

/-- The probability of a value of `τ` is about proportional to the number of phases that remain. -/
theorem timeProb_le_remaining (lt : u < d.W) : timeProb d u ≤ 2 * ((d.W - (u + 1) : ℕ) + 1) / d.W ^ 2 := by
  rw [timeProb, survival, survival, show d.W - u = d.W - (u + 1) + 1 by omega, div_pow, div_pow, ← sub_div,
    Nat.cast_succ]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem timeProb_le (lt : u < d.W) : timeProb d u ≤ 2 / d.W := by
  have pos : (0 : ℝ) < d.W := Nat.cast_pos.2 d.W_pos
  have left : ((d.W - (u + 1) : ℕ) : ℝ) + 1 ≤ d.W := by exact_mod_cast (by omega : d.W - (u + 1) + 1 ≤ d.W)
  exact (timeProb_le_remaining lt).trans ((div_le_div_iff₀ (by positivity) pos).2 (by nlinarith))

/-- A late `τ` is unlikely. That makes up for the leaks, which grow likelier towards the end. -/
theorem timeProb_mul_leakProb_le (lt : u < d.W) : timeProb d u * d.leakProb (u + 1) ≤ 1024 / d.W / d.W := by
  have pos : (0 : ℝ) < d.W := Nat.cast_pos.2 d.W_pos
  rw [leakProb, ite_eq_right u.succ_ne_zero]
  refine (mul_le_mul (timeProb_le_remaining lt) (min_le_right ..) (le_min zero_le_one (by positivity))
    (by positivity)).trans_eq ?_
  field_simp
  norm_num

/-! ## The cheater cannot predict `τ` (Step 3) -/

/-- There is nothing to gain from a fair bit that one has not seen. -/
theorem ex_gain_unseen {a : Addr} (h : d.Visible d.levels a) (fair : d.cellLaw a = bitLaw (1 / 2)) (c : Bool)
    {E : Session → Prop} [DecidablePred E] (unseen : ∀ x b, E (update x a b) ↔ E x) :
    (d.service.sessionLaw.ex fun x => if E x then gain c (x a = 1) else 0) = 0 := by
  rw [ex_redraw h, fair]
  refine (Law.ex_congr _ fun x => ?_).trans (Law.ex_const _ 0)
  by_cases e : E x
  · simp only [unseen, e, ite_true, update_self, gain, Law.ex_ite]
    rw [pr_bitLaw (by norm_num) (by norm_num)]
    cases c <;> norm_num
  · simp [unseen, e]

namespace IsStoppingTime

variable (d j r) in
/-- The gain when `τ = u`, if the cheater acts as in the idle session and a party that is stopped just short of `τ` is
given the outcome all the same. -/
def fairGain (c : Bool) (u : ℕ) (x : Session) : ℝ :=
  if u ≤ r (idle d x) then gain c (x .outcome = 1) else if r (idle d x) = 0 then 0
  else gain c (x (.coin j (r (idle d x) - 1)) = 1)

/-- In that game the honest party always outputs a bit that the cheater had not seen when he made up his mind. -/
theorem ex_fairGain (h : IsStoppingTime d j r) (c : Bool) (le : u < d.W) :
    d.service.sessionLaw.ex (fairGain d j r c (u + 1)) = 0 := by
  have sum (x) : fairGain d j r c (u + 1) x = (if u + 1 ≤ r (idle d x) then gain c (x .outcome = 1) else 0) +
      ∑ v ∈ range u, if r (idle d x) = v + 1 then gain c (x (.coin j v) = 1) else 0 := by
    unfold fairGain
    rcases r (idle d x) with _ | n
    · simp
    · by_cases le : u ≤ n
      · simp [le, Nat.not_lt.2 le]
      · simp [le, Nat.not_le.1 le]
  rw [Law.ex_congr _ sum, Law.ex_add, Law.ex_sum, ex_gain_unseen (a := .outcome) trivial rfl, zero_add]
  · refine sum_eq_zero fun v hv => ?_
    have lt := mem_range.1 hv
    refine ex_gain_unseen (a := .coin j v) (show v ≤ d.W by omega) rfl c fun x b => ?_
    have := h (v + 1) (by omega) _ _ (alike_idle (x := x) (by omega) j v b (by simp))
    omega
  · intro x b
    rw [show idle d (update x .outcome b) = idle d x from funext fun a => by cases a <;> simp [idle]]

/-- The true gain is the fair one, unless the cheater stops just short of `τ` or a leak comes in time. -/
theorem gainAfter_le (h : IsStoppingTime d j r) (c : Bool) (le : u < d.W) (time : x .time = u + 1)
    (start : ¬LeaksBy d 0 x) :
    gainAfter j c (r x) x ≤ fairGain d j r c (u + 1) x + (if r (idleAt d j (u + 1) x) = u + 1 then 1 else 0) +
      if 0 < r (idle d x) ∧ LeaksBy d (u + 1) x then 1 else 0 := by
  -- How far the cheater acts alike in the three sessions.
  have first := h 0 (Nat.zero_le _) _ _ (alike_zero (by omega) start)
  have before := h u le.le (idleAt d j (u + 1) x) _ (alike_idle le.le (!j) (u + 1) (x .outcome) (by simp))
  have upToTime (quiet : ¬LeaksBy d (u + 1) x) := h (u + 1) le _ _ (alike_idleAt le time quiet)
  unfold gainAfter fairGain
  generalize r (idleAt d j (u + 1) x) = r' at *
  generalize r (idle d x) = r₀ at *
  by_cases none : r₀ = 0
  · simp [none, show r x = 0 by omega, show r' = 0 by omega]
  rw [ite_eq_right (by omega : r x ≠ 0), ite_eq_right none]
  by_cases lucky : r' = u + 1 ∨ 0 < r₀ ∧ LeaksBy d (u + 1) x
  · have near := gain_le_gain_add_one c (backup x j (r x - 1))
    rcases lucky with lucky | lucky <;> rw [ite_eq_left lucky] <;> split_ifs <;>
      linarith [near (x .outcome = 1), near (x (.coin j (r₀ - 1)) = 1)]
  -- Otherwise the honest party has the same bit in both games.
  obtain ⟨missed, quiet⟩ := not_or.1 lucky
  specialize upToTime fun leak => quiet ⟨by omega, leak⟩
  rw [ite_eq_right missed, ite_eq_right quiet]
  split_ifs with late
  · simp [backup, time, show ¬r x - 1 < u + 1 by omega]
  · simp [backup, time, show r x = r₀ by omega, show r₀ - 1 < u + 1 by omega]

/-- Given `τ = u + 1`, the mean gain is at most the probability of stopping just short of `τ`, plus that of a leak. -/
theorem ex_gainAfter_given (h : IsStoppingTime d j r) (c : Bool) (lt : u < d.W) :
    (d.service.sessionLaw.ex fun x => gainAfter j c (r (update x .time (u + 1))) (update x .time (u + 1))) ≤
      (d.service.sessionLaw.pr fun x => r (idle d x) = u + 1) +
        (d.service.sessionLaw.pr fun x => 0 < r (idle d x)) * (d.levels * d.groups * d.leakProb (u + 1)) := by
  -- Nothing on the right of `gainAfter_le` looks at the cell of `τ`.
  have sameIdle (x : Session) : idle d (update x .time (u + 1)) = idle d x := funext fun a => by cases a <;> simp [idle]
  have sameIdleAt (x : Session) : idleAt d j (u + 1) (update x .time (u + 1)) = idleAt d j (u + 1) x := by
    simp only [idleAt, update_comm (a := Addr.time) (b := .coin (!j) (u + 1)) nofun, sameIdle,
      update_of_ne (a := Addr.outcome) (a' := .time) nofun]
  have sameLeaks (v x) : LeaksBy d v (update x .time (u + 1)) ↔ LeaksBy d v x := by simp [LeaksBy]
  have sameGain (x) : fairGain d j r c (u + 1) (update x .time (u + 1)) = fairGain d j r c (u + 1) x := by
    simp [fairGain, sameIdle]
  refine (Law.ex_mono_support _ fun x possible =>
    h.gainAfter_le c lt (update_self ..) (mt (sameLeaks 0 x).1 (quiet_at_start possible))).trans ?_
  simp only [sameGain, sameLeaks, sameIdleAt, sameIdle, Law.ex_add, ← Law.pr_eq]
  rw [h.ex_fairGain c lt, zero_add, pr_idleAt lt (r · = u + 1)]
  exact add_le_add le_rfl (pr_idle_leak _ (0 < r ·))

/-- **The dealer is fair,** whenever the cheater quits. The bound is proportional to the probability that the session is
used at all, so that it can be added up over many sessions. -/
theorem fair (h : IsStoppingTime d j r) (c : Bool) :
    (d.service.sessionLaw.ex fun x => gainAfter j c (r x) x) ≤ unfairness d * d.service.sessionLaw.pr (0 < r ·) := by
  have entered : d.service.sessionLaw.pr (0 < r ·) = d.service.sessionLaw.pr fun x => 0 < r (idle d x) :=
    Law.pr_congr_support _ fun x possible => by
      have := h 0 (Nat.zero_le _) _ _ (alike_zero (time_range possible).1 (quiet_at_start possible))
      omega
  rw [entered, ex_by_time]
  set used := d.service.sessionLaw.pr fun x => 0 < r (idle d x)
  let stops (u : ℕ) := d.service.sessionLaw.pr fun x => r (idle d x) = u + 1
  have stopsOnce : ∑ u ∈ range d.W, stops u ≤ used := sum_pr_eq_succ_le _ (fun x => r (idle d x)) _
  have pos : (0 : ℝ) < d.W := Nat.cast_pos.2 d.W_pos
  have nonneg : 0 ≤ used * (d.levels * d.groups) := mul_nonneg (Law.pr_nonneg ..) (by positivity)
  calc _ ≤ ∑ u ∈ range d.W, timeProb d u * (stops u + used * (d.levels * d.groups * d.leakProb (u + 1))) :=
        sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (h.ex_gainAfter_given c (mem_range.1 hu)) (timeProb_nonneg u)
    _ ≤ ∑ u ∈ range d.W, (2 / d.W * stops u + used * (d.levels * d.groups) * (1024 / d.W / d.W)) := by
        refine sum_le_sum fun u hu => ?_
        linarith [mul_le_mul_of_nonneg_right (timeProb_le (mem_range.1 hu)) (show 0 ≤ stops u from Law.pr_nonneg ..),
          mul_le_mul_of_nonneg_left (timeProb_mul_leakProb_le (mem_range.1 hu)) nonneg]
    _ ≤ 2 / d.W * used + d.W * (used * (d.levels * d.groups) * (1024 / d.W / d.W)) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        gcongr
    _ = _ := by unfold unfairness; field_simp

end IsStoppingTime
end EvaluationWithoutOT.Coin
