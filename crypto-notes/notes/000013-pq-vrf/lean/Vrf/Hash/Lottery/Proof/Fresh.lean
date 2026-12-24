import Common.Tools.OracleTable
import Vrf.Hash.Lottery.Proof.Round
import Vrf.Hash.Lottery.Proof.Run
/-! # The schedule on independent draws -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Function
namespace Terms
variable (T : Terms) {s : State}
/-- The run on fresh gaps from ν and fresh uniform outputs. -/
def fresh (ν : PMF ℕ) (s : State) : PMF (List Candidate) := T.run (fun _ => ν) (fun _ => unif Node) T.slots s
/-- What follows the gap g. -/
def after (ν : PMF ℕ) (s : State) (g : ℕ) : PMF (List Candidate) := match T.lands s g with
  | some t => (unif Node).bind fun y => (T.fresh ν (T.next s g)).map (⟨t, s.spent, y⟩ :: ·)
  | none => T.fresh ν (T.next s g)
theorem fresh_eq (ν : PMF ℕ) (s : State) : T.fresh ν s = if s.slot < T.slots then ν.bind (T.after ν s) else .pure [] := by
  rw [fresh, run]; rfl
theorem after_min (ν : PMF ℕ) (s : State) (g : ℕ) : T.after ν s (min g (T.ends s - s.slot)) = T.after ν s g := by
  unfold after; rw [lands_min, next_min]
theorem wends_le (h : s.slot < T.slots) : T.wends s ≤ T.slots :=
  (Nat.mul_le_mul_right _ (T.window_lt h)).trans_eq (Nat.div_mul_cancel T.cuts.1)
theorem ends_sub (s : State) : T.ends s - s.slot ≤ T.epoch := by
  have := Nat.div_mul_le_self s.slot T.epoch; unfold ends; rw [Nat.add_mul]; omega
theorem le_of_fresh {ν : PMF ℕ} {l} (h : l ∈ (T.fresh ν s).support) : ∀ c ∈ l, s.slot ≤ c.slot := by
  induction hn : T.slots - s.slot using Nat.strong_induction_on generalizing s l with | _ n ih =>
  rw [fresh_eq] at h
  split_ifs at h with k
  · obtain ⟨g, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    have lt := T.lt_next s g
    have ih {l} (h : l ∈ (T.fresh ν (T.next s g)).support) c (hc : c ∈ l) := lt.le.trans (ih _ (by omega) h rfl c hc)
    unfold after at h
    split at h
    · next t e =>
      obtain ⟨y, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨l', h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      have := T.lands_eq.1 e
      simpa using ⟨by omega, ih h'⟩
    · exact ih h
  · simp_all
/-- Each pass costs one slip. -/
theorem fresh_close (s : State) : statDist (T.fresh ((unif Node).map T.gap) s) (T.fresh T.geometric s) ≤ (T.slots - s.slot : ℕ) * T.slip := by
  induction hn : T.slots - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [fresh_eq, fresh_eq]
  split_ifs with k
  · have e (ν ν' : PMF ℕ) : ν.bind (T.after ν' s) = (ν.map (min · (T.ends s - s.slot))).bind (T.after ν' s) := by
      rw [PMF.bind_map]; exact congrArg _ (funext fun g => (T.after_min ν' s g).symm)
    rw [e, e T.geometric, PMF.map_comp]
    refine (statDist_bind_le_add _ _ (ε := (n - 1 : ℕ) * T.slip) fun g _ => ?_).trans ?_
    · have lt := T.lt_next s g
      have := (ih _ (by omega) (T.next s g) rfl).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (show _ ≤ n - 1 by omega)) T.slip_nonneg)
      unfold after; split
      · exact statDist_bind_right _ fun y _ => (statDist_map ..).trans this
      · exact this
    · have := T.gap_close _ (T.ends_sub s)
      rw [Nat.cast_sub (by omega), sub_mul]; simp only [Nat.cast_one, one_mul]
      exact (add_le_add_left this _).trans (by linarith)
  · simpa using mul_nonneg (Nat.cast_nonneg _) T.slip_nonneg

/-! ## Geometric gaps give independent trials -/
theorem mean_geometric (φ : ℕ → ENNReal) :
    mean T.geometric φ = .ofReal T.cap.real * φ 0 + .ofReal T.q * mean T.geometric fun g => φ (g + 1) := by
  have := T.p_pos; have := T.q_pos
  unfold mean
  rw [tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  simp only [geometric_apply, pow_zero, one_mul, ← mul_assoc]
  congr 2; funext g
  rw [← ENNReal.ofReal_mul (by positivity), pow_succ]; congr 2; ring
theorem pick_full {t n : ℕ} (h : T.m ≤ n) (l : List (Option Node)) : T.pick t n l = [] := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => cases a <;> simp [pick, ih, not_lt.2 h]
/-- The windows from w on. -/
def later (w : ℕ) : PMF (List Candidate) := List.flatten <$>
  (List.range' w (T.slots / T.window - w)).mapM fun w => T.pick (w * T.window) 0 <$> T.trials T.window
/-- k trials from the slot t on, and then the windows from w on. -/
def rest (t n k w : ℕ) : PMF (List Candidate) := (T.trials k).bind fun l => (T.later w).map (T.pick t n l ++ ·)
theorem trials_succ (k : ℕ) : T.trials (k + 1) = T.trial.bind fun v => (T.trials k).map (v :: ·) := by
  rw [trials, List.replicate_succ, List.mapM_cons]; rfl
theorem rest_zero (t n w) : T.rest t n 0 w = T.later w := by
  rw [rest, show T.trials 0 = .pure [] from rfl, PMF.pure_bind]; exact PMF.map_id _
theorem rest_full {n} (h : T.m ≤ n) (t k w) : T.rest t n k w = T.later w := by
  simp only [rest, T.pick_full h, List.nil_append]; rw [PMF.bind_const]; exact PMF.map_id _
theorem mean_rest {n} (h : n < T.m) (t k w φ) : mean (T.rest t n (k + 1) w) φ = .ofReal T.cap.real *
    mean (unif Node) (fun y => mean (T.rest (t + 1) (n + 1) k w) fun l => φ (⟨t, n, y⟩ :: l)) + .ofReal T.q * mean (T.rest (t + 1) n k w) φ := by
  simp only [rest, trials_succ, mean_bind, mean_map, mean_trial, pick, if_pos h, List.cons_append]
theorem later_eq (w : ℕ) : T.later w = if w < T.slots / T.window then T.rest (w * T.window) 0 T.window (w + 1) else .pure [] := by
  unfold rest later
  split_ifs with h
  · rw [show T.slots / T.window - w = T.slots / T.window - (w + 1) + 1 by omega, List.range'_succ, List.mapM_cons]
    simp only [map_bind, bind_map_left, map_pure, List.flatten_cons]
    refine congrArg _ (funext fun l => ?_)
    show PMF.bind _ _ = PMF.map _ (PMF.map _ _); rw [PMF.map_comp]; rfl
  · rw [show T.slots / T.window - w = 0 by omega]; exact map_pure ..
theorem fresh_rest (hs : s.spent < T.m) : T.fresh T.geometric s =
    if s.slot < T.slots then T.rest s.slot s.spent (T.wends s - s.slot) (s.slot / T.window + 1) else .pure [] := by
  induction hn : T.slots - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [fresh_eq]
  split_ifs with k
  swap; · rfl
  have a := T.lt_ends s; have b := T.ends_le s; have c := T.wends_le k; have m0 := T.places.1
  have jump : T.fresh T.geometric (T.start (s.slot / T.window + 1)) = T.later (s.slot / T.window + 1) := by
    rw [ih _ (by unfold wends at *; simp; omega) m0 rfl, later_eq, start_window]
    have : (T.start (s.slot / T.window + 1)).slot < T.slots ↔ s.slot / T.window + 1 < T.slots / T.window := by
      rw [start_slot]; conv_lhs => rw [← Nat.div_mul_cancel T.cuts.1]
      exact Nat.mul_lt_mul_right T.window_pos
    simp only [this, wends, start_window]
    simp only [start_slot, start_spent, Nat.add_mul (s.slot / T.window + 1), Nat.one_mul, Nat.add_sub_cancel_left]
  have step (j) (hj : j < T.m) (h : s.slot + 1 < T.wends s) : T.fresh T.geometric ⟨s.slot + 1, j⟩ =
      T.rest (s.slot + 1) j (T.wends s - s.slot - 1) (s.slot / T.window + 1) := by
    have w := T.window_eq (Nat.le_succ _) h
    rw [ih _ (by dsimp only; omega) hj rfl, if_pos (by dsimp only; omega)]
    simp only [wends, w, Nat.sub_sub]
  have hit : T.fresh T.geometric (T.next s 0) = T.rest (s.slot + 1) (s.spent + 1) (T.wends s - s.slot - 1) (s.slot / T.window + 1) := by
    rcases T.next_cases s 0 with h | h | h
    · rw [h.1, jump]
      rcases (by simpa [a] using h.2 : s.spent + 1 = T.m ∨ s.slot + 1 = T.wends s) with h | h
      · rw [rest_full _ h.ge]
      · rw [show T.wends s - s.slot - 1 = 0 by omega, rest_zero]
    · rw [h.1]; exact step _ (by omega) h.2.2.1
    · omega
  have miss : T.geometric.bind (fun g => T.after T.geometric s (g + 1)) =
      T.rest (s.slot + 1) s.spent (T.wends s - s.slot - 1) (s.slot / T.window + 1) := by
    by_cases d : s.slot + 1 < T.ends s
    · rw [← step _ hs (by omega), fresh_eq, if_pos (by dsimp only; omega)]
      refine congrArg _ (funext fun g => ?_)
      have l : T.lands s (g + 1) = T.lands ⟨s.slot + 1, s.spent⟩ g := by
        simp only [lands, T.epoch_eq (Nat.le_succ _) d, Nat.add_assoc, Nat.add_comm 1 g]
      have : T.next s (g + 1) = T.next ⟨s.slot + 1, s.spent⟩ g := by
        simp only [next, l, T.epoch_eq (Nat.le_succ _) d, T.window_eq (Nat.le_succ _) (d.trans_le b)]
      simp only [after, l, this]
    · have this (g : ℕ) : T.after T.geometric s (g + 1) = T.rest (s.slot + 1) s.spent (T.wends s - s.slot - 1) (s.slot / T.window + 1) := by
        simp only [after, T.lands_none.2 (show T.ends s ≤ s.slot + (g + 1) by omega)]
        rcases T.next_cases s (g + 1) with h | h | h
        · have := h.2; rw [if_neg (by omega)] at this
          rw [h.1, jump, show T.wends s - s.slot - 1 = 0 by omega, rest_zero]
        · omega
        · rw [h.1, show T.ends s = s.slot + 1 by omega]; exact step _ hs (by omega)
      simp only [this]; exact PMF.bind_const ..
  refine ext_mean fun φ => ?_
  rw [show T.wends s - s.slot = T.wends s - s.slot - 1 + 1 by omega, T.mean_rest hs, ← hit, ← miss, mean_bind, mean_geometric, mean_bind]
  simp only [after, T.lands_eq.2 (show s.slot + 0 < T.ends s ∧ s.slot = s.slot + 0 from ⟨a, rfl⟩), mean_bind, mean_map]
theorem lottery_eq : T.fresh T.geometric (T.start 0) = T.lottery := by
  have := T.size.1
  rw [T.fresh_rest T.places.1, if_pos (by simpa), lottery, List.range_eq_range']
  have e := T.later_eq 0
  rw [if_pos (Nat.div_pos (Nat.le_of_dvd this T.cuts.1) T.window_pos)] at e
  simpa [wends, later] using e.symm

/-! ## Oracles that are read once -/
theorem lazy_map' {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : α → β) (p : Prog Z V α) (t) :
    lazy ν (f <$> p) t = (lazy ν p t).map f := by
  show lazy ν (p.bind fun a => .ret (f a)) t = _
  induction p generalizing t with
  | ret a => exact (PMF.pure_map ..).symm
  | draw p k ih => simp only [Prog.bind, lazy, ih, PMF.map_bind]
  | ask x k ih => simp only [Prog.bind, lazy]; split <;> simp only [ih, PMF.map_bind]
theorem upd_ne {Z : Type} {V : Z → Type} {t : (z : Z) → V z} {z z' : Z} {v} (h : z' ≠ z) : update t z v z' = t z' := update_of_ne h ..
theorem lazy_new {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z} (k : V z → Prog Z V α) {t} (h : t z = none) :
    lazy ν (.ask z k) t = (ν z).bind fun v => lazy ν (k v) (update t z (some v)) := by rw [lazy, h]
theorem exact_from (a β) (s : State) (hs : s.spent < T.m) (t) (ht : ∀ s', s'.slot < T.slots → s'.spent < T.m → s = s' ∨ T.Later s s' →
      t (.inl (T.input a β false s')) = none ∧ t (.inr (T.input a β true s')) = none) :
    let V := Two (fun _ : T.shape.Pos × Draw => ℕ) fun _ : T.shape.Pos × Draw => Node
    lazy (V := V) (fun | .inl _ => T.geometric | .inr _ => unif Node)
      (T.run (fun s => call (R := V) (.inl (T.input a β false s))) (fun s => call (R := V) (.inr (T.input a β true s))) T.slots s) t =
      T.fresh T.geometric s := by
  intro V
  induction hn : T.slots - s.slot using Nat.strong_induction_on generalizing s t with | _ n ih =>
  rw [fresh_eq, run]
  split_ifs with k
  swap; · rfl
  have ne {g s'} (v) (h1 : s'.slot < T.slots) (h2 : s'.spent < T.m) (h : T.next s g = s' ∨ T.Later (T.next s g) s') :
      T.Later s s' ∧ T.input a β v s' ≠ T.input a β v s := by
    have l : T.Later s s' := h.elim (fun e => e ▸ T.later_next s g) fun l => (T.later_next s g).trans T l
    exact ⟨l, fun e => l.ne T h1 hs h2 (congrArg Prod.fst e).symm (congrArg (·.2.epoch) e).symm⟩
  refine (lazy_new _ _ (ht s k hs (.inl rfl)).1).trans (congrArg _ (funext fun g => ?_))
  have lt := T.lt_next s g
  show lazy _ (match T.lands s g with | some t => _ | none => _) _ = _
  unfold after
  cases T.lands s g with
  | none =>
    refine ih _ (by omega) _ (T.next_good hs g) _ (fun s' h1 h2 h => ?_) rfl
    rw [upd_ne (by simpa using (ne false h1 h2 h).2), upd_ne (by simp)]
    exact ht s' h1 h2 (.inr (ne false h1 h2 h).1)
  | some u =>
    refine (lazy_new _ _ (by rw [upd_ne (by simp), (ht s k hs (.inl rfl)).2])).trans
      (congrArg _ (funext fun y => (lazy_map' ..).trans (congrArg _ ?_)))
    refine ih _ (by omega) _ (T.next_good hs g) _ (fun s' h1 h2 h => ?_) rfl
    rw [upd_ne (by simp), upd_ne (by simpa using (ne false h1 h2 h).2),
      upd_ne (by simpa using (ne true h1 h2 h).2), upd_ne (by simp)]
    exact ht s' h1 h2 (.inr (ne false h1 h2 h).1)
end Terms
theorem exact : Exact := fun T a β =>
  (T.exact_from a β _ T.places.1 _ fun _ _ _ _ => ⟨rfl, rfl⟩).trans T.lottery_eq
end Vrf.Hash.Lottery
