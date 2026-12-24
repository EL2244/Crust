import Vrf.Hash.Proof.Schemes
import Vrf.Hash.Lottery.Proof.Gap
/-! # States and runs of the schedule -/
namespace Vrf.Hash.Lottery.Terms
open Common
variable (T : Terms) {s s' : State} {g t : ℕ}
/-- The end of the epoch and of the window. -/
def ends (s : State) : ℕ := (s.slot / T.epoch + 1) * T.epoch
def wends (s : State) : ℕ := (s.slot / T.window + 1) * T.window
theorem lt_ends (s : State) : s.slot < T.ends s := by
  have := Nat.lt_mul_div_succ s.slot T.epoch_pos; rwa [Nat.mul_comm] at this
theorem lt_wends (s : State) : s.slot < T.wends s := by
  have := Nat.lt_mul_div_succ s.slot T.window_pos; rwa [Nat.mul_comm] at this
theorem ends_le (s : State) : T.ends s ≤ T.wends s := by
  obtain ⟨k, hk⟩ := T.cuts.2.1
  have h := T.lt_wends s
  unfold ends wends at *
  rw [hk, ← Nat.mul_assoc, Nat.mul_right_comm] at h ⊢
  exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul T.epoch_pos).2 h)
theorem div_eq_of_lt {n a b : ℕ} (h : a ≤ b) (l : b < (a / n + 1) * n) (hn : 0 < n) : b / n = a / n :=
  le_antisymm (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hn).2 l)) (Nat.div_le_div_right h)
theorem window_eq (h : s.slot ≤ t) (l : t < T.wends s) : t / T.window = s.slot / T.window := div_eq_of_lt h l T.window_pos
theorem epoch_eq (h : s.slot ≤ t) (l : t < T.ends s) : t / T.epoch = s.slot / T.epoch := div_eq_of_lt h l T.epoch_pos
theorem lt_wends_of (h : t / T.window = s.slot / T.window) : t < T.wends s := by
  have := T.lt_wends ⟨t, 0⟩; unfold wends at *; rwa [← h]
theorem lands_eq : T.lands s g = some t ↔ s.slot + g < T.ends s ∧ t = s.slot + g := by
  unfold lands ends; split_ifs with c <;> simp [c, eq_comm]
theorem lands_none : T.lands s g = none ↔ T.ends s ≤ s.slot + g := by unfold lands ends; split_ifs with c <;> simp <;> omega
@[simp] theorem start_slot (w : ℕ) : (T.start w).slot = w * T.window := rfl
@[simp] theorem start_spent (w : ℕ) : (T.start w).spent = 0 := rfl
theorem start_window (w : ℕ) : (T.start w).slot / T.window = w := Nat.mul_div_cancel _ T.window_pos
/-- The three ways to go on: the next window, the next position, or the next epoch. -/
theorem next_cases (s : State) (g : ℕ) :
    (T.next s g = T.start (s.slot / T.window + 1) ∧ (if s.slot + g < T.ends s then s.spent + 1 = T.m ∨ s.slot + g + 1 = T.wends s
      else s.spent = T.m ∨ T.ends s = T.wends s)) ∨
    (T.next s g = ⟨s.slot + g + 1, s.spent + 1⟩ ∧ s.slot + g < T.ends s ∧ s.slot + g + 1 < T.wends s ∧ s.spent + 1 ≠ T.m) ∨
    (T.next s g = ⟨T.ends s, s.spent⟩ ∧ T.ends s ≤ s.slot + g ∧ T.ends s < T.wends s ∧ s.spent ≠ T.m) := by
  have a := T.ends_le s; have b := T.lt_ends s
  have w (t : ℕ) (h : s.slot ≤ t) (h' : t ≤ T.wends s) : t / T.window ≠ s.slot / T.window ↔ t = T.wends s :=
    ⟨fun n => by by_contra c; exact n (T.window_eq h (by omega)), fun e n => by have := T.lt_wends_of n; omega⟩
  unfold next
  by_cases c : s.slot + g < T.ends s
  · rw [T.lands_eq.2 ⟨c, rfl⟩, if_pos c]; dsimp only
    simp only [w (s.slot + g + 1) (by omega) (by omega)]
    split_ifs with d
    · exact .inl ⟨rfl, d⟩
    · exact .inr (.inl ⟨rfl, c, by omega, by omega⟩)
  · rw [T.lands_none.2 (by omega), if_neg c]; dsimp only
    simp only [show (s.slot / T.epoch + 1) * T.epoch = T.ends s from rfl, w (T.ends s) (by omega) a]
    split_ifs with d
    · exact .inl ⟨rfl, d⟩
    · exact .inr (.inr ⟨rfl, by omega, by omega, by omega⟩)
theorem next_good (h : s.spent < T.m) (g : ℕ) : (T.next s g).spent < T.m := by
  have := T.places
  rcases T.next_cases s g with h | h | h <;> rw [h.1] <;> simp <;> omega
theorem lands_lt_next (h : T.lands s g = some t) : t < (T.next s g).slot := by
  have := T.lands_eq.1 h; have := T.ends_le s
  rcases T.next_cases s g with h | h | h <;> rw [h.1] <;> simp [wends] at * <;> omega
theorem next_le (s : State) (g : ℕ) : (T.next s g).slot ≤ T.wends s := by
  rcases T.next_cases s g with h | h | h <;> rw [h.1] <;> simp [wends] at * <;> omega
/-- Only the gap's part inside the epoch counts. -/
theorem lands_min (s : State) (g : ℕ) : T.lands s (min g (T.ends s - s.slot)) = T.lands s g := by
  have := T.lt_ends s
  unfold lands; rw [← ends]; split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem next_min (s : State) (g : ℕ) : T.next s (min g (T.ends s - s.slot)) = T.next s g := by unfold next; rw [lands_min]

/-- The pass from s' comes later than that from s: a later window, position or epoch. -/
def Later (s s' : State) : Prop := s.slot < s'.slot ∧ (s.slot / T.window < s'.slot / T.window ∨
  s.slot / T.window = s'.slot / T.window ∧ (s.spent < s'.spent ∨ s.spent = s'.spent ∧ s.slot / T.epoch < s'.slot / T.epoch))
theorem later_next (s : State) (g : ℕ) : T.Later s (T.next s g) := ⟨T.lt_next s g, by
  have := T.lt_ends s
  rcases T.next_cases s g with h | h | h <;> rw [h.1]
  · exact .inl (by rw [start_window]; omega)
  · exact .inr ⟨(T.window_eq (by omega) h.2.2.1).symm, .inl (by simp)⟩
  · exact .inr ⟨(T.window_eq this.le h.2.2.1).symm, .inr ⟨rfl, by simp [ends, Nat.mul_div_cancel _ T.epoch_pos]⟩⟩⟩
theorem Later.trans {a b c : State} (h : T.Later a b) (k : T.Later b c) : T.Later a c := by unfold Later at *; omega
theorem per_pos : 0 < T.per := Nat.pos_of_mul_pos_right T.sizes.2.1
theorem windows : T.slots / T.window = 2 ^ T.h * T.per := (Nat.mul_div_cancel' T.cuts.2.2).symm
theorem window_lt (h : t < T.slots) : t / T.window < T.slots / T.window :=
  (Nat.div_lt_iff_lt_mul T.window_pos).2 (by rwa [Nat.div_mul_cancel T.cuts.1])
theorem position_fst {w : ℕ} (h : w < T.slots / T.window) (n : ℕ) : (T.position w n).1.val = w / T.per :=
  Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul T.per_pos).2 (T.windows ▸ h))
theorem position_snd (w : ℕ) {n : ℕ} (h : n < T.m) : (T.position w n).2.val = w % T.per * T.m + n :=
  Nat.mod_eq_of_lt (show _ < T.per * T.m by nlinarith [Nat.mod_lt w T.per_pos])
/-- Positions on one chain are in the order of windows and counts. -/
theorem position_le {w w' n n' : ℕ} (h : w < T.slots / T.window) (h' : w' < T.slots / T.window) (k : n < T.m) (k' : n' < T.m)
    (e : (T.position w n).1 = (T.position w' n').1) (l : (T.position w n).2 ≤ (T.position w' n').2) :
    w < w' ∨ w = w' ∧ n ≤ n' := by
  rw [Fin.ext_iff, T.position_fst h, T.position_fst h'] at e
  rw [Fin.le_def, T.position_snd w k, T.position_snd w' k'] at l
  have a := Nat.div_add_mod w T.per; have b := Nat.div_add_mod w' T.per
  rw [e] at a
  rcases lt_trichotomy (w % T.per) (w' % T.per) with c | c | c
  · left; omega
  · rw [c] at l; right; omega
  · nlinarith
theorem ix_inj {a b : ℕ} (ha : a ≤ 2 ^ 30) (hb : b ≤ 2 ^ 30) (h : ix a = ix b) : a = b := by
  have := congrArg Fin.val h; simp only [ix, Fin.val_ofNat] at this; omega
theorem epoch_small (h : t < T.slots) : t / T.epoch ≤ 2 ^ 30 := (Nat.div_le_self ..).trans (h.le.trans T.size.2)
/-- A later pass reads another pair of position and epoch. -/
theorem Later.ne (h : T.Later s s') (hs : s'.slot < T.slots) (k : s.spent < T.m) (k' : s'.spent < T.m)
    (e : T.position (s.slot / T.window) s.spent = T.position (s'.slot / T.window) s'.spent) :
    ix (s.slot / T.epoch) ≠ ix (s'.slot / T.epoch) := fun i => by
  have h0 := h.1.trans hs
  have := ix_inj (T.epoch_small h0) (T.epoch_small hs) i
  have := T.position_le (T.window_lt hs) (T.window_lt h0) k' k (by rw [e]) (by rw [e])
  unfold Later at h; omega

section Monads
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
/-- Two runs are related if their draws are, on the states that an invariant admits. -/
theorem sim_run {skip value skip' value'} (stop : ℕ) (I : State → Prop) (hI : ∀ s g, I s → I (T.next s g))
    (h : ∀ s, I s → s.slot < stop → S.rel (skip s) (skip' s) ∧ S.rel (value s) (value' s)) (s : State) (hs : I s) :
    S.rel (T.run (M := M) skip value stop s) (T.run (M := M') skip' value' stop s) := by
  induction hn : stop - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [run, run]
  split_ifs with c
  · refine S.bind (h s hs c).1 fun g => ?_
    have := ih _ (by have := T.lt_next s g; omega) (T.next s g) (hI s g hs) rfl
    cases T.lands s g with
    | none => exact this
    | some t => exact S.bind (h s hs c).2 fun y => S.map _ this
  · exact S.pure _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_replay {skip skip'} (t last : ℕ) (I : State → Prop) (hI : ∀ s g, I s → ¬ (s.spent = last ∧ T.lands s g ≠ none) → I (T.next s g))
    (h : ∀ s, I s → s.slot ≤ t → S.rel (skip s) (skip' s)) (s : State) (hs : I s) :
    S.rel (T.replay (M := M) skip t last s) (T.replay (M := M') skip' t last s) := by
  induction hn : t + 1 - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [replay, replay]
  split_ifs with c
  · refine S.bind (h s hs c) fun g => ?_
    split_ifs with d
    · exact S.pure _
    · exact ih _ (by have := T.lt_next s g; omega) (T.next s g) (hI s g hs d) rfl
  · exact S.pure _
theorem sim_schedule {out out'} (h : ∀ x, S.rel (out x) (out' x)) (a β stop s) :
    S.rel (T.schedule (M := M) out a β stop s) (T.schedule (M := M') out' a β stop s) :=
  T.sim_run S stop (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => ⟨S.map _ (h _), h _⟩) s trivial
theorem sim_candidate {out out'} (h : ∀ x, S.rel (out x) (out' x)) (a β t) :
    S.rel (T.candidate (M := M) out a β t) (T.candidate (M := M') out' a β t) := S.map _ (T.sim_schedule S h ..)
end Monads

/-! ## Runs on fixed draws -/
/-- The run on fixed gaps and values. -/
def runI (skip : State → ℕ) (value : State → Node) (stop : ℕ) (s : State) : List Candidate := T.run (M := Id) skip value stop s
variable {skip skip' : State → ℕ} {value value' : State → Node} {stop : ℕ}
theorem runI_eq (s : State) : T.runI skip value stop s = if s.slot < stop then
    ((T.lands s (skip s)).map (⟨·, s.spent, value s⟩)).toList ++ T.runI skip value stop (T.next s (skip s)) else [] := by
  rw [runI, run]; split_ifs
  · show (match T.lands s (skip s) with | some t => _ | none => _) = _
    cases T.lands s (skip s) <;> rfl
  · rfl
/-- The states that the run passes. -/
inductive Reach (skip : State → ℕ) (s : State) : State → Prop
  | refl : Reach skip s s
  | step {s' : State} : Reach skip s s' → Reach skip s (T.next s' (skip s'))
theorem Reach.head (h : T.Reach skip (T.next s (skip s)) s') : T.Reach skip s s' := by
  induction h with
  | refl => exact .step .refl
  | step _ ih => exact .step ih
theorem Reach.later (h : T.Reach skip s s') : s = s' ∨ T.Later s s' := by
  induction h with
  | refl => exact .inl rfl
  | step _ ih => exact .inr (ih.elim (fun e => e ▸ T.later_next ..) fun l => l.trans T (T.later_next ..))
theorem Reach.good (h : T.Reach skip s s') (k : s.spent < T.m) : s'.spent < T.m := by
  induction h with
  | refl => exact k
  | step _ ih => exact T.next_good ih _
theorem Reach.cases_head (h : T.Reach skip s s') : s = s' ∨ T.Reach skip (T.next s (skip s)) s' := by
  induction h with
  | refl => exact .inl rfl
  | step _ ih => exact .inr (ih.elim (fun e => e ▸ .refl) .step)
theorem Reach.le (h : T.Reach skip s s') : s.slot ≤ s'.slot := h.later.elim (fun e => e ▸ le_rfl) fun l => l.1.le
theorem mem_runI {c : Candidate} : c ∈ T.runI skip value stop s ↔ ∃ s', T.Reach skip s s' ∧ s'.slot < stop ∧
    T.lands s' (skip s') = some c.slot ∧ c.spent = s'.spent ∧ c.output = value s' := by
  induction hn : stop - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [runI_eq]
  split_ifs with k
  · rw [List.mem_append, ih _ (by have := T.lt_next s (skip s); omega) rfl]
    constructor
    · rintro (h | ⟨s', r, h⟩)
      · obtain ⟨t, ht, rfl⟩ := by simpa using h
        exact ⟨s, .refl, k, ht, rfl, rfl⟩
      · exact ⟨s', r.head, h⟩
    · rintro ⟨s', r, h⟩
      rcases r.cases_head with rfl | r
      · left; cases c; simp_all
      · exact .inr ⟨s', r, h⟩
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨s', r, h, -⟩; have := r.le; omega
theorem le_of_mem {c : Candidate} (h : c ∈ T.runI skip value stop s) : s.slot ≤ c.slot := by
  obtain ⟨s', r, -, l, -⟩ := T.mem_runI.1 h
  have := r.le; have := T.lands_eq.1 l; omega
theorem runI_sorted (s : State) : (T.runI skip value stop s).Pairwise (·.slot < ·.slot) := by
  induction hn : stop - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [runI_eq]
  split_ifs with k
  · refine List.pairwise_append.2 ⟨by cases T.lands s (skip s) <;> simp, ih _ (by have := T.lt_next s (skip s); omega) _ rfl, fun a ha b hb => ?_⟩
    obtain ⟨t, ht, rfl⟩ := by simpa using ha
    exact (T.lands_lt_next ht).trans_le (T.le_of_mem hb)
  · exact .nil
theorem find_of_mem {l : List Candidate} (h : l.Pairwise (·.slot < ·.slot)) {c : Candidate} :
    l.find? (·.slot = t) = some c ↔ c ∈ l ∧ c.slot = t := by
  refine ⟨fun e => ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩, ?_⟩
  rintro ⟨m, e⟩
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 m with rfl | m
    · simp [e]
    · have := h.1 c m; rw [List.find?_cons_of_neg (by simp; omega)]; exact ih h.2 m
/-- A run passes the start of each later window. -/
theorem reach_start (w : ℕ) (h : s.slot ≤ w * T.window) (k : s.slot % T.window = 0 → s.spent = 0) : T.Reach skip s (T.start w) := by
  induction hn : w * T.window - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rcases h.eq_or_lt with e | l
  · have : s = T.start w := by cases s; simp only [start, State.mk.injEq] at *; exact ⟨e, k (by rw [e]; simp)⟩
    exact this ▸ .refl
  · have a : T.wends s ≤ w * T.window := Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul T.window_pos).2 l)
    refine (ih _ (by have := T.lt_next s (skip s); omega) ((T.next_le ..).trans a) (fun z => ?_) rfl).head
    have nz {t : ℕ} (h1 : s.slot < t) (h2 : t < T.wends s) : t % T.window ≠ 0 := fun z => by
      have := T.window_eq h1.le h2; have := Nat.div_add_mod t T.window; have := Nat.mul_div_le s.slot T.window
      simp_all; omega
    have := T.lt_ends s
    rcases T.next_cases s (skip s) with h | h | h <;> rw [h.1] at z ⊢
    · rfl
    · exact (nz (by omega) h.2.2.1 z).elim
    · exact (nz this h.2.2.1 z).elim
theorem Reach.trans {s'' : State} (h : T.Reach skip s s') (k : T.Reach skip s' s'') : T.Reach skip s s'' := by
  induction k with
  | refl => exact h
  | step _ ih => exact .step ih
theorem Reach.total {s'' : State} (h : T.Reach skip s s') (k : T.Reach skip s s'') : T.Reach skip s' s'' ∨ T.Reach skip s'' s' := by
  induction h with
  | refl => exact .inl k
  | step _ ih => exact ih.elim (fun r => r.cases_head.elim (fun e => .inr (e ▸ .step .refl)) .inl) fun r => .inr (.step r)
/-- The candidate in a slot is that of the whole schedule. -/
theorem find_whole (h : t < T.slots) : (T.runI skip value (t + 1) (T.start (t / T.window))).find? (·.slot = t) =
    (T.runI skip value T.slots (T.start 0)).find? (·.slot = t) := by
  have r0 : T.Reach skip (T.start 0) (T.start (t / T.window)) := T.reach_start _ (by simp) fun _ => rfl
  refine Option.ext fun c => ?_
  rw [find_of_mem (T.runI_sorted _), find_of_mem (T.runI_sorted _), mem_runI, mem_runI]
  refine and_congr_left fun e => ⟨fun ⟨s', r, l, k⟩ => ⟨s', r0.trans T r, by omega, k⟩, fun ⟨s', r, l, k⟩ => ?_⟩
  have a := T.lands_eq.1 k.1; have b := T.ends_le s'
  refine ⟨s', (r0.total T r).elim id fun r' => ?_, by omega, k⟩
  rcases r'.cases_head with rfl | r'
  · exact .refl
  · have := r'.le; have := T.lands_lt_next k.1; have := Nat.div_mul_le_self t T.window; simp at *; omega
end Vrf.Hash.Lottery.Terms
