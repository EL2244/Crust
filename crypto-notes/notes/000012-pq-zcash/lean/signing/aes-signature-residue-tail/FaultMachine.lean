import Mathlib
/-! The schedule as a symbolic machine (step, tv, Inv), for any number n of tree parts.
Hashes are free constructors, so injective. No time, no probability, no scratch, no test verdicts. -/
namespace Fault

inductive Tm
  | nil | ex | bid | junk (k : ℕ) | d (x : ℕ) | tape (s x a : ℕ) (i : Tm) | nd (i : ℕ) (tp : Tm) | T (p n : Tm)
  | G (t : Tm) | ms (tp g : Tm) | M (g m : Tm) | J (m : Tm) | op (j tp c pad : Tm)
  deriving DecidableEq
open Tm

/-- Slot a is at false, slot b at true. pr is the ghost set of pressed requests. -/
structure St where
  flag : Bool
  pressHeld : Bool
  scrn : ℕ
  pr : Set ℕ
  X : Fin 3 → ℕ
  A : Fin 3 → ℕ
  S : Fin 3 → ℕ
  D : Option Tm
  P : Bool → Option Tm
  I : Bool → Option Tm
  Ts : ℕ → Bool → Option Tm
  Gs : Bool → Option Tm
  Ms : Bool → Option Tm
  Js : Bool → Option Tm
  B : ℕ → Option Tm
  BM : Option Tm
  BO : Option Tm

def maj (c : Fin 3 → ℕ) : ℕ := (c 0 &&& c 1) ||| (c 0 &&& c 2) ||| (c 1 &&& c 2)
/-- The tag is bit 0. -/
def rd (c : Fin 3 → ℕ) : Option ℕ := if maj c % 2 = 1 then some (maj c) else none
def sel (s : Bool → Option Tm) : Option Tm := if s false = s true ∧ s false ≠ some ex then s false else none
def live (v : Option Tm) : Option Tm := if v = some ex then none else v

variable (ST n : ℕ) (par : ℕ → Bool)
def wipe (m : St) : St := { m with X := 0, A := 0, S := 0, D := none, P := fun _ => none, I := fun _ => none, Ts := fun _ _ => none, Gs := fun _ => none, Ms := fun _ => none, Js := fun _ => none, B := fun _ => none, BM := none, BO := none }
def ok (m : St) : Option ℕ := (rd m.X).bind fun x => if sel m.P = some (d x) ∧ par x then some x else none
def tp (m : St) : Option Tm := do
  let x ← ok par m; let s ← rd m.S; let a ← rd m.A; let i ← sel m.I; pure (tape s x a i)
def prev (m : St) : ℕ → Option Tm
  | 0 => some nil
  | i + 1 => sel (m.Ts i)
def chB (m : St) : ℕ → Option Tm
  | 0 => some nil
  | i + 1 => do let p ← chB m i; let b ← m.B i; pure (T p b)
/-- The weakest check of the last cell: J, the root over the nodes, the last part against the columns, padding. -/
def chkO (m : St) : Prop := ∃ j t p, sel m.Js = some j ∧ prev m (n + 1) = some (T p (nd n t)) ∧
  m.BO = some (op j t (T p (nd n t)) nil)

inductive Cell
  | w1 | w2 | w7 | tS (i : Fin 3) | reset | press | load (x : ℕ) | draw | P (b : Bool) | noise (a : ℕ) | F (i : Fin 3)
  | I (b : Bool) | TA (i : ℕ) | TB (i : ℕ) | K (i : ℕ) | G (b e : Bool) | MA (e : Bool) | MB (e : Bool) | KM
  | J (b e : Bool) | O | out
open Function
/-- Cells that need the flag. e says that a search is exhausted (chosen freely). Parts are 0..n. -/
def act (m : St) : Cell → St
  | .load x => if rd m.X = none then { m with X := fun _ => x } else m
  | .draw => match rd m.X with
      | none => { m with D := none }
      | some x => { m with pressHeld := false, scrn := x, D := some (d x) }
  | .P b => { m with P := update m.P b ((rd m.X).bind fun x => if m.pressHeld ∧ m.D = some (d x) then some (d x) else none) }
  | .noise a => if (ok par m).isSome ∧ rd m.A = none then { m with A := fun _ => a } else m
  | .F i => if (ok par m).isSome then { m with S := update m.S i ST } else m
  | .I b => { m with I := update m.I b ((ok par m).map fun _ => bid) }
  | .TA i => { m with Ts := update m.Ts i (update (m.Ts i) false
      (do let t ← tp par m; let p ← prev m i; pure (T p (nd i t)))) }
  | .TB i => { m with B := update m.B i (do let t ← tp par m; let _ ← prev m i; pure (nd i t)) }
  | .K i => { m with Ts := update m.Ts i (update (m.Ts i) true
      (do let _ ← ok par m; let p ← prev m i; let b ← live (m.B i); let _ ← live (m.Ts i false); pure (T p b))) }
  | .G b e => { m with Gs := update m.Gs b (do let _ ← ok par m; let s ← prev m (n + 1); pure (if e then ex else G s)) }
  | .MA e => { m with Ms := update m.Ms false (do let t ← tp par m; let g ← sel m.Gs; pure (if e then ex else M g (ms t g))) }
  | .MB e => { m with BM := do let t ← tp par m; let g ← sel m.Gs; pure (if e then ex else ms t g) }
  | .KM => { m with Ms := update m.Ms true (do let _ ← ok par m; let g ← sel m.Gs; let b ← live m.BM; let _ ← live (m.Ms false); pure (M g b)) }
  | .J b e => { m with Js := update m.Js b (do let _ ← ok par m; let s ← sel m.Ms; pure (if e then ex else J s)) }
  | .O => { m with BO := do let t ← tp par m; let j ← sel m.Js; let c ← chB m (n + 1); pure (op j t c nil) }
  | .out => { m with flag := false }
  | _ => m
def step (m : St) : Cell → St
  | .w1 => wipe m
  | .w2 => { wipe m with flag := true }
  | .w7 => { m with S := 0 }
  | .tS i => { m with S := update m.S i 0 }
  | .reset => { m with flag := false, pressHeld := false }
  | .press => { m with pressHeld := true, pr := insert m.scrn m.pr }
  | c => if m.flag then act ST n par m c else m
/-- Out sends (x, messages, opening); otherwise it refuses. -/
def Sends (m : St) (x : ℕ) (bm bo : Tm) : Prop := m.flag ∧ ok par m = some x ∧ m.BM = some bm ∧ m.BO = some bo ∧
  (∃ g, sel m.Gs = some g ∧ sel m.Ms = some (M g bm)) ∧ chkO n m

def tT (t : Tm) : ℕ → Tm
  | 0 => nil
  | i + 1 => T (tT t i) (nd i t)
def tG (t) := G (tT t (n + 1))
def tM (t) := M (tG n t) (ms t (tG n t))
def tO (t) := op (J (tM n t)) t (tT t (n + 1)) nil

/-- v is blank or the true t, for tagged x, a and pressed x. -/
def tv (m : St) (x a : ℕ) (v : Option Tm) (t : Tm) : Prop := ∀ u, v = some u → u = t ∧ x % 2 = 1 ∧ a % 2 = 1 ∧ x ∈ m.pr
/-- Nothing is said of the slots b. -/
structure Core (m : St) (x a : ℕ) : Prop where
  X : m.X = fun _ => x
  A : m.A = fun _ => a
  S : ∀ i, m.S i = 0 ∨ m.S i = ST
  D : ∀ u, m.D = some u → u = d x ∧ x % 2 = 1 ∧ m.scrn = x ∧ (m.pressHeld → x ∈ m.pr)
  P : ∀ u, m.P false = some u → u = d x ∧ x % 2 = 1 ∧ x ∈ m.pr
  I : ∀ u, m.I false = some u → u = bid
  Ts : ∀ i, tv m x a (m.Ts i false) (tT (tape ST x a bid) (i + 1))
  B : ∀ i, tv m x a (m.B i) (nd i (tape ST x a bid))
  Gs : tv m x a (live (m.Gs false)) (tG n (tape ST x a bid))
  Ms : tv m x a (live (m.Ms false)) (tM n (tape ST x a bid))
  BM : tv m x a (live m.BM) (ms (tape ST x a bid) (tG n (tape ST x a bid)))
  Js : tv m x a (live (m.Js false)) (J (tM n (tape ST x a bid)))
  BO : tv m x a m.BO (tO n (tape ST x a bid))
def Inv (m : St) : Prop := m.flag → ∃ x a, Core ST n m x a

lemma rd_const (x y : ℕ) : rd (fun _ => x) = some y ↔ y = x ∧ x % 2 = 1 := by simp [rd, maj]; omega
lemma rd_none (x : ℕ) : rd (fun _ => x) = none ↔ ¬ x % 2 = 1 := by simp [rd, maj]
lemma sel_some {s u} (h : sel s = some u) : s false = some u ∧ live (s false) = some u := by
  unfold sel at h; split_ifs at h with c; exact ⟨h, by rw [live, if_neg c.2, h]⟩
lemma live_if {v : Option Tm} {u} (h : live v = some u) : v = some u ∧ u ≠ ex := by
  unfold live at h; split_ifs at h with c; exact ⟨h, fun e => c (e ▸ h)⟩
variable {ST n par} {m : St} {x a : ℕ} (h : Core ST n m x a)
include h
lemma Core.ok {y} (e : ok par m = some y) : y = x ∧ x % 2 = 1 ∧ x ∈ m.pr := by
  simp only [Fault.ok, h.X, Option.bind_eq_some_iff, rd_const] at e
  obtain ⟨_, ⟨rfl, t⟩, e⟩ := e
  split_ifs at e with c
  exact ⟨(Option.some.inj e).symm, t, (h.P _ (sel_some c.1).1).2.2⟩
lemma Core.tp {t} (e : tp par m = some t) : t = tape ST x a bid ∧ x % 2 = 1 ∧ a % 2 = 1 ∧ x ∈ m.pr := by
  simp only [Fault.tp, h.A, Option.bind_eq_bind, Option.bind_eq_some_iff, rd_const, Option.pure_def, Option.some.injEq] at e
  obtain ⟨y, e1, s, e2, _, ⟨rfl, ta⟩, i, e3, rfl⟩ := e
  obtain ⟨rfl, tx, p⟩ := h.ok e1
  have : s = ST := by
    unfold rd maj at e2
    rcases h.S 0 with a | a <;> rcases h.S 1 with b | b <;> rcases h.S 2 with c | c <;> simp [a, b, c] at e2 <;> exact e2.2.symm
  exact ⟨by rw [this, h.I _ (sel_some e3).1], tx, ta, p⟩
lemma Core.prev : ∀ i {p}, prev m i = some p → p = tT (tape ST x a bid) i
  | 0, _, e => (Option.some.inj e).symm
  | i + 1, _, e => (h.Ts i _ (sel_some e).1).1
lemma Core.chB : ∀ i {p}, chB m i = some p → p = tT (tape ST x a bid) i
  | 0, _, e => (Option.some.inj e).symm
  | i + 1, _, e => by
    simp only [Fault.chB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨p, e1, b, e2, rfl⟩ := e
    rw [Core.chB i e1, (h.B i _ e2).1, tT]
lemma Core.move {x' a'} (nt : ¬ (x % 2 = 1 ∧ a % 2 = 1)) (hx : x % 2 = 1 → x' = x) :
    Core ST n { m with X := fun _ => x', A := fun _ => a' } x' a' :=
  have k : ∀ {v t t'}, tv m x a v t → tv { m with X := fun _ => x', A := fun _ => a' } x' a' v t' :=
    fun q u e => (nt ⟨(q u e).2.1, (q u e).2.2.1⟩).elim
  ⟨rfl, rfl, h.S, fun u e => hx (h.D u e).2.1 ▸ h.D u e, fun u e => hx (h.P u e).2.1 ▸ h.P u e, h.I, fun i => k (h.Ts i),
    fun i => k (h.B i), k h.Gs, k h.Ms, k h.BM, k h.Js, k h.BO⟩
lemma Core.act (c : Cell) : ∃ x a, Core ST n (act ST n par m c) x a := by
  cases c <;> simp only [Fault.act]
  case load y =>
    split_ifs with c
    · rw [h.X, rd_none] at c
      exact ⟨y, a, by have := h.move (x' := y) (a' := a) (fun z => c z.1) fun z => (c z).elim; rwa [← h.A] at this⟩
    · exact ⟨x, a, h⟩
  case noise y =>
    split_ifs with c
    · rw [h.A, rd_none] at c
      exact ⟨x, y, by have := h.move (x' := x) (a' := y) (fun z => c.2 z.2) fun _ => rfl; rwa [← h.X] at this⟩
    · exact ⟨x, a, h⟩
  case draw =>
    refine ⟨x, a, ?_⟩
    split
    · exact { h with D := by simp }
    · next y e =>
      rw [h.X, rd_const] at e
      exact { h with D := by simp [e] }
  case F i =>
    refine ⟨x, a, ?_⟩
    split_ifs
    · exact { h with S := fun j => by by_cases e : j = i <;> simp [e, h.S] }
    · exact h
  case P b =>
    refine ⟨x, a, { h with P := ?_ }⟩
    cases b
    · intro u e
      simp only [update_self, h.X, Option.bind_eq_some_iff, rd_const] at e
      obtain ⟨_, ⟨rfl, t⟩, e⟩ := e
      split_ifs at e with c
      exact ⟨(Option.some.inj e).symm, t, (h.D _ c.2).2.2.2 c.1⟩
    · simpa using h.P
  case I b =>
    refine ⟨x, a, { h with I := ?_ }⟩
    cases b
    · intro u e; simp at e; exact e.2.symm
    · simpa using h.I
  case TA i =>
    refine ⟨x, a, { h with Ts := fun j => ?_ }⟩
    by_cases e : j = i
    · subst e; intro u e
      simp only [update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨t, e1, p, e2, rfl⟩ := e
      exact ⟨by rw [(h.tp e1).1, h.prev _ e2, tT], (h.tp e1).2⟩
    · simpa only [tv, update_of_ne e] using h.Ts j
  case TB i =>
    refine ⟨x, a, { h with B := fun j => ?_ }⟩
    by_cases e : j = i
    · subst e; intro u e
      simp only [update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨t, e1, p, e2, rfl⟩ := e
      exact ⟨by rw [(h.tp e1).1], (h.tp e1).2⟩
    · simpa only [tv, update_of_ne e] using h.B j
  case K i =>
    refine ⟨x, a, { h with Ts := fun j => ?_ }⟩
    by_cases e : j = i
    · subst e; simpa only [tv, update_self, update_of_ne Bool.false_ne_true] using h.Ts j
    · simpa only [tv, update_of_ne e] using h.Ts j
  case G b e =>
    refine ⟨x, a, { h with Gs := ?_ }⟩
    cases b
    · intro u q
      obtain ⟨q, ne⟩ := live_if q
      simp only [update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
      obtain ⟨t, e1, p, e2, rfl⟩ := q
      cases e
      · exact ⟨by rw [h.prev _ e2]; rfl, (h.Ts n _ (sel_some e2).1).2⟩
      · exact (ne rfl).elim
    · simpa only [tv, update_of_ne Bool.false_ne_true] using h.Gs
  case J b e =>
    refine ⟨x, a, { h with Js := ?_ }⟩
    cases b
    · intro u q
      obtain ⟨q, ne⟩ := live_if q
      simp only [update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
      obtain ⟨t, e1, p, e2, rfl⟩ := q
      cases e
      · exact ⟨by rw [(h.Ms _ (sel_some e2).2).1]; rfl, (h.Ms _ (sel_some e2).2).2⟩
      · exact (ne rfl).elim
    · simpa only [tv, update_of_ne Bool.false_ne_true] using h.Js
  case MA e =>
    refine ⟨x, a, { h with Ms := fun u q => ?_ }⟩
    obtain ⟨q, ne⟩ := live_if q
    simp only [update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
    obtain ⟨t, e1, p, e2, rfl⟩ := q
    cases e
    · exact ⟨by rw [(h.tp e1).1, (h.Gs _ (sel_some e2).2).1]; rfl, (h.tp e1).2⟩
    · exact (ne rfl).elim
  case MB e =>
    refine ⟨x, a, { h with BM := fun u q => ?_ }⟩
    obtain ⟨q, ne⟩ := live_if q
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
    obtain ⟨t, e1, p, e2, rfl⟩ := q
    cases e
    · exact ⟨by rw [(h.tp e1).1, (h.Gs _ (sel_some e2).2).1]; rfl, (h.tp e1).2⟩
    · exact (ne rfl).elim
  case KM => exact ⟨x, a, { h with Ms := by simpa only [tv, update_of_ne Bool.false_ne_true] using h.Ms }⟩
  case O =>
    refine ⟨x, a, { h with BO := fun u q => ?_ }⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
    obtain ⟨t, e1, j, e2, c, e3, rfl⟩ := q
    exact ⟨by rw [(h.tp e1).1, (h.Js _ (sel_some e2).2).1, h.chB _ e3]; rfl, (h.tp e1).2⟩
  all_goals exact ⟨x, a, { h with }⟩
omit h

lemma core_wipe (m : St) : Core ST n (wipe m) 0 0 := by
  constructor <;> first | rfl | simp [wipe, tv, live]
/-- Every honest cell, a press and a reset keep the invariant. -/
theorem inv_step (h : Inv ST n m) (c : Cell) : Inv ST n (step ST n par m c) := by
  have gen : Inv ST n (if m.flag then act ST n par m c else m) := by
    split_ifs with f
    · obtain ⟨x, a, k⟩ := h f; exact fun _ => k.act c
    · exact h
  cases c
  case w1 => exact fun _ => ⟨0, 0, core_wipe m⟩
  case w2 => exact fun _ => ⟨0, 0, { core_wipe (ST := ST) (n := n) m with }⟩
  case w7 => exact fun f => let ⟨x, a, k⟩ := h f; ⟨x, a, { k with S := fun _ => .inl rfl }⟩
  case tS i => exact fun f => let ⟨x, a, k⟩ := h f; ⟨x, a, { k with S := fun j => by by_cases e : j = i <;> simp [step, e, k.S] }⟩
  case reset => exact fun f => absurd f (by simp [step])
  case press =>
    intro f
    obtain ⟨x, a, k⟩ := h f
    have t : ∀ {v t}, tv m x a v t → tv (step ST n par m .press) x a v t :=
      fun q u e => ⟨(q u e).1, (q u e).2.1, (q u e).2.2.1, .inr (q u e).2.2.2⟩
    exact ⟨x, a, k.X, k.A, k.S, fun u e => ⟨(k.D u e).1, (k.D u e).2.1, (k.D u e).2.2.1, fun _ => .inl (k.D u e).2.2.1.symm⟩,
      fun u e => ⟨(k.P u e).1, (k.P u e).2.1, .inr (k.P u e).2.2⟩, k.I, fun i => t (k.Ts i), fun i => t (k.B i),
      t k.Gs, t k.Ms, t k.BM, t k.Js, t k.BO⟩
  all_goals exact gen
/-- From ANY memory with the flag clear, after honest cells in ANY order, Out sends the true signature of a
pressed request, or refuses. -/
theorem any_order (m0 : St) (h0 : m0.flag = false) (cs : List Cell) (x bm bo)
    (s : Sends n par (cs.foldl (step ST n par) m0) x bm bo) :
    x ∈ (cs.foldl (step ST n par) m0).pr ∧ ∃ a, bm = ms (tape ST x a bid) (tG n (tape ST x a bid)) ∧ bo = tO n (tape ST x a bid) := by
  have : Inv ST n (cs.foldl (step ST n par) m0) :=
    List.foldlRecOn cs _ (motive := Inv ST n) (fun f => absurd f (by simp [h0])) fun _ h c _ => inv_step h c
  obtain ⟨f, o, _, b, ⟨g, _, e⟩, _⟩ := s
  obtain ⟨y, a, k⟩ := this f
  obtain ⟨rfl, _, p⟩ := k.ok o
  exact ⟨p, a, (Tm.M.inj (k.Ms _ (sel_some e).2).1).2, (k.BO _ b).1⟩

/-! One lane writes ANY value v; K and the rerun follow. -/
def run (m : St) (cs : List Cell) : St := cs.foldl (act ST n par) m
variable (ST n par)
def rerT (i : ℕ) (m : St) : St := let m' := act ST n par m (.K i)
  if sel (m'.Ts i) = none then run (ST := ST) (n := n) (par := par) m' [.TA i, .TB i, .K i] else m'
def rerM (m : St) : St := let m' := act ST n par m .KM
  if sel m'.Ms = none then run (ST := ST) (n := n) (par := par) m' [.MA false, .MB false, .KM] else m'
open Classical in
noncomputable def rerO (m : St) : St := if (ok par m).isSome ∧ chkO n m then m else act ST n par m .O
variable {ST n par}
lemma tp_ok {t} (e : tp par m = some t) : ∃ x, ok par m = some x := by
  simp only [tp, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; exact ⟨_, e.choose_spec.1⟩
lemma prev_upd (m : St) (i f B) : prev { m with Ts := update m.Ts i f, B := B } i = prev m i := by
  cases i <;> simp [prev]
/-- If, before K, slot a OR the buffer is true (the other being anything), the stage ends true. -/
theorem stage_T {t p} (i) (e1 : tp par m = some t) (e2 : prev m i = some p)
    (one : m.Ts i false = some (T p (nd i t)) ∨ m.B i = some (nd i t)) :
    (∀ b, (rerT ST n par i m).Ts i b = some (T p (nd i t))) ∧ (rerT ST n par i m).B i = some (nd i t) := by
  obtain ⟨x, e0⟩ := tp_ok e1
  have o : ∀ f B, ok par { m with Ts := f, B := B } = some x := fun _ _ => e0
  have q : ∀ f B, tp par { m with Ts := f, B := B } = some t := fun _ _ => e1
  unfold rerT
  simp only []
  split_ifs with c
  · simp [run, act, o, q, prev_upd, e2, live]
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 c
    unfold sel at hu
    split_ifs at hu with k
    have k1 := k.1; rw [hu] at k1
    simp only [act, update_self, update_of_ne Bool.false_ne_true, e0, e2, Option.bind_eq_bind, Option.bind_some,
      eq_comm (a := some u), Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hu k1
    obtain ⟨b, hb, _, _, rfl⟩ := k1
    have hb := (live_if hb).1
    obtain rfl : b = nd i t := by
      rcases one with z | z
      · rw [hu] at z; exact (Tm.T.inj (Option.some.inj z)).2
      · rw [hb] at z; exact Option.some.inj z
    simp [act, e0, e2, hu, hb, live]
theorem stage_M {t g} (e1 : tp par m = some t) (e2 : sel m.Gs = some g)
    (one : m.Ms false = some (M g (ms t g)) ∨ m.BM = some (ms t g)) :
    (∀ b, (rerM ST n par m).Ms b = some (M g (ms t g))) ∧ (rerM ST n par m).BM = some (ms t g) := by
  obtain ⟨x, e0⟩ := tp_ok e1
  have o : ∀ f B, ok par { m with Ms := f, BM := B } = some x := fun _ _ => e0
  have q : ∀ f B, tp par { m with Ms := f, BM := B } = some t := fun _ _ => e1
  unfold rerM
  simp only []
  split_ifs with c
  · simp [run, act, o, q, e2, live]
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 c
    unfold sel at hu
    split_ifs at hu with k
    have k1 := k.1; rw [hu] at k1
    simp only [act, update_self, update_of_ne Bool.false_ne_true, e0, e2, Option.bind_eq_bind, Option.bind_some,
      eq_comm (a := some u), Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hu k1
    obtain ⟨b, hb, _, _, rfl⟩ := k1
    have hb := (live_if hb).1
    obtain rfl : b = ms t g := by
      rcases one with z | z
      · rw [hu] at z; exact (Tm.M.inj (Option.some.inj z)).2
      · rw [hb] at z; exact Option.some.inj z
    simp [act, e0, e2, hu, hb, live]
/-- Lane A or lane B replaced by any write v. -/
theorem lane_T {t p} (i) (e1 : tp par m = some t) (e2 : prev m i = some p) (v : Option Tm) (m' : St)
    (h : m' = act ST n par { m with Ts := update m.Ts i (update (m.Ts i) false v) } (.TB i) ∨
      m' = { act ST n par m (.TA i) with B := update m.B i v }) :
    (∀ b, (rerT ST n par i m').Ts i b = some (T p (nd i t))) ∧ (rerT ST n par i m').B i = some (nd i t) := by
  have q : ∀ f B, tp par { m with Ts := f, B := B } = some t := fun _ _ => e1
  rcases h with rfl | rfl
  · exact stage_T i e1 ((prev_upd m i _ _).trans e2) (.inr (by simp [act, q, prev_upd, e2]))
  · exact stage_T i e1 ((prev_upd m i _ _).trans e2) (.inl (by simp [act, e1, e2]))
theorem lane_M {t g} (e1 : tp par m = some t) (e2 : sel m.Gs = some g) (v : Option Tm) (m' : St)
    (h : m' = act ST n par { m with Ms := update m.Ms false v } (.MB false) ∨
      m' = { act ST n par m (.MA false) with BM := v }) :
    (∀ b, (rerM ST n par m').Ms b = some (M g (ms t g))) ∧ (rerM ST n par m').BM = some (ms t g) := by
  have q : ∀ f, tp par { m with Ms := f } = some t := fun _ => e1
  rcases h with rfl | rfl
  · exact stage_M e1 e2 (.inr (by simp [act, q, e2]))
  · exact stage_M e1 e2 (.inl (by simp [act, e1, e2]))
/-- Whatever BO holds. -/
theorem stage_O {t j} (e1 : tp par m = some t) (e2 : sel m.Js = some j) (e3 : prev m (n + 1) = some (tT t (n + 1)))
    (e4 : chB m (n + 1) = some (tT t (n + 1))) : (rerO ST n par m).BO = some (op j t (tT t (n + 1)) nil) := by
  unfold rerO
  split_ifs with c
  · obtain ⟨_, j', t', p, a, b, r⟩ := c
    rw [e2] at a; rw [e3] at b
    have b := Option.some.inj b
    rw [r, ← b, ← Option.some.inj a, ← (Tm.nd.inj (Tm.T.inj b).2).2]
  · simp [act, e1, e2, e4]

def m0 : St := ⟨false, true, 9, ∅, fun _ => 9, fun _ => 9, fun _ => 9, some ex, fun _ => some ex, fun _ => some ex,
  fun _ _ => some ex, fun _ => some ex, fun _ => some ex, fun _ => some ex, fun _ => some ex, some ex, some ex⟩
/-- Witness: the schedule with two parts does send. -/
theorem sends : Sends 1 (fun _ => true) ([Cell.w1, .w2, .load 5, .draw, .press, .P false, .P true, .noise 7, .F 0, .F 1, .F 2,
    .I false, .I true, .TA 0, .TB 0, .K 0, .TA 1, .TB 1, .K 1, .G false false, .G true false, .MA false, .MB false, .KM,
    .J false false, .J true false, .O].foldl (step 3 1 fun _ => true) m0) 5
    (ms (tape 3 5 7 bid) (tG 1 (tape 3 5 7 bid))) (tO 1 (tape 3 5 7 bid)) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨tG 1 (tape 3 5 7 bid), by decide +kernel, by decide +kernel⟩, J (tM 1 (tape 3 5 7 bid)), tape 3 5 7 bid,
    tT (tape 3 5 7 bid) 1, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- Two equal faults, in slot a and in the buffer of one stage: Out sends a false message. -/
theorem equal_faults : let t := tape 3 5 7 bid
    let m := [Cell.w1, .w2, .load 5, .draw, .press, .P false, .P true, .noise 7, .F 0, .F 1, .F 2, .I false, .I true,
      .TA 0, .TB 0, .K 0, .G false false, .G true false].foldl (step 3 0 fun _ => true) m0
    ∃ bo, Sends 0 (fun _ => true) ([Cell.KM, .J false false, .J true false, .O].foldl (step 3 0 fun _ => true)
      { m with Ms := update m.Ms false (some (M (tG 0 t) (junk 0))), BM := some (junk 0) }) 5 (junk 0) bo :=
  ⟨op (J (M (tG 0 (tape 3 5 7 bid)) (junk 0))) (tape 3 5 7 bid) (tT (tape 3 5 7 bid) 1) nil, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ⟨tG 0 (tape 3 5 7 bid), by decide +kernel, by decide +kernel⟩,
    J (M (tG 0 (tape 3 5 7 bid)) (junk 0)), tape 3 5 7 bid, nil, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Fault
#print axioms Fault.inv_step
#print axioms Fault.any_order
#print axioms Fault.lane_T
#print axioms Fault.lane_M
#print axioms Fault.stage_O
#print axioms Fault.sends
#print axioms Fault.equal_faults
