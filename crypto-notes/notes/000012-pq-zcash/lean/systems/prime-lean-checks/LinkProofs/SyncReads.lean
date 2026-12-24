import LinkProofs.ArchiveRows
import LinkProofs.LoadTest
import LinkTest.SyncReads
/-! Reads, births, the id sync. -/
namespace PrimeDesign.CircuitLink.FundsRows
open FileCalls
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.w Dv.val ev
/-- One read at epoch e from lo to hi; s, s' are the chain before and after. -/
def One (E : Env) (C : Ev → Prop) (mk : Option W) (e : Nat) (lo hi s s' : W) : Prop :=
  ∃ x, Abs E C x e lo hi ∧ match mk with | some mk => Ok E C (nf mk e) x | none => Hs E C .sq [s, x] s'
def RdOk (y : Tab) (E : Env) (C : Ev → Prop) (mk : Option Dv) (s : Dv) (q : Lk × Dv) : Prop := HistoryGadgets.Ok y E C q.1 ∧
  (nt y q.1.e < cf.emax → One E C (mk.map (·.w y)) (nt y q.1.e) (q.1.lo.w y) (q.1.hi.w y) (s.w y) (q.2.w y))
theorem readG_ok (w : Wd X y E C) {s} : ∀ {mk}, Sp (readG X s mk) (RdOk y E C mk s)
  | some _ => (look_ok w).bind fun _ hk => (nf_ok w).bind fun _ hx => (gap_ok w.toOk hk).bind fun _ g => Sp.pure ⟨hk, fun he => ⟨_, g he, hx⟩⟩
  | none => (look_ok w).bind fun _ hk => (sq_ok w).bind fun _ hx => (gap_ok w.toOk hk).bind fun _ g => Sp.pure ⟨hk, fun he => ⟨_, g he, hx⟩⟩
/-- What each read keeps goes from (e, a, s) to (e', a', s'). -/
def Runs (E : Env) (C : Ev → Prop) (mk : Option W) (e : Nat) (a s : W) (e' : Nat) (a' s' : W) : Prop := ∀ P : Nat → W → W → Prop,
  (∀ e lo hi s s', One E C mk e lo hi s s' → P e lo s → P (e + 1) hi s') → P e a s → P e' a' s'
theorem int_inj {a b : Form} (h : (int a).val y = (int b).val y) : ev y a = ev y b := by unfold Dv.val at h; exact (w4_inj h).1
theorem readsFrom_ok (w : Wd X y E C) {mk} : ∀ {u p}, Sp (readsFrom X mk p u) fun l => l.length = u.length ∧ ∀ j t, (p :: l)[j]? = some t → (∀ a ∈ u.take j, ev y a = 0) →
    nt y p.1.n + j < 2 ^ 63 → nt y t.1.n = nt y p.1.n + j ∧
      (nt y t.1.n ≤ cf.emax → Runs E C (mk.map (·.w y)) (nt y p.1.n) (p.1.hi.w y) (p.2.w y) (nt y t.1.n) (t.1.hi.w y) (t.2.w y))
  | [], p => Sp.pure ⟨rfl, fun j t h _ _ => by
    cases j with
    | zero => cases h; exact ⟨rfl, fun _ _ _ d => d⟩
    | succ j => cases h⟩
  | u :: l, p => (readG_ok w).bind fun q hq => (tie1 w.toOk).bind fun _ t1 => (tie1 w.toOk).bind fun _ t2 => (readsFrom_ok w).bind fun m hm =>
    Sp.pure ⟨congrArg (· + 1) hm.1, fun j t h z b => by
    cases j with
    | zero => cases h; exact ⟨rfl, fun _ _ _ d => d⟩
    | succ j =>
      rw [List.take_succ_cons, List.forall_mem_cons] at z
      have e := nte (int_inj (t2 z.1))
      have n := (hq.1.2 (by omega)).1
      obtain ⟨h1, h2⟩ := hm.2 j t h z.2 (by omega)
      refine ⟨by omega, fun le P hP d => h2 le P hP ?_⟩
      rw [n]; rw [← e, ← weq (t1 z.1)] at d
      exact hP _ _ _ _ _ (hq.2 (by omega)) d⟩
theorem at_map {α β : Type} [Inhabited β] {l : List α} {j : Nat} {t} (f : α → β) (h : l[j]? = some t) : (l.map f)[j]! = f t := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, h]; rfl
def ReadsBirths.Ok (y : Tab) (E : Env) (C : Ev → Prop) (mk : Option Dv) (s : Dv) (r : Rd) : Prop := nt y r.f.1.e < cf.emax ∧ nt y r.n < 2 ^ 20 ∧ RdOk y E C mk s r.f ∧
  ∃ s', (mk = none → s' = r.s.w y) ∧ Runs E C (mk.map (·.w y)) (nt y r.f.1.e + 1) (r.f.1.hi.w y) (r.f.2.w y) (nt y r.n) (r.hi.w y) s'
theorem reads_ok (w : Wd X y E C) {n mk s} (hn : n < 2 ^ 32) : Sp (reads X n mk s) (ReadsBirths.Ok y E C mk s) := by
  have k := w.toOk
  refine (readG_ok w).bind fun f hf => (unary_ok k).bind fun u ⟨j, hu⟩ => (readsFrom_ok w).bind fun l hl => ?_
  have h1 := hu.1
  have len : (f :: l).length = n + 1 := by rw [List.length_cons, hl.1, List.length_take, hu.len]; omega
  have ln : ∀ {β : Type} (g : Lk × Dv → β), ((f :: l).map g).length = n + 1 := fun _ => by rw [List.length_map, len]
  obtain ⟨t, ht⟩ : ∃ t, (f :: l)[j]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine (pick_ok k hu (ln _)).bind fun hi e1 => (pickz_ok k hu (ln _)).bind fun e e2 => (lec_ok k).bind fun _ (l1 : _ ≤ 1048574) => (lec_ok k).bind fun _ (l2 : _ ≤ 1048575) =>
    (pick_ok k hu (ln _)).bind fun s' e3 => Sp.pure (show ReadsBirths.Ok y E C mk s ⟨f, hi, s', e⟩ from ?_)
  rw [at_map _ ht] at e1 e2 e3
  have n1 := (hf.1.2 (by omega)).1
  have z : ∀ a ∈ (u.take n).take j, ev y a = 0 := fun a ha => by
    have := List.mem_map_of_mem (f := ev y) ha
    rw [List.take_take, Nat.min_eq_left h1, List.map_take, hu.2, List.take_left' List.length_replicate] at this
    exact List.eq_of_mem_replicate this
  have r := (hl.2 j t ht z (by omega)).2 (by rw [← nte e2]; exact l2)
  rw [n1, ← nte e2, ← weq e1] at r
  exact ⟨Nat.lt_succ_of_le l1, Nat.lt_succ_of_le l2, hf, _, fun h => by subst h; exact (weq e3).symm, r⟩
section
variable {mk s : Dv} {r : Rd} {id pk : W} {v : Nat}
theorem own_step {mk} (d : Der E C base (.secret id pk v mk)) (e lo hi s s') (h : One E C (some mk) e lo hi s s') (p : Der E C base (.liveHd id e lo)) :
    Der E C base (.liveHd id (e + 1) hi) := let ⟨_, a, b⟩ := h; der_lvExtend p (der_own d b a)
theorem ReadsBirths.Ok.rest (h : ReadsBirths.Ok y E C (some mk) s r) (d : Der E C base (.secret id pk v (mk.w y))) (p : Der E C base (.liveHd id (nt y r.f.1.e + 1) (r.f.1.hi.w y))) :
    Der E C base (.liveHd id (nt y r.n) (r.hi.w y)) := let ⟨_, _, _, _, _, k⟩ := h; k (fun e a _ => Der E C base (.liveHd id e a)) (own_step d) p
/-- A live note at the first read's start is one at the last read's end. -/
theorem ReadsBirths.Ok.old (h : ReadsBirths.Ok y E C (some mk) s r) (d : Der E C base (.secret id pk v (mk.w y))) (p : Der E C base (.liveHd id (nt y r.f.1.e) (r.f.1.lo.w y))) :
    Der E C base (.liveHd id (nt y r.n) (r.hi.w y)) := h.rest d (own_step d _ _ _ _ _ (h.2.2.1.2 h.1) p)
theorem birth_ok (w : Wd X y E C) {n : Nt} (h : ReadsBirths.Ok y E C (some mk) s r) (z : n.cm.val y ≠ 0) (d : Der E C base (.secret (n.cm.w y) pk v (mk.w y))) :
    Sp (birth X n r) fun _ => Der E C base (.liveHd (n.cm.w y) (nt y r.n) (r.hi.w y)) :=
  (fileLeaf_ok w).bind fun q hq => (eqd_ok w.toOk).bind fun _ e1 => (eqd_ok w.toOk).mono fun _ e2 => by
    obtain ⟨_, a, b⟩ := h.2.2.1.2 h.1
    rw [e1, weq e2, ← sw n.cm] at hq
    exact h.rest d (der_old (der_own d b a) rfl h.1 (h.2.2.1.1.ep h.1) hq (w_ne z))
theorem ReadsBirths.Ok.seg {lo es} (h : ReadsBirths.Ok y E C none s r) (p : Der E C base (.seg lo es (nt y r.f.1.e + 1) (r.f.1.hi.w y) (r.f.2.w y))) :
    Der E C base (.seg lo es (nt y r.n) (r.hi.w y) (r.s.w y)) := by
  obtain ⟨_, _, _, _, e, k⟩ := h
  rw [← e rfl]; exact k (fun e a s => Der E C base (.seg lo es e a s)) (fun _ _ _ _ _ ⟨_, a, b⟩ p => der_unext p a b) p
end
theorem under_mv (w : Wd X y E C) {a q t p} (hq : Anc y E C q t) (hp : p.length = 20 ∧ Path X y .ys (Dv.val y a) p) (e : ((outs p).getLastD d0).val y = q.1.val y)
    (ne : (a.add (X.cw (hx X.z .em [0]))).val y ≠ 0) (e' : q.2.1.val y = q.2.2.val y) : Moves E C (a.w y) (t.w y) :=
  (under_of w ne hp.2 hp.1).moves (by rw [← last_any hp.1 d0, e, ← Dv.w, ← hq.2, ← weq e']; exact hq.1)
theorem underG_ok (w : Wd X y E C) {a q t} (hq : Anc y E C q t) : Sp (underG X a q) fun _ => Moves E C (a.w y) (t.w y) :=
  (climb_ok w.toOk).bind fun _ hp => (eqd_ok w.toOk).bind fun _ e => (nzd_ok w.toOk).bind fun _ ne => (eqd_ok w.toOk).mono fun _ => under_mv w hq hp e ne
theorem neIf_ok (o : X.Ok y) {g x} : Sp (neIf X g x) fun _ => ev y g = 1 → x.val y ≠ 0 := Sp.chk.mono fun _ h u e => by
  obtain ⟨r, h1, h2⟩ := List.any_eq_true.mp h
  have h2 := of_decide_eq_true h2
  have := has_ok o h2.2
  rw [ksum_cons, ev_add, nz_ok o (rows_ok o h1) h2.1 e, u, one_kmul, ev_k o, ev_nil] at this
  exact absurd ((xz _).symm.trans this) (by decide)
theorem usame_ok (w : Wd X y E C) {a q t} (hq : Anc y E C q t) : Sp (usame X a q) fun _ => Moves E C (a.w y) (t.w y) :=
  (bitOn_ok w.toOk).bind fun b hb => (tieb w.toOk).bind fun _ e0 => (neIf_ok w.toOk).bind fun _ ne => (climb_ok w.toOk).bind fun _ hp => (tie1 w.toOk).bind fun _ e =>
    (tie1 w.toOk).mono fun _ e' => by
    rcases hb with u | u
    · exact under_mv w hq hp (e u) (ne (by rw [ev_add, u, ev_k w.toOk]; rfl)) (e' u)
    · rw [weq (e0 u), hq.2]; exact fun _ _ _ d => d
variable {n : Nat} (hn : n < 2 ^ 32)
include hn
theorem syncNew_ok : Rule.Sound (r0 (syncNew · n)) := fun _ _ _ _ base _ _ _ w _ _ _ => (note_ok w).bind fun _ hx => (reads_ok w hn).bind fun _ hr =>
  (birth_ok w hr hx.2.2.1 (hx.2.2.2 base)).bind fun _ d => lvOut_ok w.toOk hr.2.1 d
theorem syncOld_ok : Rule.Sound (r1 11 (syncOld · n)) := fun _ _ _ _ base _ _ _ w _ hl _ => (note_ok w).bind fun _ hx => (reads_ok w hn).bind fun _ hr =>
  (eqd_ok w.toOk).bind fun _ e1 => (eqd_ok w.toOk).bind fun _ e2 => (eq1_ok w.toOk).bind fun _ e3 => lvOut_ok w.toOk hr.2.1 (hr.old (hx.2.2.2 base) (by
    rw [weq e1, weq e2, nte e3]; exact (g11 (hl (show (11 : K) ≠ 0 by decide))).2))
theorem readNew_ok : Rule.Sound (r0 (readNew · n)) := fun X y E C base _ _ _ w _ _ _ => (hh_ok w.toOk).bind <| by
  rintro ⟨u, s⟩ ⟨⟨a, _, (rfl : u = _), rfl⟩, k⟩
  refine (reads_ok w hn).bind fun r (hr : ReadsBirths.Ok y E C none s r) => (eqd_ok w.toOk).bind fun _ (e : a.val y = _) => seg_out w.toOk (Nat.lt_succ_of_lt hr.1) hr.2.1 (hr.seg ?_)
  obtain ⟨_, p, q⟩ := hr.2.2.1.2 hr.1
  have k : Cl X y .s0 [a.val y] (s.val y) := k
  exact der_uinit p (by rw [Dv.w]; exact k.hs w (by rw [fr_s0, e, val_intA])) q
theorem readOld_ok : Rule.Sound (r1 8 (readOld · n)) := fun _ _ _ _ base _ _ _ w _ hl _ => (reads_ok w hn).bind fun _ hr => (eqd_ok w.toOk).bind fun _ e1 =>
  (eq1_ok w.toOk).bind fun _ e2 => by
    obtain ⟨b, _, dl⟩ := g8 (hl (show (8 : K) ≠ 0 by decide))
    obtain ⟨_, p, q⟩ := hr.2.2.1.2 hr.1
    rw [← weq e1, ← nte e2] at dl
    exact seg_out w.toOk b hr.2.1 (hr.seg (der_unext dl p q))
omit hn
theorem go1_ok {p : Rule} (hp : p.Sound) : App.Sound p.go1 := fun X f y E C base w R hb => have o := w.toOk
  (head_ok o).bind fun l hl => Sp.here.bind fun _ _ => (head_ok o).bind fun u hu => (eqd_ok o).bind fun _ e => (kidG_ok o hb hl).bind fun _ h1 => Sp.chk.bind fun _ h2 =>
    Sp.seek.bind fun _ _ => (hp X y E C base _ _ _ w R h1 fun h => (h (of_decide_eq_true h2)).elim).mono fun _ h => ⟨_, e ▸ hu, h⟩
theorem planS_ok (hn : n < 2 ^ 32) : Plan.Sound (planS n) := fun ks a ha => by
  cases List.mem_singleton.mp ha
  refine go1_ok ?_
  repeat' split
  exacts [syncOld_ok hn, syncNew_ok hn, readOld_ok hn, readNew_ok hn]
end PrimeDesign.CircuitLink.FundsRows
#print axioms PrimeDesign.CircuitLink.FundsRows.planS_ok
