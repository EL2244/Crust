import WalletProgram.TrackedFileInput
import WalletProgram.LiveShell
/-! One input of the world, seen from the tracked file. -/
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HostCore List
open LedgerRules.HushGames (Phs Net Cfg Sends)
theorem step_eq {E : Env} {c : Ctx E} {s : State E} (a : s.seen ≤ c.now) (b : c.now ≤ s.seen + E.gap) (i) : let x := act c { s with seen := c.now } i
    ∃ n l, step c s i = ({ x.1 with beat := n }, x.2 ++ l) ∧ ∀ o ∈ l, ∃ t, o = .timer t := by
  unfold step; rw [if_neg (by omega)]; unfold R.then; dsimp only; split; exact ⟨_, [], rfl, nofun⟩; exact ⟨_, _, rfl, by simp⟩
/-! A View only grows void. -/
def Wf {S : Sys} (v : View S) : Prop := (∀ e ∈ v.box, e.born ≤ v.chain.length ∧ e.dead ≤ v.chain.length) ∧ (∀ y ∈ v.mined, y.2 ≤ v.chain.length) ∧ ∀ y ∈ v.coins, y.2 ≤ v.chain.length
section
variable {S : Sys} {v : View S} {q : S.Q} (lv : ∀ l, S.lives q (l + 1) = true → S.lives q l = true)
theorem Wf.cut (w : Wf v) (f) : Wf (v.cut f) := by
  refine ⟨fun e m => ?_, fun y m => ?_, fun y m => ?_⟩ <;> simp only [View.cut, trim, mem_map, mem_filter, decide_eq_true_eq, length_drop] at m ⊢
  · obtain ⟨x, ⟨a, b⟩, rfl⟩ := m; have := w.1 x a; split <;> (try dsimp only) <;> omega
  · have := w.2.1 y m.1; omega
  · have := w.2.2 y m.1; omega
theorem grow_mem {k : S.K} {ch} : ∀ (l : List S.N) (box), (box ⊆ l.foldl (learn k ch) box) ∧ ∀ e ∈ l.foldl (learn k ch) box, e ∈ box ∨ e.born ≤ ch.length ∧ e.dead ≤ ch.length
  | [], _ => ⟨fun _ => id, fun _ => .inl⟩
  | x :: l, box => by
    have i := grow_mem (k := k) (ch := ch) l (learn k ch box x); rw [foldl_cons]; unfold learn at i ⊢; split <;> simp only [*, ite_true, ite_false] at i; exact i
    exact ⟨(subset_append_left ..).trans i.1, fun e m => (i.2 e m).elim (fun m => (mem_append.1 m).imp_right fun m => by cases mem_singleton.1 m; exact ⟨Nat.le_refl _, first_le _⟩) .inr⟩
theorem Wf.push (w : Wf v) (k h b) : Wf (v.push k h b) := by
  refine ⟨fun e m => ((grow_mem ..).2 e m).elim (fun m => ?_) id, fun y m => ?_, fun y m => ?_⟩ <;> simp only [View.push, mem_append, mem_map, length_cons] at m ⊢
  · obtain ⟨x, a, rfl⟩ := m; have := w.1 x a; unfold Ent.mark; split <;> (try dsimp only) <;> omega
  · rcases m with ⟨_, _, rfl⟩ | m; simp; have := w.2.1 y m; omega
  · rcases m with ⟨_, _, rfl⟩ | m; simp; have := w.2.2 y m; omega
include lv
theorem void_of {u : View S} (a : ∀ e ∈ v.box, e.dead ≠ 0 → e ∈ u.box) (b : v.mined ⊆ u.mined) (c : v.coins ⊆ u.coins) (l : v.chain.length ≤ u.chain.length) (h : v.void q = true) : u.void q = true := by
  have : ∀ n, S.lives q (v.chain.length + n) = true → S.lives q v.chain.length = true := fun n => by induction n with | zero => exact id | succ n i => exact fun z => i (lv _ z)
  simp only [View.void, Bool.or_eq_true, any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h ⊢
  refine h.imp (.imp (.imp (.imp (.imp fun e x => ⟨a e x.1 x.2.1, x.2⟩) (.imp fun e x => ⟨b x.1, x.2⟩)) (.imp fun e x => ⟨c x.1, x.2⟩)) (.imp_right (by omega))) fun z => ?_
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le l; rw [e]; cases g : S.lives q (_ + n); rfl; rw [this n g] at z; cases z
theorem void_cut {f} : (v.cut f).void q = true → v.void q = true := void_of lv (fun e m z => by obtain ⟨x, a, rfl⟩ := mem_map.1 m; split at z; cases z rfl; rw [if_neg ‹_›]; exact (mem_filter.1 a).1) filter_sublist.subset filter_sublist.subset (by simp [View.cut])
theorem void_next {f k h b} (w : Wf v) (l : v.chain.length ≤ f) : v.void q = true → ((v.cut f).push k h b).void q = true :=
  void_of lv (fun e m z => (grow_mem ..).1 (mem_map.2 ⟨e, mem_map.2 ⟨e, mem_filter.2 ⟨m, by have := w.1 e m; simp; omega⟩, if_neg (by have := w.1 e m; omega)⟩, by simp [Ent.mark, z]⟩))
    (fun y m => mem_append_right _ (mem_filter.2 ⟨m, by have := w.2.1 y m; simp; omega⟩)) (fun y m => mem_append_right _ (mem_filter.2 ⟨m, by have := w.2.2 y m; simp; omega⟩)) (by simp [View.cut, View.push]; omega)
end
variable {N : Net} {E : Env} {L : Link N E} {g : Cfg N} {Z : Win (L.env g)} (Λ : Z.Law) (X : N.I)
/-- the shell's side: bytes name the txid X; the own prover answers -/
structure Shl : Prop where
  tx : ∀ w, Z.Tx w ↔ N.txid (N.tx (L.form w)) = X
  own : ∀ {a ch sg fee an f w}, (L.fn g).prove a Z.K ch Z.p sg fee an = some f → E.is w f = true → Z.Tx w
  prv : ∀ {σ top v q h ρ} e hs sg pf b rd co, Cm Λ σ top v q → Hf Λ top v q h ρ → let y := (L.make (L.ora e hs sg pf) Z.K h.q h.m.w b rd co).1; (b = none → ∃ w ∈ y, E.is w h.m.w = true) ∧ ∀ w ∈ y, E.is w h.m.w = true → Λ.Mk q.sigs w
  (hint : ∀ e b, L.hint e b = e) (lives : ∀ l, E.lives Z.p (l + 1) = true → E.lives Z.p l = true) (wf : ∀ {v}, Z.Vw v → Wf v)
variable (σ : List (Nat × E.G) → Prop) (top : Nat) (v : View (L.env g).sys) (τ : Nat)
abbrev sd (h : Host L g) := Sends (P := L.prog) h.out X
def Done (Q : Phs → Prop) (h b : Host L g) : Prop := (sd X b = sd X h ∧ ∃ q hd ψ, Trk Z b.s q hd ∧ Sh Λ σ top v (1000 * τ) q hd ψ ∧ Q ψ) ∨
  ∃ w q, sd X b = sd X h ++ [L.form w] ∧ Gd Λ σ top v w q.fee ∧ Trk Z b.s q none ∧ Sh Λ σ q.fee v (1000 * τ) q none (.wait (v.chain.length + 4) (15 * Λ.ρ q.fee + 45))
variable {Λ X σ top v τ} (Sl : Shl Λ X) {h b : Host L g} {q : (L.env g).Q} {hd : Option (E.I × Held (L.env g))} {co : E.I} {hs : List N.Hdr} {sg : HushGames.Sigs N.I} {pf : List N.Pf} {Q : Phs → Prop} {φ : Phs}
def Sm (X : N.I) (h b : Host L g) : Prop := b.s.sg = h.s.sg ∧ b.s.pend.map (·.rid) = h.s.pend.map (·.rid) ∧ sd X b = sd X h
theorem Sm.trans {d} (x : Sm X h b) (y : Sm X b d) : Sm X h d := ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩
theorem Sm.seen (x : Sm X h b) : b.s.seen = h.s.seen := congrArg (·.2.2.2) x.1
theorem sd_put {l : List (GOut L)} : sd X (h.put l) = sd X h ++ Sends (P := L.prog) l X := filterMap_append
theorem sd_no {l : List (GOut L)} (x : ∀ s f, (HushGames.Out.send s f : GOut L) ∉ l) : sd X (h.put l) = sd X h := by
  rw [sd_put]; refine append_right_eq_self.2 (filterMap_eq_nil_iff.2 fun o m => ?_); split; exact absurd m (x _ _); rfl
theorem sd_one {s f} : sd X (h.put [.send s f]) = sd X h ++ if N.txid (N.tx f) = X then [f] else [] := by rw [sd_put]; congr 1; refine filterMap_cons.trans ?_; dsimp only; by_cases e : N.txid (N.tx f) = X <;> simp only [e, ite_true, ite_false] <;> rfl
theorem made_eq' {c : Ctx (L.env g)} {s : State (L.env g)} (e : s.seen = c.now) (i) : ∃ n, (step c s i).1 = { (act c s i).1 with beat := n } := by
  obtain ⟨n, l, x, -⟩ := step_eq (c := c) (s := s) (by omega) (by omega) i; rw [x, ← e]; exact ⟨n, rfl⟩
include Sl
theorem emit_fr {o a} (t : Trk Z h.s q hd) (e : h.s.seen = 1000 * τ) (x : Calm Z o) : let b := h.emit (1000 * τ) co a o; Trk Z b.s q hd ∧ Sm X h b := by
  unfold Host.emit; dsimp only; split
  case h_8 => exact ⟨t, rfl, rfl, by rw [sd_one, if_neg (mt (Sl.tx _).2 x), append_nil]⟩
  case h_11 =>
    split; rotate_left; exact ⟨t, rfl, rfl, rfl⟩
    obtain ⟨n, z⟩ := made_eq' (c := ⟨1000 * τ, 1000 * τ, co, a h.e⟩) e (.made ..); have f {w k} := made_fr (E := L.env g) (c := ⟨1000 * τ, 1000 * τ, co, a h.e⟩) (w := w) (kp := k) t x; unfold Sm; dsimp only; rw [z]; exact ⟨f.1.of _ rfl rfl rfl rfl, f.2.1, f.2.2.1, rfl⟩
  all_goals (try split) <;> first | exact ⟨t, rfl, rfl, rfl⟩ | exact ⟨t, rfl, rfl, sd_no (by simp [Option.bind_eq_some_iff])⟩
theorem emits_fr {a} : ∀ (os : List _) {h : Host L g}, Trk Z h.s q hd → h.s.seen = 1000 * τ → (∀ o ∈ os, Calm Z o) → let b := os.foldl (Host.emit · (1000 * τ) co a) h; Trk Z b.s q hd ∧ Sm X h b
  | [], _, t, _, _ => ⟨t, rfl, rfl, rfl⟩
  | o :: os, h, t, e, x => have p := emit_fr Sl (co := co) (a := a) t e (x o mem_cons_self); have r := emits_fr os p.1 (p.2.seen.trans e) fun o m => x o (mem_cons_of_mem _ m); ⟨r.1, p.2.trans r.2⟩
theorem emit_mk {j y ρ bb rd} (t : Trk Z h.s q (some (j, y))) (e : h.s.seen = 1000 * τ) (n : y.w = none) (cm : Cm Λ σ top v q) (d : q.deleg = false) (f : Hf Λ top v (nq q) y ρ) (le : ρ ≤ Λ.ρ top) (t0 : y.t0 ≤ 1000 * τ + 200000) :
    let b := h.emit (1000 * τ) co (L.ora · hs sg pf) (.make j y.q y.m.an y.m.w bb rd)
    Sm X h b ∧ ∃ kp hd, Trk Z b.s { q with kept := kp } hd ∧ (Sh Λ σ top v (1000 * τ) { q with kept := kp } hd (.due (E.due y.t0 (1000 * τ) y.z) (15 * ρ + 1)) ∨ bb ≠ none ∧ hd = none) := by
  obtain ⟨k, ck, kk, -⟩ := t.arm; simp only [Host.emit, show h.s.core = some k from ck, kk]; have M := Sl.prv h.e hs sg pf bb rd co (q := nq q) cm f; generalize L.make .. = r at M
  obtain ⟨m, z⟩ := made_eq' (c := ⟨1000 * τ, 1000 * τ, co, L.ora h.e hs sg pf⟩) e (.made j r.1 r.2); have u := made_me (E := L.env g) (c := ⟨1000 * τ, 1000 * τ, co, L.ora h.e hs sg pf⟩) (w := r.1) (kp := r.2) t n
  unfold Sm; dsimp only; rw [z]; refine ⟨⟨u.1, u.2.1, rfl⟩, r.2, _, u.2.2.of _ rfl rfl rfl rfl, ?_⟩; have T := Λ.time.1 y.t0 (1000 * τ) y.z
  cases i : r.1.filter (E.is · y.m.w)
  · exact .inr ⟨fun z => by obtain ⟨w, x, y⟩ := M.1 z; rw [x] at i; simp [y] at i, rfl⟩
  · have i := Option.filter_eq_some_iff.1 i; exact .inl (.due cm d ⟨rfl, M.2 _ i.1 i.2⟩ f le T.1 (Nat.le_trans T.2.2 (by split <;> omega)))
theorem emits_rs {os} (e : h.s.seen = 1000 * τ) (r : Rs Λ σ top v (1000 * τ) Q (h.s, os)) : let b := os.foldl (Host.emit · (1000 * τ) co (L.ora · hs sg pf)) h
    b.s.sg = h.s.sg ∧ b.s.pend.map (·.rid) = h.s.pend.map (·.rid) ∧ Done Λ X σ top v τ Q h b := by
  obtain ⟨q, hd, l1, m, l2, t0, rfl, cl, kd⟩ := r; simp only [foldl_append]
  obtain ⟨t, s1⟩ := emits_fr Sl (co := co) (a := (L.ora · hs sg pf)) l1 t0 e fun o u => cl o (mem_append_left _ u); generalize foldl _ h l1 = b at t s1; have e := s1.seen.trans e
  have E2 {q hd d} (t : Trk Z (Host.s d) q hd) (e : d.s.seen = 1000 * τ) := emits_fr Sl (co := co) (τ := τ) (a := (L.ora · hs sg pf)) l2 t e fun o u => cl o (mem_append_right _ u)
  cases kd with
  | stay x y => have p := E2 t e; have s := s1.trans p.2; exact ⟨s.1, s.2.1, .inl ⟨s.2.2, _, _, _, p.1, x, y⟩⟩
  | mk a1 a2 a3 a4 a5 a6 a7 a8 =>
    obtain ⟨s2, _, _, t, x⟩ := emit_mk Sl (co := co) (hs := hs) (sg := sg) (pf := pf) (bb := none) t e a4 a1 a2 a5 a6 a7; have p := E2 t (s2.seen.trans e); have s := (s1.trans s2).trans p.2
    exact ⟨s.1, s.2.1, .inl ⟨s.2.2, _, _, _, p.1, x.resolve_right (·.1 rfl), a8⟩⟩
  | @sent n w x u a1 a2 a3 a4 =>
    have p := E2 (d := b.put [.send n (L.form w)]) t e; have tx : Z.Tx w := let ⟨_, _, _, _, _, _, ⟨_, _, ⟨_, _, _, _, _, _, _, _, y⟩, _⟩, _, i, _⟩ := a4; Sl.own y i.1
    exact ⟨p.2.1.trans s1.1, p.2.2.1.trans s1.2.1, .inr ⟨w, q, p.2.2.2.trans (by rw [sd_one, s1.2.2, if_pos ((Sl.tx _).1 tx)]), a4, p.1, .idle a1 a2 (Nat.le_refl _) (.inr (by omega))⟩⟩
omit Sl
def Off (s : State (L.env g)) (τ : Nat) : Prop := ∀ c : Ctx (L.env g), c.now = 1000 * τ → s.on c = none
theorem off_of {s t : State (L.env g)} {c} (o : s.on c = none) (n : c.now = 1000 * τ) (e : t.sg = s.sg) : Off t τ := fun d m => by have := off_sg e o; simpa only [State.on, clk, m, n] using this
def AmH (Z : Win (L.env g)) (co : E.I) (v : View (L.env g).sys) (h : Host L g) : Prop := ∀ n hs sg pf, Am Z ⟨n, n, co, L.ora h.e hs sg pf⟩ v h.s
theorem AmH.to (a : AmH Z co v h) (e : b.e = h.e) (x : b.s.sg.1 = h.s.sg.1) (y : b.s.synced = h.s.synced) : AmH Z co v b := fun n hs sg pf u k m => by
  simp only [State.sg, show b.s.core = some k from m, Option.map_some] at x; obtain ⟨j, p, r⟩ := Option.map_eq_some_iff.1 x.symm; simp only [Prod.mk.injEq] at r
  simpa only [coin, r.1, r.2.1, e] using a n hs sg pf (y ▸ u) j p
theorem Done.mono {Q'} (a : Done Λ X σ top v τ Q h b) (m : ∀ ψ, Q ψ → Q' ψ) {d : Host L g} (e : sd X d = sd X h := by rfl) : Done Λ X σ top v τ Q' d b := by
  unfold Done; rw [e]; exact a.imp_left (.imp_right fun ⟨q, hd, ψ, x, y, z⟩ => ⟨q, hd, ψ, x, y, m _ z⟩)
theorem Rs.beat {x : R (L.env g)} {n l now} (r : Rs Λ σ top v now Q x) (t : ∀ o ∈ l, Calm Z o) : Rs Λ σ top v now Q ({ x.1 with beat := n }, x.2 ++ l) :=
  let ⟨q, hd, a, m, b, u, e, c, k⟩ := r; ⟨q, hd, a, m, b ++ l, u.of _ rfl rfl rfl rfl, by simp [e], fun o i => by rw [← append_assoc] at i; exact (mem_append.1 i).elim (c o) (t o), k⟩
theorem tm_calm {l : List (Out (L.env g))} (t : ∀ o ∈ l, ∃ t, o = .timer t) : ∀ o ∈ l, Calm Z o := fun o m => let ⟨_, e⟩ := t o m; e ▸ trivial
theorem emits_s {n a} : ∀ (os : List _) {h : Host L g}, (∀ a b c d e f, .make a b c d e f ∉ os) → (os.foldl (Host.emit · n co a) h).s = h.s
  | [], _, _ => rfl
  | o :: os, h, x => (emits_s os fun _ _ _ _ _ _ m => x _ _ _ _ _ _ (mem_cons_of_mem _ m)).trans (by show (h.emit n co a o).s = h.s; unfold Host.emit; split <;> first | rfl | exact absurd mem_cons_self (x _ _ _ _ _ _) | (split <;> rfl))
/-- the file is tracked, the host is awake -/
structure StAwake (Z : Win (L.env g)) (co : E.I) (v : View (L.env g).sys) (τ : Nat) (h : Host L g) (q : (L.env g).Q) (hd : Option (E.I × Held (L.env g))) (φ : Phs) : Prop where
  (t : Trk Z h.s q hd) (m : AmH Z co v h) (a : h.s.seen ≤ 1000 * τ ∧ 1000 * τ ≤ h.s.seen + E.gap) (p : Past v.chain.length φ ∨ Off h.s τ)
include Sl
theorem run_me {i n} (a : StAwake Z co v τ h q hd φ) (r : Rids Z h.s) (x : Sh Λ σ top v (1000 * τ) q hd φ) (ok : InOk Λ σ ⟨1000 * τ, 1000 * τ, co, L.ora h.e hs sg pf⟩ { h.s with seen := 1000 * τ } n i) :
    let b := h.run (1000 * τ) co (L.ora · hs sg pf) i
    Done Λ X σ top v τ (fun ψ => Nx τ v.chain.length φ ψ ∧ (Past v.chain.length ψ ∨ Off b.s τ) ∧ (i = .wake → ¬Off h.s τ → ∀ u r, φ = .due u r → ψ = φ → 1000 * τ < u) ∧
      ∀ y, i = .pressed 0 Z.r (some y) → (∀ rd, E.good (L.ora h.e hs sg pf) Z.K Z.p rd Z.d y = true) → ∀ r, ψ ≠ .ask r) h b ∧
    (Dumb i → StAwake Z co v τ b q hd φ ∧ sd X b = sd X h ∧ (Rids Z b.s ∨ ∃ y ∈ b.s.pend, n y.aid)) := by
  intro b; have be (d : Dumb i) : b.e = h.e := (Sf.run Sl.hint (.of a.a.1 rfl .refl) (by unfold Dumb at d; split at d <;> first | rfl | cases d)).2.e
  revert be; unfold b Host.run; generalize hc : (⟨1000 * τ, 1000 * τ, co, L.ora h.e hs sg pf⟩ : Ctx (L.env g)) = c at ok; have n1 : c.now = 1000 * τ := hc ▸ rfl
  obtain ⟨bt, l, e, tl⟩ := step_eq (c := c) (n1 ▸ a.a.1) (n1 ▸ a.a.2) i; rw [← n1] at ok x
  obtain ⟨f, s1, rs⟩ := act_me (s := { h.s with seen := c.now }) (hc ▸ rfl) n1 (a.t.of _) r (hc ▸ a.m _ hs sg pf) x (a.p.imp_right (· c n1)) ok
  dsimp only; rw [e]; generalize act c _ i = y at f s1 rs; intro be; have sn : y.1.seen = 1000 * τ := s1.elim (fun z => (congrArg (·.2.2.2) z).trans n1) fun z => (congrArg (·.2.2.2) z).trans n1
  obtain ⟨e1, -, d⟩ := emits_rs Sl (co := co) (hs := hs) (sg := sg) (pf := pf) (h := { h with s := { y.1 with beat := bt } }) sn (n1 ▸ rs.beat (tm_calm tl))
  refine ⟨d.mono fun ψ w => ⟨w.1, w.2.1.imp_right (off_of · n1 e1), fun u o => n1 ▸ w.2.2.1 u fun z => o (off_of (s := h.s) z n1 rfl), by subst hc; exact w.2.2.2⟩, fun z => ?_⟩
  have f := f z; obtain ⟨t, u⟩ := emits_fr Sl (co := co) (a := (L.ora · hs sg pf)) (y.2 ++ l) (h := { h with s := { y.1 with beat := bt } }) (f.1.of _ rfl rfl rfl rfl) sn fun o m => (mem_append.1 m).elim (f.2.2.2 o) (tm_calm tl o)
  have sg := u.1.trans f.2.1
  exact ⟨⟨t, a.m.to (be z) (congrArg (·.1) sg) (congrArg (·.2.2.1) sg), by rw [u.seen, show _ = _ from sn]; omega, a.p.imp_right fun o => off_of (s := { h.s with seen := c.now }) (o c n1) n1 sg⟩, u.2.2, f.2.2.1.imp (Rids.to · u.2.1) fun z => by rw [emits_s _ fun _ _ _ _ _ _ m => (mem_append.1 m).elim (z.2 _ _ _ _ _ _) fun m => nomatch tl _ m]; exact z.1⟩
theorem run_job {j bb} (a : StAwake Z co v τ h q hd φ) (x : Sh Λ σ top v (1000 * τ) q hd φ) (J : Z.J j Z.r) : let b := h.run (1000 * τ) co (L.ora · hs sg pf) (.proved j bb)
    Done Λ X σ top v τ (fun ψ => Nx τ v.chain.length φ ψ ∧ (Past v.chain.length ψ ∨ Off b.s τ)) h b := by
  unfold Host.run; obtain ⟨bt, l, e, tl⟩ := step_eq (E := L.env g) (c := ⟨1000 * τ, 1000 * τ, co, L.ora h.e hs sg pf⟩) a.a.1 a.a.2 (.proved j bb); dsimp only; rw [e]; simp only [act]
  have E2 {q hd d} (t : Trk Z (Host.s d) q hd) (e : d.s.seen = 1000 * τ) := emits_fr Sl (co := co) (τ := τ) (a := (L.ora · hs sg pf)) l t e (tm_calm tl)
  have of {t : State (L.env g)} (e : t.sg = State.sg { h.s with seen := 1000 * τ }) := a.p.imp_right fun o => off_of (s := { h.s with seen := 1000 * τ }) (o ⟨1000 * τ, 0, co, L.ora h.e [] [] []⟩ rfl) rfl e
  split; rotate_left; (have p := E2 (d := { h with s := { h.s with seen := 1000 * τ, beat := bt } }) (a.t.of _) rfl); exact .inl ⟨p.2.2.2, _, _, _, p.1, x, .refl, of p.2.1⟩
  rename_i y e; obtain ⟨e, w⟩ := Option.filter_eq_some_iff.1 e; have e := lk_mem e; have jb := a.t.job _ e; have z := Z.inj J jb.1; cases a.t.mem.2 ⟨e, z⟩
  cases x with
  | due _ _ u => simp [show y.w = _ from u.1] at w
  | job a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    have t := (a.t.fil (·.1 ≠ j) (hd' := none) (by simp [Option.filter])).cons (j, { y with out := false }) (.inr ⟨z, rfl, rfl⟩) jb
    obtain ⟨s2, _, _, t, x⟩ := emit_mk Sl (co := co) (hs := hs) (sg := sg) (pf := pf) (bb := some bb) (rd := h.s.rds.lookup y.q.rid) (h := { h with s := { h.s with held := _, seen := 1000 * τ, beat := bt } }) (t.of _ rfl rfl rfl rfl) rfl a7 a1 a2 a8 (Nat.le_refl _) a9
    have p := E2 t s2.seen; have s := s2.trans p.2; have T := Λ.time.1 y.t0 (1000 * τ) y.z; refine .inl ⟨s.2.2, ?_⟩
    rcases x with x | ⟨-, rfl⟩; exact ⟨_, _, _, p.1, x, .due T.2.1 (by have : E.due y.t0 (1000 * τ) y.z ≤ _ := T.2.2; dsimp only [Phs.res] at a9 ⊢; split at this <;> omega), .inl nofun⟩
    exact ⟨_, _, _, p.1, .idle a1 a2 a3 (.inl a4), .refl, of s.1⟩
/-- one block from the engine -/
theorem run_feed {f y r z k} (a : h.s.seen ≤ 1000 * τ ∧ 1000 * τ ≤ h.s.seen + E.gap) (ck : h.s.core = some k) : let b := h.run (1000 * τ) co (L.ora · h.hs [] []) (.feed f y r z)
    b.e = h.e ∧ b.s.seen = 1000 * τ ∧ ∃ j, b.s.core = some j ∧ (j.v = k.v ∧ b.s.synced = false ∧ (∀ q hd, Trk Z h.s q hd → Rids Z h.s → Trk Z b.s q hd ∧ Rids Z b.s ∧ sd X b = sd X h) ∨
      ∃ B, j.v = (k.v.cut f).push k.k (hdOf (E := L.env g) y) B ∧ ∀ q hd, Trk Z h.s q hd → Rids Z h.s → j.v.void q = false → ∀ v φ, Sh Λ σ top v (1000 * τ) q hd φ →
      (z = false → Trk Z b.s q hd ∧ Rids Z b.s ∧ sd X b = sd X h) ∧ (AmH Z co v b → Done Λ X σ top v τ (fun ψ => Nx τ v.chain.length φ ψ ∧ (Past v.chain.length ψ ∨ Off b.s τ)) h b)) := by
  unfold Host.run; generalize hc : (⟨1000 * τ, 1000 * τ, co, L.ora h.e h.hs [] []⟩ : Ctx (L.env g)) = c; have n1 : c.now = 1000 * τ := hc ▸ rfl; have cn : c.now / 1000 = τ := by omega
  obtain ⟨bt, l, e, tl⟩ := step_eq (c := c) (n1 ▸ a.1) (n1 ▸ a.2) (.feed f y r z); dsimp only; rw [e]; simp only [act]; have tm {z : LedgerRules.ConsentProgram.Zs (L.env g)} : ∀ o ∈ l, LedgerRules.ConsentProgram.Calm τ z o := fun o m => let ⟨_, e⟩ := tl o m; e ▸ trivial
  split
  · obtain ⟨p, w, -⟩ := emits_kp Sl.hint (co := co) (a := (L.ora · h.hs [] [])) ([.note "feed-refused"] ++ l) (h := { h with s := { h.s with seen := c.now, synced := false, beat := bt } }) n1 (by simpa [LedgerRules.ConsentProgram.Calm] using tm)
    obtain ⟨j, x, e⟩ := Option.map_eq_some_iff.1 ((congrArg LedgerRules.ConsentProgram.Zs.kv p).trans (congrArg (Option.map _) ck)); refine ⟨w.e, (congrArg LedgerRules.ConsentProgram.Zs.seen p).trans n1, j, x, .inl ⟨congrArg (·.2.1) e, congrArg LedgerRules.ConsentProgram.Zs.synced p, fun q hd tr rd => ?_⟩⟩
    obtain ⟨p, u⟩ := emits_fr Sl (co := co) (a := (L.ora · h.hs [] [])) ([.note "feed-refused"] ++ l) (h := { h with s := { h.s with seen := c.now, synced := false, beat := bt } }) (tr.of _) n1 (by simpa [Calm] using tm_calm tl)
    exact ⟨p, rd.to u.2.1, u.2.2⟩
  rename_i i e; simp only [ck, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.some.injEq] at e; obtain ⟨_, ⟨rfl, -⟩, B, -, e⟩ := e; obtain ⟨ik, iv, -, ia⟩ := adopt_eq e
  simp only [foldlM_cons, foldlM_nil, View.take, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_some, Option.pure_def, Option.some.injEq] at iv; obtain ⟨_, ⟨-, rfl⟩, iv⟩ := iv
  generalize ht : ({ h.s with seen := c.now, synced := z && h.s.top ≤ i.v.ids.size, top := max h.s.top i.v.ids.size } : State (L.env g)) = t; have mu := tend_mu (c := c) (s := t) (k := i); have sn : (tend c t i).1.seen = 1000 * τ := (congrArg LedgerRules.ConsentProgram.Zs.seen mu.1).trans (ht ▸ n1)
  simp only [R.then, append_assoc]; obtain ⟨p, w, -⟩ := emits_kp Sl.hint (co := co) (a := (L.ora · h.hs [] [])) ((tend c t i).2 ++ ([.save] ++ l)) (h := { h with s := { (tend c t i).1 with beat := bt } }) sn
    fun o m => (mem_append.1 m).elim (fun m => by have := mu.2 o m; rwa [cn, ← mu.1] at this) fun m => (mem_cons.1 m).elim (by rintro rfl; trivial) (tm o)
  have p := p.trans mu.1; obtain ⟨j, x, e⟩ := Option.map_eq_some_iff.1 (congrArg LedgerRules.ConsentProgram.Zs.kv p); have jv : j.v = i.v := congrArg (·.2.1) e
  refine ⟨w.e, (congrArg LedgerRules.ConsentProgram.Zs.seen p).trans (ht ▸ n1), j, x, .inr ⟨_, jv.trans iv.symm, fun q hd tr rd nv v φ sh => ?_⟩⟩
  have ar : Armed Z i := by obtain ⟨_, u, y⟩ := tr.arm; cases ck.symm.trans u; unfold Armed; rwa [ik, ia]
  have kp : i.v.keep E.fin q = true := by rw [View.keep, Bool.not_eq_true', ← Bool.not_eq_true]; exact fun u => by have := void_cut (by rw [show (L.env g).sys.lives q = E.lives Z.p from tr.id.2.1 ▸ rfl]; exact Sl.lives) u; rw [← jv, nv] at this; cases this
  have T (m) := tend_me (Λ := Λ) (σ := σ) (top := top) (v := v) (φ := φ) (s := t) (hc ▸ rfl) n1 (ht ▸ tr.of _) (ht ▸ rd) ar kp m (n1 ▸ sh); have cl : ∀ o ∈ [.save] ++ l, Calm Z o := by simpa [Calm] using tm_calm tl
  refine ⟨fun u => ?_, fun m => ?_⟩
  · have sy : t.synced = false := by subst ht; simp [u]
    obtain ⟨t1, -, -, t2⟩ := T (fun y => nomatch y.symm.trans sy); have t2 := t2 sy
    obtain ⟨p, u⟩ := emits_fr Sl (co := co) (a := (L.ora · h.hs [] [])) ((tend c t i).2 ++ ([.save] ++ l)) (h := { h with s := { (tend c t i).1 with beat := bt } }) (t2.1.of _ rfl rfl rfl rfl) sn fun o m => (mem_append.1 m).elim (t2.2 o) (cl o)
    exact ⟨p, t1.to u.2.1, u.2.2⟩
  · obtain ⟨-, -, t1, -⟩ := T (hc ▸ AmH.to (b := { h with s := { t with core := i } }) m w.e.symm (congrArg LedgerRules.ConsentProgram.Zs.kv p).symm (congrArg LedgerRules.ConsentProgram.Zs.synced p).symm _ h.hs [] [])
    obtain ⟨e1, -, d⟩ := emits_rs Sl (co := co) (hs := h.hs) (sg := []) (pf := []) (h := { h with s := { (tend c t i).1 with beat := bt } }) sn (n1 ▸ t1.beat cl)
    exact d.mono fun ψ u => ⟨u.1, u.2.1.imp_right (off_of · n1 e1)⟩
theorem run_feeds {m} (x : Sh Λ σ top v (1000 * τ) q hd φ) (qp : q.plan = Z.p) {h0 : Host L g} : ∀ (l : List (Nat × E.Hx × E.Raw × Bool)) (i f) {h : Host L g} {k}, i + l.length = m → l ≠ [] → l.map (·.1) = range' f l.length →
    h.s.seen ≤ 1000 * τ ∧ 1000 * τ ≤ h.s.seen + E.gap → h.s.core = some k → Wf k.v → (Trk Z h.s q hd ∧ Rids Z h.s ∧ sd X h = sd X h0 ∨ k.v.void q = true ∧ k.v.chain.length ≤ f) →
    let b := (l.zipIdx i).foldl (fun h (x, n) => h.run (1000 * τ) co (L.ora · h.hs [] []) (.feed x.1 x.2.1 x.2.2.1 (x.2.2.2 && n + 1 = m))) h
    b.s.synced = true → AmH Z co v b → Done Λ X σ top v τ (fun ψ => Nx τ v.chain.length φ ψ ∧ (Past v.chain.length ψ ∨ Off b.s τ)) h0 b
  | y :: l, i, f, h, k, e, _, r, a, ck, w, p => by
    simp only [map_cons, length_cons, range'_succ, cons.injEq] at r e; obtain ⟨rfl, r⟩ := r; rw [zipIdx_cons, foldl_cons]; dsimp only
    obtain ⟨-, sn, j, cj, u⟩ := run_feed Sl (σ := σ) (top := top) (co := co) (f := y.1) (y := y.2.1) (r := y.2.2.1) (z := y.2.2.2 && i + 1 = m) a ck; generalize h.run .. = b at sn cj u
    have lv : ∀ l, (L.env g).sys.lives q (l + 1) = true → (L.env g).sys.lives q l = true := by rw [show (L.env g).sys.lives q = E.lives Z.p from qp ▸ rfl]; exact Sl.lives
    cases l with
    | nil =>
      intro sy am; change b.s.synced = true at sy; obtain ⟨B, jv, u⟩ := u.resolve_left fun u => nomatch sy.symm.trans u.2.1; obtain ⟨rfl, vw, -⟩ := am 0 [] [] [] sy j cj
      have nv : j.v.void q = false := by have := (Z.due vw qp).1; simp only [View.due, Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.2
      obtain ⟨p1, p2, p3⟩ := p.resolve_right fun p => by rw [jv, void_next lv w p.2 p.1] at nv; cases nv
      exact ((u q hd p1 p2 nv _ φ x).2 am).mono (fun _ => id) p3.symm
    | cons z l =>
      refine run_feeds x qp (z :: l) (i + 1) (y.1 + 1) (by omega) nofun r (by omega) cj ?_ ?_ <;> rcases u with ⟨jv, -, u⟩ | ⟨B, jv, u⟩
      exact jv ▸ w; exact jv ▸ (w.cut _).push ..; exact p.imp (fun p => (u q hd p.1 p.2.1).imp_right (.imp_right (·.trans p.2.2))) fun p => jv ▸ ⟨p.1, by omega⟩
      have ln : j.v.chain.length ≤ y.1 + 1 := by simp [jv, View.push, View.cut]; omega
      cases nv : j.v.void q; rotate_left; exact .inr ⟨rfl, ln⟩
      obtain ⟨p1, p2, p3⟩ := p.resolve_right fun p => by rw [jv, void_next lv w p.2 p.1] at nv; cases nv
      exact .inl (((u q hd p1 p2 nv _ φ x).1 (by simp at e ⊢; omega)).imp_right (.imp_right (·.trans p3)))
omit Sl in
variable (Λ σ) in
def XOk (h : Host L g) : HushGames.In N (Msg E L.Em) (Gp N × Req E) (Rep E) → Prop
  | .act i (.pay x ln lg v) _ hand => (h.s.cards.filter fun d => !hand.isEmpty && !hand.contains d.1) = [] ∧ (∀ y ∈ L.act Z.K i x ln lg v.isSome, E.aid y = L.aid i ∧ Pay Z y ∧ ∀ p, E.aid (E.same p y) = L.aid i ∧ Pay Z (E.same p y)) ∧
      ∀ q ∈ h.s.pend, q.aid = L.aid i → ∀ y ∈ h.s.file q.rid, ∀ f, ∀ x ∈ E.redo y.plan f, E.aid x = L.aid i ∧ Pay Z x
  | .drop i => L.aid i ≠ Z.aid | .rep _ u none => ∀ a x, u ≠ (a, .press Z.r x)
  | .rep _ _ (some (.pressed _ y, sg)) => ∀ rd, ∀ d ∈ h.s.cards, (L.fn g).cdAcct d.2 = E.acct Z.p → E.good (L.ora h.e [] sg []) Z.K Z.p rd d.2 y = true → Λ.Sg [(E.place d.2, y)] ∧ σ [(E.place d.2, y)]
  | .net _ _ _ (.eng _) | .tick => False | _ => True
theorem StAwake.done (a : StAwake Z co v τ b q hd φ) (e : sd X b = sd X h) (x : Sh Λ σ top v (1000 * τ) q hd φ) {R : Phs → Prop} (r : R φ) :
    Done Λ X σ top v τ (fun ψ => Nx τ v.chain.length φ ψ ∧ (Past v.chain.length ψ ∨ Off b.s τ) ∧ R ψ) h b := .inl ⟨e, q, hd, φ, a.t, x, .refl, a.p, r⟩
theorem host_soft {i} (st : E.stream = true) (a : StAwake Z co v τ h q hd φ) (r : Rids Z h.s) (x : Sh Λ σ top v (1000 * τ) q hd φ) (ok : XOk Λ σ h i) : let b := h.step (1000 * τ) co i
    Done Λ X σ top v τ (fun ψ => Nx τ v.chain.length φ ψ ∧ (Past v.chain.length ψ ∨ Off b.s τ) ∧ ∀ u y sg, i = .rep 0 u (some (.pressed Z.r y, sg)) → (∀ rd, E.good (L.ora h.e [] sg []) Z.K Z.p rd Z.d y = true) → ∀ r, ψ ≠ .ask r) h b := by
  have R {j hs sg pf} {d : Host L g} (e : d.s = h.s ∧ d.e = h.e ∧ d.out = h.out) (o : InOk Λ σ ⟨1000 * τ, 1000 * τ, co, L.ora d.e hs sg pf⟩ { d.s with seen := 1000 * τ } (fun _ => False) j) (z : ∀ u y sg, i ≠ .rep 0 u (some (.pressed Z.r y, sg)) := by exact nofun) :=
    (run_me Sl (h := d) ⟨e.1 ▸ a.t, a.m.to e.2.1 (by rw [e.1]) (by rw [e.1]), e.1 ▸ a.a, e.1 ▸ a.p⟩ (e.1 ▸ r) x o).1.mono (d := h) (fun ψ w => (⟨w.1, w.2.1, fun _ _ _ u => absurd u (z _ _ _)⟩ :
      Nx τ v.chain.length φ ψ ∧ _ ∧ ∀ u y sg, i = .rep 0 u (some (.pressed Z.r y, sg)) → (∀ rd, E.good (L.ora h.e [] sg []) Z.K Z.p rd Z.d y = true) → ∀ r, ψ ≠ .ask r)) (congrArg (Sends · X) e.2.2.symm)
  have say : StAwake Z co v τ (h.put [.say 9]) q hd φ := ⟨a.t, a.m, a.a, a.p⟩; obtain ⟨k, ck, kk, -⟩ := a.t.arm; have ck : h.s.core = some k := ck
  unfold Host.step; dsimp only; split
  · split; rotate_left; exact say.done Sl (sd_no (by simp)) x nofun
    rename_i j p ln lg u ag hn _ y e; rw [ck, Option.bind_some, kk] at e; obtain ⟨o1, o2, o3⟩ := ok; have o2 := o2 y e; rw [o1, foldl_nil]; generalize hu : Option.getD _ _ = w
    obtain ⟨a1, s1, r1⟩ := (run_me Sl (co := co) (hs := []) (sg := []) (pf := []) (h := { h with via := u.toList.map (L.aid j, ·) ++ h.via }) (i := .user w) (n := (· = L.aid j)) ⟨a.t, a.m, a.a, a.p⟩ r x
      (by subst hu; cases f : find? _ _; exact o2; exact o3 _ (mem_of_find?_eq_some f) (by have := find?_some f; simp at this; exact this.1.1.1))).2 (by subst hu; cases find? _ _ <;> trivial)
    generalize Host.run _ _ _ _ (.user w) = b at a1 s1 r1; split; rotate_left; exact a1.done Sl s1 x nofun
    rename_i z; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at z; have r1 := r1.resolve_right fun ⟨y, m, e⟩ => z.1.2 y m e
    obtain ⟨a2, s2, r2⟩ := (run_me Sl (co := co) (hs := []) (sg := []) (pf := []) (i := .user (.go .doubt (L.aid j))) (n := fun _ => False) a1 r1 x trivial).2 trivial
    obtain ⟨a3, s3, -⟩ := (run_me Sl (co := co) (hs := []) (sg := []) (pf := []) (i := .user (.pay y)) (n := (· = L.aid j)) a2 (r2.resolve_right nofun) x o2).2 trivial
    exact a3.done Sl (s3.trans (s2.trans s1)) x nofun
  · cases Option.bind _ _; exact say.done Sl (sd_no (by simp)) x nofun; exact R ⟨rfl, rfl, rfl⟩ trivial
  · exact R ⟨rfl, rfl, rfl⟩ trivial
  · rename_i j; suffices ∀ l : List (L.env g).Q, (∀ y ∈ l, y.rid ≠ Z.r) → ∀ b, StAwake Z co v τ b q hd φ ∧ sd X b = sd X h ∧ Rids Z b.s → let d := l.foldl (fun h q => h.run (1000 * τ) co (L.ora · [] [] []) (.user (.drop q.rid))) b; StAwake Z co v τ d q hd φ ∧ sd X d = sd X h from
      have := this _ (fun y m e => ok (by have m := mem_filter.1 m; rw [← a.t.id.1, ← a.t.eq m.1 e]; simpa [eq_comm] using m.2)) h ⟨a, rfl, r⟩; this.1.done Sl this.2 x nofun
    intro l; induction l with | nil => exact fun _ _ p => ⟨p.1, p.2.1⟩ | cons y l ih => ?_
    intro u b p; obtain ⟨a2, s2, r2⟩ := (run_me Sl (co := co) (hs := []) (sg := []) (pf := []) (i := .user (.drop y.rid)) (n := fun _ => False) p.1 p.2.2 x (u y mem_cons_self)).2 trivial
    exact ih (fun z m => u z (mem_cons_of_mem _ m)) _ ⟨a2, s2.trans p.2.1, r2.resolve_right nofun⟩
  · exact R ⟨rfl, rfl, rfl⟩ trivial
  · rw [ck]; exact R ⟨rfl, rfl, rfl⟩ trivial
  · exact R ⟨rfl, rfl, rfl⟩ trivial
  · exact R ⟨rfl, rfl, rfl⟩ trivial
  · exact a.done Sl rfl x nofun
  · exact (run_me Sl (i := .pressed _ _ (some _)) (n := fun _ => False) a r x (fun _ => ⟨nofun, by rintro _ ⟨⟩; exact ok⟩)).1.mono fun ψ w => ⟨w.1, w.2.1, by rintro _ _ _ ⟨⟩; exact w.2.2.2 _ rfl⟩
  · exact R ⟨rfl, rfl, rfl⟩ fun e => absurd (by rw [e]) (ok _ _)
  · exact a.done Sl rfl x nofun
  · exact R ⟨rfl, rfl, rfl⟩ trivial
  · exact R ⟨rfl, rfl, rfl⟩ st
  · rename_i j _; by_cases J : Z.J j Z.r; exact (run_job Sl a x J).mono fun ψ w => ⟨w.1, w.2, nofun⟩; exact R ⟨rfl, rfl, rfl⟩ J
  · exact R ⟨rfl, rfl, rfl⟩ trivial
  all_goals exact ok.elim
end LedgerRules.ConsentProgram.PressSources
