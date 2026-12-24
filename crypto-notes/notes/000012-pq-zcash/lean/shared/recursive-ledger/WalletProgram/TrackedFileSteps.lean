import WalletProgram.TrackedPlanFile
import WalletProgram.PaymentDebt
/-! The tracked file's own steps: press, form, release, retry. top: fee of the last release in this debt, 0 none. -/
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HostCore List
open LedgerRules.HushGames (Phs)
variable {E : Env}
abbrev _root_.LedgerRules.ConsentProgram.Env.Q.his (q : E.Q) := (q.first, q.last, q.fee)
structure Win.Law (Z : Win E) where
  (Ext : View E.sys → View E.sys → Prop) (Sg : List (Nat × E.G) → Prop) (Fee : Nat → Prop) (Lst : Nat → View E.sys → Option Nat × Option (E.Wi × Nat × E.I) × Nat → Prop) (rk : Nat → Nat → Nat) (Slack : View E.sys → Nat → Prop) (Mk : List (Nat × E.G) → E.Wi → Prop)
  (refl : ∀ {v}, Z.Vw v → Ext v v) (trans : ∀ {a b c}, Ext a b → Ext b c → Ext a c) (len : ∀ {a b}, Ext a b → a.chain.length ≤ b.chain.length)
  (up : ∀ {t a b x}, Lst t a x → Ext a b → Z.Vw b → Lst t b x) (anti : ∀ {t a b}, a ≤ b → rk t b ≤ rk t a)
  one : E.need Z.K Z.p = 1 ∧ E.rounds Z.p = false ∧ (∀ y, E.redo Z.p y = none) ∧ Z.Rid Z.r ∧ E.n = 1
  time : (∀ t n z, t ≤ E.due t n z ∧ n ≤ E.due t n z ∧ E.due t n z ≤ if n ≤ t then t + 90000 else n + 150000) ∧ 7000 ≤ E.slack ∧ E.gap / 3 ≤ 200000
  fee : (∀ a ch n, Fee (E.fee0 a Z.K ch Z.p n)) ∧ ¬Fee 0 ∧ ∀ t v x, Lst t v x → (x.2.2 = 0 ∧ x.2.1 = none ∨ Fee x.2.2) ∧ (t ≠ 0 → x.2.1.isSome ∧ x.2.2 = t)
  form : ∀ {t a fee} {k : St E.sys} {q : E.Q}, Z.Vw k.v → Z.Ora a k.v → Lst t k.v q.his → q.sigs ≠ [] → Sg q.sigs → Fee fee → let n := E.aim k.v.chain.length Z.p (prev k q)
    n ≠ 0 ∧ ∃ f, E.prove a Z.K k.v.chain Z.p q.sigs fee n = some f ∧ k.v.ancs[n - 1]? = some (E.anc f)
  stay : ∀ {t} {j k : St E.sys} {q : E.Q}, Z.Vw j.v → Z.Vw k.v → Ext j.v k.v → Lst t j.v q.his → rk t j.v.chain.length ≤ rk t k.v.chain.length → let n := E.aim j.v.chain.length Z.p (prev j q)
    E.leave k.v.chain.length Z.p (prev k q) n = true ∧ E.may Z.p q.first k.v.chain.length n = true ∧ k.v.ancs[n - 1]? = j.v.ancs[n - 1]?
  retry : ∀ {t} {k : St E.sys} {q : E.Q}, Z.Vw k.v → Lst t k.v q.his → q.plan = Z.p → match try' k q with
    | .wait => k.v.chain.length < q.sent + 4 | .stop => False | .resend => t ≠ 0 → q.sent + 4 ≤ k.v.chain.length ∧ Slack k.v t
    | .bump y => q.sent + 4 ≤ k.v.chain.length ∧ q.fee < y ∧ Fee y ∧ ∀ j : St E.sys, Z.Vw j.v → Ext k.v j.v → try' j q = .bump y
  sent : ∀ {t n fee w} {k : St E.sys} {q : E.Q}, Z.Vw k.v → Lst t k.v q.his → E.leave k.v.chain.length Z.p (prev k q) n = true → E.may Z.p q.first k.v.chain.length n = true → n ≠ 0 → Fee fee →
    Lst fee k.v (q.first <|> some n, some (w, n, k.v.ids.getD (n - 1) E.gen), fee)
variable {Z : Win E} (Λ : Z.Law) (σ : List (Nat × E.G) → Prop) (top : Nat) (v : View E.sys) (now : Nat)
def nq (q : E.Q) : E.Q := { q with kept := [], deleg := false, sent := if q.last.isSome then q.sent else 0 }
/-- a form of the file, proved on view j -/
def Hf (q : E.Q) (h : Held E) (ρ : Nat) : Prop := ∃ j : St E.sys, (Z.Vw j.v ∧ Λ.Ext j.v v ∧ Λ.Lst top j.v q.his) ∧ (h.m.an = E.aim j.v.chain.length Z.p (prev j q) ∧ h.m.an ≠ 0 ∧ h.m.rid = E.hash "rid" [Z.r, E.txid Z.p] ∧
  j.v.ancs[h.m.an - 1]? = some (E.anc h.m.w) ∧ h.q.plan = Z.p ∧ h.q.sigs = q.sigs ∧ ∃ a, Z.Ora a j.v ∧ E.prove a Z.K j.v.chain Z.p q.sigs h.q.fee h.m.an = some h.m.w) ∧ Λ.Fee h.q.fee ∧
  (top ≠ 0 → top ≤ h.q.fee ∧ q.sent + 4 ≤ j.v.chain.length) ∧
  (Λ.rk top j.v.chain.length ≤ ρ ∧ (∀ k : St E.sys, Z.Vw k.v → Λ.Ext j.v k.v → want k q h.q.fee = h.q.fee) ∨ Λ.rk top j.v.chain.length < ρ ∧ h.q.fee = q.fee)
def Cm (q : E.Q) : Prop := Z.Vw v ∧ Λ.Lst top v q.his ∧ q.sigs ≠ [] ∧ Λ.Sg q.sigs ∧ σ q.sigs ∧ ∀ w ∈ q.last, Λ.Mk q.sigs w.1
def Win.Law.ρ : Nat := Λ.rk top Z.l0 + 1
inductive Sh (q : E.Q) : Option (E.I × Held E) → Phs → Prop
  | ask : Z.Vw v → Λ.Lst top v q.his → q.sigs = [] → q.last = none → Sh q none (.ask (15 * Λ.ρ top + 87))
  | dg : Cm Λ σ top v q → q.last = none → Sh q none (.wait 0 (15 * Λ.ρ top + 86))
  | idle {n} : Cm Λ σ top v q → q.deleg = false → n ≤ v.chain.length + 4 → q.last = none ∨ q.sent + 4 ≤ n → Sh q none (.wait n (15 * Λ.ρ top + 45))
  | job {n h} : Cm Λ σ top v q → q.deleg = false → n ≤ v.chain.length + 4 → q.last = none → q.sent + 4 ≤ n → h.2.out = true → h.2.w = none → Hf Λ top v (nq q) h.2 (Λ.ρ top) → h.2.t0 ≤ now + 200000 → Sh q (some h) (.wait n (15 * Λ.ρ top + 45))
  | due {h w u ρ} : Cm Λ σ top v q → q.deleg = false → h.2.w = some (w, u) ∧ Λ.Mk q.sigs w → Hf Λ top v (nq q) h.2 ρ → ρ ≤ Λ.ρ top → h.2.t0 ≤ u → u ≤ now + 290000 → Sh q (some h) (.due u (15 * ρ + 1))
/-- bytes w leave on view v at this fee -/
def Gd (w : E.Wi) (fee : Nat) : Prop := ∃ q h ρ, ∃ k : St E.sys, k.v = v ∧ Cm Λ σ top v q ∧ Hf Λ top v q h ρ ∧ h.q.fee = fee ∧ (E.is w h.m.w = true ∧ Λ.Mk q.sigs w) ∧ E.leave v.chain.length Z.p (prev k q) h.m.an = true ∧
  E.may Z.p q.first v.chain.length h.m.an = true ∧ top ≤ fee ∧ (top < fee ∨ Λ.Slack v fee)
inductive Kind (Q : Phs → Prop) (q : E.Q) : Option (E.I × Held E) → List (Out E) → Prop
  | stay {hd ψ} : Sh Λ σ top v now q hd ψ → Q ψ → Kind Q q hd []
  | mk {j h ρ rd} : Cm Λ σ top v q → q.deleg = false → h.out = false → h.w = none → Hf Λ top v (nq q) h ρ → ρ ≤ Λ.ρ top → h.t0 ≤ now + 200000 → Q (.due (E.due h.t0 now h.z) (15 * ρ + 1)) → Kind Q q (some (j, h)) [.make j h.q h.m.an h.m.w none rd]
  | sent {n w x t} : Cm Λ σ q.fee v q → q.deleg = false → q.sent = v.chain.length → Gd Λ σ top v w q.fee → Kind Q q none [.pack n w x t]
def Res (Q : Phs → Prop) (s : State E) (r : R E) : Prop := r.1.sg = s.sg ∧ r.1.pend.map (·.rid) = s.pend.map (·.rid) ∧
  ∃ q hd a m b, Trk Z r.1 q hd ∧ r.2 = a ++ m ++ b ∧ (∀ o ∈ a ++ b, Calm Z o) ∧ Kind Λ σ top v now Q q hd m
variable {Λ σ top v now} {c : Ctx E} {s t : State E} {q y : E.Q} {hd : Option (E.I × Held E)} {k : St E.sys} {Q Q' : Phs → Prop} {φ : Phs} {N : HushGames.Net} {τ : Nat}
theorem Hf.up {h ρ v'} (a : Hf Λ top v q h ρ) (e : Λ.Ext v v') : Hf Λ top v' q h ρ := let ⟨j, ⟨x, y, z⟩, r⟩ := a; ⟨j, ⟨x, Λ.trans y e, z⟩, r⟩
theorem Cm.up {v' σ'} (a : Cm Λ σ top v q) (e : Λ.Ext v v') (u : Z.Vw v') (g : ∀ x, σ x → σ' x) : Cm Λ σ' top v' q := ⟨u, Λ.up a.2.1 e u, a.2.2.1, a.2.2.2.1, g _ a.2.2.2.2.1, a.2.2.2.2.2⟩
theorem Sh.vw (a : Sh Λ σ top v now q hd φ) : Z.Vw v := by cases a <;> first | assumption | exact ‹Cm ..›.1
theorem Sh.up {v' σ' n'} (a : Sh Λ σ top v now q hd φ) (e : Λ.Ext v v') (u : Z.Vw v') (g : ∀ x, σ x → σ' x) (n : now ≤ n') : Sh Λ σ' top v' n' q hd φ := by
  have l := Λ.len e
  cases a with
  | ask _ b d f => exact .ask u (Λ.up b e u) d f | dg a b => exact .dg (a.up e u g) b | idle a b d f => exact .idle (a.up e u g) b (by omega) f
  | job a b d f h i j m o => exact .job (a.up e u g) b (by omega) f h i j (m.up e) (by omega) | due a b d f h i j => exact .due (a.up e u g) b d (f.up e) h i (by omega)
theorem Kind.mono {m} (a : Kind Λ σ top v now Q q hd m) (h : ∀ ψ, Q ψ → Q' ψ) : Kind Λ σ top v now Q' q hd m := by
  cases a with
  | stay a b => exact .stay a (h _ b) | mk a b d e f g i j => exact .mk a b d e f g i (h _ j) | sent a b d e => exact .sent a b d e
theorem Res.mono {r} (a : Res Λ σ top v now Q s r) (h : ∀ ψ, Q ψ → Q' ψ) : Res Λ σ top v now Q' s r := let ⟨x, y, q, hd, a, m, b, z, w, u, k⟩ := a; ⟨x, y, q, hd, a, m, b, z, w, u, k.mono h⟩
theorem Res.to {r} (a : Res Λ σ top v now Q t r) (e : t.sg = s.sg := by rfl) (f : t.pend.map (·.rid) = s.pend.map (·.rid) := by rfl) : Res Λ σ top v now Q s r := ⟨a.1.trans e, a.2.1.trans f, a.2.2⟩
theorem Fr.res {r} (a : Fr Z s q hd r) (b : Sh Λ σ top v now q hd φ) (d : Q φ) : Res Λ σ top v now Q s r := ⟨a.2.1, a.2.2.1, q, hd, r.2, [], [], a.1, by simp, by simpa using a.2.2.2, .stay b d⟩
theorem Fr.thenR {r f} (a : Fr Z s q hd r) (b : Res Λ σ top v now Q r.1 (f r.1)) : Res Λ σ top v now Q s (r.then f) :=
  let ⟨x, y, q, hd, l, m, b, z, w, u, k⟩ := b; ⟨x.trans a.2.1, y.trans a.2.2.1, q, hd, r.2 ++ l, m, b, z, by simp [R.then, w], fun o i => by rw [append_assoc] at i; exact (mem_append.1 i).elim (a.2.2.2 o) (u o), k⟩
theorem Res.thenF {r f} (a : Res Λ σ top v now Q s r) (b : ∀ q hd m, Trk Z r.1 q hd → Kind Λ σ top v now Q q hd m → Fr Z r.1 q hd (f r.1)) : Res Λ σ top v now Q s (r.then f) :=
  let ⟨x, y, q, hd, l, m, e, z, w, u, k⟩ := a; have b := b q hd m z k
  ⟨b.2.1.trans x, b.2.2.1.trans y, q, hd, l, m, e ++ (f r.1).2, b.1, by simp [R.then, w], fun o i => by rw [← append_assoc] at i; exact (mem_append.1 i).elim (u o) (b.2.2.2 o), k⟩
theorem want_nq {x} : want k (nq q) x = want k q x := by unfold want try' prev nq; cases h : q.last <;> simp [h]
theorem Trk.att (a : Trk Z s q hd) (o : s.on c = some k) (u : Z.Vw k.v) : k.k = Z.K ∧ k.attended (clk c s) (E.sys.rid q) = true ∧ k.v.due q = true := by
  obtain ⟨j, x, y, z⟩ := a.arm; cases (on_core' o).symm.trans x; have d := Z.due u a.id.2.1; have f := (Option.filter_eq_some_iff.1 o).2; simp only [Bool.and_eq_true] at f
  refine ⟨y, ?_, d.1⟩; obtain ⟨n, e, l⟩ := (Option.any_eq_true _ _).1 z; simp only [St.attended, f.1.1, a.rid.2, a.id.2.1, e, Bool.true_and, Option.any_some, decide_eq_true_eq] at l ⊢; omega
theorem sgn (Λ : Z.Law) (a : Trk Z s q hd) (e : k.k = Z.K) : signed k q = !q.sigs.isEmpty := by unfold signed; rw [e, a.id.2.1, Λ.one.1]; cases q.sigs <;> simp
theorem Trk.mine (a : Trk Z s q hd) : hd.filter (·.2.q.rid ≠ q.rid) = none := by cases hd; rfl; simp [Option.filter, (a.mem.1 (Option.mem_def.2 rfl)).2, a.rid.2]
/-- a form starts -/
theorem form_me {fee ρ} {n : Bool} (a : Trk Z s q hd) (m : Amb Z c s) (o : s.on c = some k) (ar : c.arr = c.now) (cm : Cm Λ σ top k.v q) (f : fee = 0 ∧ q.last = none ∨ Λ.Fee fee)
    (tp : top ≠ 0 → top ≤ fee ∧ q.sent + 4 ≤ k.v.chain.length) (rk : Λ.rk top k.v.chain.length ≤ ρ ∧ (q.last = none ∨ ∀ j : St E.sys, Z.Vw j.v → Λ.Ext k.v j.v → want j q fee = fee) ∨ Λ.rk top k.v.chain.length < ρ ∧ fee = q.fee ∧ fee ≠ 0)
    (le : ρ ≤ Λ.ρ top) (d : q.deleg = true → q.last = none ∧ ρ = Λ.ρ top ∧ Q (.wait (k.v.chain.length + 4) (15 * Λ.ρ top + 45)))
    (u : ∀ u, c.now ≤ u → u ≤ c.now + (if n then 290000 else 90000) → Q (.due u (15 * ρ + 1))) : Res Λ σ top k.v c.now Q s (form c s q fee n) := by
  obtain ⟨kk, at', du⟩ := a.att o cm.1; have v := m k o; have p := a.id.2.1; have T := Λ.time
  generalize hf : (if fee = 0 then E.fee0 c.a k.k k.v.chain q.plan (E.aim k.v.chain.length q.plan (prev k q)) else fee) = fe
  have ff : Λ.Fee fe ∧ (fee ≠ 0 → fe = fee) := by subst hf; split; exact ⟨kk ▸ p ▸ Λ.fee.1 .., (absurd ‹_› ·)⟩; exact ⟨f.resolve_left fun z => ‹¬_› z.1, fun _ => rfl⟩
  obtain ⟨z, w, pr, an⟩ := Λ.form cm.1 v.2.1 cm.2.1 cm.2.2.1 cm.2.2.2.1 ff.1; obtain ⟨lv, my, -⟩ := Λ.stay cm.1 cm.1 (Λ.refl cm.1) cm.2.1 (Nat.le_refl _)
  have g : k.gate (clk c s) { q with sent := k.v.chain.length, deleg := false, fee := fe } (E.aim k.v.chain.length Z.p (prev k q)) = true := by
    simp only [St.gate, Bool.and_eq_true]; exact ⟨⟨at', du⟩, p ▸ my⟩
  simp only [form, o, hf]; split
  · rename_i e; exfalso; rw [← p] at g lv pr an z; erw [St.made, St.out, if_pos g] at e; simp [kk, pr, an, z, Option.filter, sgn Λ a kk, cm.2.2.1, a.id.2.2.1, lv] at e
  rename_i x k' e; have e := made_eq (Option.filter_eq_some_iff.1 e).1; obtain ⟨-, e1, -, e2, rfl⟩ := out_eq e.1
  have b := a.set (y := { q with sent := if q.last.isSome then q.sent else k.v.chain.length, deleg := false }) a.rid.2 a.id
  obtain ⟨b, sg⟩ := b.act (on_core' o) (Z.due cm.1 p).2.1 (E.sys.rid q); have b := b.fil _ a.mine; have jj := v.2.2 _ (a.rid.2 ▸ Λ.one.2.2.2.1)
  have nn : nq { q with sent := if q.last.isSome then q.sent else k.v.chain.length, deleg := false } = nq q := by unfold nq; cases q.last <;> rfl
  have H (t o z w) : Hf Λ top k.v (nq q) ⟨{ q with sent := k.v.chain.length, deleg := false, fee := fe }, x, t, o, z, w⟩ ρ := by
    refine ⟨k, ⟨cm.1, Λ.refl cm.1, cm.2.1⟩, ⟨p ▸ e.2.2, e.2.2 ▸ p ▸ ‹_ ≠ 0›, p ▸ a.rid.2 ▸ e.2.1, e.2.2 ▸ e2, p, rfl, _, v.2.1, e.2.2 ▸ kk ▸ p ▸ e1⟩, ff.1, fun i => ?_, ?_⟩
    · have := tp i; have l := ((Λ.fee.2.2 _ _ _ cm.2.1).2 i).1; exact ⟨by rw [show _ = fee from ff.2 (by omega)]; exact this.1, by simpa [nq, l] using this.2⟩
    · refine rk.imp (.imp_right fun r j x y => ?_) (.imp_right fun r => (ff.2 r.2).trans r.1); rw [want_nq]; cases l : q.last; simp [want, l]
      have : fe = fee := ff.2 fun z => by rcases f with f | f; simp [l] at f; exact Λ.fee.2.1 (z ▸ f)
      subst this; exact r.resolve_left (by simp [l]) j x y
  have tm (t z) (i : c.now ≤ t) : c.now ≤ E.due t c.now z ∧ E.due t c.now z ≤ t + 90000 := by have := T.1 t c.now z; rw [if_pos i] at this; exact this.2
  split
  · rename_i y i; have dl : q.deleg = false := by cases l : q.deleg; rfl; simp [(d l).1] at i
    exact ⟨sg, upd_rid, _, _, [_], [], [], (b.fil _ rfl).cons _ (.inr ⟨a.rid.2, rfl, rfl⟩) ⟨jj, by rintro _ ⟨⟩; exact (Option.filter_eq_some_iff.1 i).2, (absurd a.rid.2 ·)⟩, rfl, by simp [Calm],
      .stay (.due cm rfl ⟨rfl, cm.2.2.2.2.2 _ (Option.filter_eq_some_iff.1 i).1⟩ (nn ▸ H ..) le (T.1 ..).1 (Nat.le_trans (tm c.arr _ (by omega)).2 (by omega))) (u _ (tm c.arr _ (by omega)).1 (Nat.le_trans (tm c.arr _ (by omega)).2 (by split <;> omega)))⟩
  generalize ht : min (c.arr + E.gap / 3) _ = t0; have t1 : c.now ≤ t0 ∧ t0 ≤ c.now + 200000 := by
    subst ht; refine ⟨Nat.le_min.2 ⟨by omega, ?_⟩, Nat.le_trans (Nat.min_le_left ..) (by omega)⟩; rw [foldl_max, ar]; omega
  generalize pace c "timer" _ = zz
  obtain ⟨t, e3, t2, t3⟩ : ∃ t, (if n = true then (⟨{ q with sent := k.v.chain.length, deleg := false, fee := fe }, x, t0, q.deleg, zz, none⟩ : Held E) else ⟨{ q with sent := k.v.chain.length, deleg := false, fee := fe }, x, c.arr, q.deleg, zz, none⟩) =
      ⟨{ q with sent := k.v.chain.length, deleg := false, fee := fe }, x, t, q.deleg, zz, none⟩ ∧ c.now ≤ t ∧ t ≤ c.now + if n then 200000 else 0 := by cases n; exact ⟨_, rfl, by omega, by omega⟩; exact ⟨_, rfl, t1.1, by rw [if_pos rfl]; exact t1.2⟩
  erw [e3]; have b := b.cons (_, ⟨{ q with sent := k.v.chain.length, deleg := false, fee := fe }, x, t, q.deleg, zz, none⟩) (.inr ⟨a.rid.2, rfl, rfl⟩) ⟨jj, nofun, (absurd a.rid.2 ·)⟩
  have t4 : t ≤ c.now + 200000 := by split at t3 <;> omega
  cases l : q.deleg <;> rw [l] at b
  · have := tm t zz t2; refine ⟨sg, upd_rid, _, _, [], _, [], b, ?_, nofun, .mk (rd := s.rds.lookup q.rid) cm rfl rfl rfl (nn ▸ H ..) le t4 (u _ this.1 (Nat.le_trans this.2 (by split at t3 <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] <;> omega)))⟩
    simp only [e.2.2]; rfl
  · obtain ⟨d1, rfl, d3⟩ := d l; exact ⟨sg, upd_rid, _, _, [_], [], [], b, rfl, by simp [Calm], .stay (.job cm rfl (Nat.le_refl _) d1 (by simp [d1]) rfl rfl (nn ▸ H ..) t4) d3⟩
/-- the phase step relation at pace 10 -/
def Nx (τ l : Nat) (a b : Phs) : Prop := ∀ N : HushGames.Net, N.pace = 10 → a.Next N τ l b
theorem Nx.refl {l} : Nx τ l φ φ := fun _ _ => .inl rfl
theorem Nx.due {l u r} (a : 1000 * τ ≤ u) (b : (u - 1000 * τ) / 7000 + 2 + r < φ.res) : Nx τ l φ (.due u r) := fun _ _ => .inr ⟨by rintro _ _ ⟨⟩; exact a, nofun, .inl b⟩
theorem Nx.wait {l n r} (b : 10 * (n - l) + r < φ.res) : Nx τ l φ (.wait n r) := fun _ e => .inr ⟨nofun, nofun, .inl (by simpa [Phs.new, e] using b)⟩
def Past (l : Nat) (ψ : Phs) : Prop := ∀ n r, ψ = .wait n r → l < n
theorem rk_le (a : Trk Z s q hd) (u : Z.Vw v) : Λ.rk top v.chain.length < Λ.ρ top := Nat.lt_succ_of_le (Λ.anti (Z.due u a.id.2.1).2.1)
theorem top0 (l : Λ.Lst top v q.his) (n : q.last = none) : top = 0 := Classical.byContradiction fun z => by simpa [n] using ((Λ.fee.2.2 _ _ _ l).2 z).1
theorem care_hold {h} (a : Trk Z s q (some h)) (e : y.rid = Z.r) (b : (h.2.out && h.2.w.isNone) = false) : care c y s = (s, []) := by
  have m := a.mem.1 (Option.mem_def.2 rfl); unfold care; split; rfl
  rename_i i; have := (Option.filter_eq_some_iff.1 i).2; simp only [Bool.and_eq_true, all_eq_true] at this; simpa [m.2, e, b] using this.2 _ m.1
theorem poll_me (a : Trk Z s q none) (b : Sh Λ σ top v now q none (.ask (15 * Λ.ρ top + 87))) (d : Q (.ask (15 * Λ.ρ top + 87))) : Res Λ σ top v now Q s (poll c s q) := by
  have := poll_out (Z := Z) (c := c) (s := s) (y := q); unfold poll at *; split; exact (Fr.refl a).res b d
  rename_i e; simp only [e] at this; generalize hφ : Phs.ask _ = φ at b; cases b <;> cases hφ
  refine Fr.res ⟨(a.set ?_ ?_).of _ rfl rfl rfl rfl, rfl, upd_rid, this⟩ (.ask ‹_› ‹_› ‹_› ‹_›) d; exact a.rid.2; exact a.id
theorem care_me (a : Trk Z s q hd) (m : Amb Z c s) (o : s.on c = some k) (ar : c.arr = c.now) (tn : c.now = 1000 * τ) (b : Sh Λ σ top k.v c.now q hd φ) :
    Res Λ σ top k.v c.now (fun ψ => Nx τ k.v.chain.length φ ψ ∧ Past k.v.chain.length ψ ∧ ∀ u r, φ = .due u r → ψ = φ) s (care c q s) := by
  obtain ⟨kk, at', du⟩ := a.att o b.vw; have sg := sgn Λ a kk; have rl := rk_le (Λ := Λ) (top := top) a b.vw
  have same (p : Past k.v.chain.length φ) := (Fr.refl (o := []) a).res (Q := fun ψ => Nx τ k.v.chain.length φ ψ ∧ Past k.v.chain.length ψ ∧ ∀ u r, φ = .due u r → ψ = φ) b ⟨.refl, p, fun _ _ _ => rfl⟩
  have hh : (s.held.all (·.2.q.rid ≠ q.rid)) = hd.isNone := by
    cases hd; simp only [Option.isNone_none, all_eq_true, decide_eq_true_eq]; exact fun h u e => nomatch a.mem.2 ⟨u, e.trans a.rid.2⟩
    have := a.mem.1 (Option.mem_def.2 rfl); simp only [Option.isNone_some, all_eq_false]; exact ⟨_, this.1, by simp [this.2, a.rid.2]⟩
  have fl (x : ∀ h ∈ hd, h.2.out = true ∧ h.2.w = none) : ((s.on c).filter fun k => k.v.due q && !q.stop && !q.nay && s.held.all fun h => h.2.q.rid ≠ q.rid || h.2.out && h.2.w.isNone) = some k := by
    rw [o, Option.filter_some, if_pos]; simp only [du, a.id.2.2, Bool.not_false, Bool.true_and, all_eq_true]; intro h u; by_cases e : h.2.q.rid = q.rid; simp [x h (a.mem.2 ⟨u, e.trans a.rid.2⟩)]; simp [e]
  have F {n r fee} (cm : Cm Λ σ top k.v q) (e : φ = .wait n r) (f : q.last = none ∧ fee = q.fee ∨ q.last ≠ none ∧ (try' k q = .resend ∧ fee = q.fee ∨ try' k q = .bump fee)) (r1 : 15 * Λ.ρ top + 45 ≤ r) (r2 : q.deleg = true → q.last = none ∧ 15 * Λ.ρ top + 86 ≤ r) :
      Res Λ σ top k.v c.now (fun ψ => Nx τ k.v.chain.length φ ψ ∧ Past k.v.chain.length ψ ∧ ∀ u r, φ = .due u r → ψ = φ) s (form c s q fee) := by
    have R := Λ.retry cm.1 cm.2.1 a.id.2.1; have fe := Λ.fee.2.2 _ _ _ cm.2.1; subst e
    refine form_me (ρ := Λ.ρ top) a m o ar cm ?_ (fun z => ?_) ?_ (Nat.le_refl _) (fun z => ⟨(r2 z).1, rfl, .wait (by have := r2 z; simp [Phs.res]; omega), by rintro _ _ ⟨⟩; omega, nofun⟩)
      fun u x y => ⟨.due (by omega) (by simp [Phs.res] at y ⊢; omega), nofun, nofun⟩ <;> rcases f with ⟨f, rfl⟩ | ⟨f, ⟨g, rfl⟩ | g⟩ <;> try rw [g] at R
    exact fe.1; exact fe.1; exact .inr R.2.2.1; exact absurd (top0 cm.2.1 f) z; exact ⟨Nat.le_of_eq (fe.2 z).2.symm, (R z).1⟩; exact ⟨(fe.2 z).2 ▸ Nat.le_of_lt R.2.1, R.1⟩
    exact .inl ⟨by omega, .inl f⟩; exact .inr ⟨rl, rfl, fun z => Λ.fee.2.1 (z ▸ fe.1.resolve_left fun y => f y.2)⟩
    exact .inl ⟨by omega, .inr fun j x y => by simp [want, f, R.2.2.2 j x y, a.id.2.1, Λ.one.2.2.1]⟩
  have G {n r} (cm : Cm Λ σ top k.v q) (e : φ = .wait n r) (r1 : 15 * Λ.ρ top + 45 ≤ r) (r2 : q.deleg = true → q.last = none ∧ 15 * Λ.ρ top + 86 ≤ r) (x : ∀ h ∈ hd, h.2.out = true ∧ h.2.w = none) (z : q.last = none ∧ hd = none ∨ q.sent + 4 ≤ n) :
      Res Λ σ top k.v c.now (fun ψ => Nx τ k.v.chain.length φ ψ ∧ Past k.v.chain.length ψ ∧ ∀ u r, φ = .due u r → ψ = φ) s (care c q s) := by
    have R := Λ.retry cm.1 cm.2.1 a.id.2.1; have : signed k q = true := by simp [sg, cm.2.2.1]
    simp only [care, fl x, at', this, hh]; by_cases i : (q.last.isNone && true && true && hd.isNone) = true
    · rw [if_pos i]; exact F cm e (.inl ⟨by simp_all, rfl⟩) r1 r2
    rw [if_neg i]; cases g : try' k q <;> rw [g] at R <;> dsimp only
    · exact same (by rintro _ _ rfl; cases e; rcases z with z | z; simp [z] at i; omega)
    · exact F cm e ((Classical.em _).imp (⟨·, rfl⟩) (⟨·, .inl ⟨g, rfl⟩⟩)) r1 r2
    · rw [a.id.2.1, Λ.one.2.2.1, if_pos Option.isNone_none]; exact F cm e ((Classical.em _).imp (fun z => ⟨z, by simp [z]⟩) fun z => ⟨z, .inr (by rw [g, if_pos (by simpa [Option.isSome_iff_ne_none])])⟩) r1 r2
    · exact R.elim
  cases b with
  | ask v l e n =>
    have : signed k q = false := by simp [sg, e]
    simp only [care, fl nofun, at', this]; split; exact same nofun; exact same nofun; contradiction; split; exact poll_me a (.ask v l e n) ⟨.refl, nofun, nofun⟩; exact same nofun
    all_goals simp_all
  | dg cm n => exact G cm rfl (by omega) (fun _ => ⟨n, by omega⟩) nofun (.inl ⟨n, rfl⟩)
  | idle cm d _ z => exact G cm rfl (by omega) (by simp [d]) nofun (z.imp_left (⟨·, rfl⟩))
  | job cm d _ _ z x y => exact G cm rfl (by omega) (by simp [d]) (by rintro _ ⟨⟩; exact ⟨x, y⟩) (.inr z)
  | due _ _ w => rw [care_hold a a.rid.2 (by simp [w.1])]; exact same nofun
theorem fire_me {h} (a : Trk Z s q (some h)) (m : Amb Z c s) (o : s.on c = some k) (ar : c.arr = c.now) (tn : c.now = 1000 * τ) (b : Sh Λ σ top k.v c.now q h φ) :
    Res Λ σ top k.v c.now (fun ψ => Nx τ k.v.chain.length φ ψ ∧ (ψ = φ ∨ ∃ u r, ψ = .due u r) ∧ ∀ u r, φ = .due u r → ψ = φ → c.now < u) s (fire c h s) := by
  have mm := a.mem.1 (Option.mem_def.2 rfl); have b0 := b; have T := Λ.time; have J := a.job _ mm.1; have p := a.id.2.1
  cases b with
  | job _ _ _ _ _ _ w => (have : fire c h s = (s, []) := by unfold fire; rw [w]; split <;> first | rfl | contradiction); rw [this]; exact (Fr.refl a).res b0 ⟨.refl, .inl rfl, nofun⟩
  | @due _ w u ρ cm d e f le t0 ub =>
    obtain ⟨e, mk⟩ := e; obtain ⟨kk, at', du⟩ := a.att o cm.1; have b := a.fil (·.1 ≠ h.1) (hd' := none) (by simp [Option.filter])
    simp only [fire, o, e, mm.2, a.file]; split; exact (Fr.refl a).res b0 ⟨.refl, .inl rfl, by rintro _ _ ⟨⟩ _; omega⟩; split
    · generalize pace .. = zz; have t := T.1 h.2.t0 c.now zz; rw [if_neg (by omega)] at t
      exact ⟨rfl, rfl, _, _, [_], [], [], b.cons _ (.inr ⟨mm.2, rfl, rfl⟩) ⟨J.1, by rintro _ ⟨⟩; exact J.2.1 (w, u) e, J.2.2⟩, rfl, by simp [Calm], .stay (.due cm d ⟨rfl, mk⟩ f le t.1 (Nat.le_trans t.2.2 (by omega)))
        ⟨fun _ _ => .inr ⟨by rintro _ _ ⟨⟩; exact tn ▸ t.2.1, nofun, .inr ⟨_, _, rfl, by omega⟩⟩, .inr ⟨_, _, rfl⟩, by rintro _ _ ⟨⟩ z; injection z with z; dsimp only at z; omega⟩⟩
    have f0 := f; obtain ⟨j, ⟨j1, j2, j3⟩, ⟨a1, a2, a3, a4, -⟩, fe, tp, rk⟩ := f; simp only [want_nq] at rk; have R := Λ.retry cm.1 cm.2.1 p; have fq := Λ.fee.2.2 _ _ _ cm.2.1; have ln := Λ.len j2
    have W : want k q h.2.q.fee = h.2.q.fee ∧ (top < h.2.q.fee ∨ Λ.Slack k.v h.2.q.fee) ∨ ∃ y, q.last ≠ none ∧ try' k q = .bump y ∧ want k q h.2.q.fee = y ∧ (y = h.2.q.fee ∨ Λ.rk top j.v.chain.length < ρ) := by
      have z : h.2.q.fee ≠ 0 := fun z => Λ.fee.2.1 (z ▸ fe)
      cases l : q.last; exact .inl ⟨by simp [want, l], .inl (by have := top0 cm.2.1 l; omega)⟩
      have w := rk.imp (·.2 k cm.1 j2) id; simp only [want, l, p, Λ.one.2.2.1, nq, Option.isNone_some, Option.isNone_none, Option.isSome_some, ite_true] at w tp ⊢
      cases g : try' k q <;> simp only [g] at R w ⊢
      · exact .inl ⟨w.elim id (·.2.symm), .inl (Classical.byContradiction fun _ => by have := tp (by omega); omega)⟩
      · have y : q.fee = h.2.q.fee := w.elim id (·.2.symm)
        exact .inl ⟨y, (Classical.em (top = 0)).imp (by omega) fun i => y ▸ (show q.fee = top from (fq.2 i).2) ▸ (R i).2⟩
      · exact .inr ⟨_, nofun, rfl, rfl, w.imp id (·.1)⟩
    have tl : top ≤ h.2.q.fee := (Classical.em (top = 0)).elim (by omega) fun i => (tp i).1
    split
    · rename_i i; simp only [St.leave, St.gate, Bool.and_eq_true, decide_eq_true_eq] at i; have my : E.may Z.p q.first k.v.chain.length h.2.m.an = true := p ▸ i.1.2.1.1.2; have lv := p ▸ i.2
      refine ⟨rfl, upd_rid, _, _, [_], _, [], b.set a.rid.2 a.id, rfl, by simp [Calm], .sent ⟨cm.1, Λ.sent cm.1 cm.2.1 lv my a2 fe, cm.2.2.1, cm.2.2.2.1, cm.2.2.2.2.1, by rintro _ ⟨⟩; exact mk⟩ d rfl ⟨nq q, h.2, ρ, k, rfl, cm, f0, rfl, ⟨J.2.1 _ e, mk⟩, lv, my, tl, ?_⟩⟩
      rcases W with W | ⟨y, l, g, W, -⟩; exact W.2; rw [g] at R; refine .inl ?_; show top < h.2.q.fee; rw [i.1.1.2, W]; by_cases z : top = 0; omega; exact (fq.2 z).2 ▸ R.2.1
    rename_i i; have an := Λ.anti (t := top) ln
    have lt (x : want k q h.2.q.fee = h.2.q.fee) : Λ.rk top k.v.chain.length < Λ.rk top j.v.chain.length := Nat.lt_of_not_le fun z => i <| by
      obtain ⟨s1, s2, s3⟩ := Λ.stay (q := q) j1 cm.1 j2 j3 z; erw [← a1] at s1 s2 s3; simp only [St.leave, St.gate, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨by simp [a.id.2.2.1], x.symm⟩, ⟨⟨⟨at', du⟩, p ▸ s2⟩, by rw [a3, ← p, ← a.rid.2]⟩, s3.trans a4⟩, p ▸ s1⟩
    have sn (z : top ≠ 0) : q.sent + 4 ≤ k.v.chain.length := by have := (tp z).2; simp only [nq, (fq.2 z).1, ite_true] at this; omega
    have key : Λ.Fee (want k q h.2.q.fee) ∧ top ≤ want k q h.2.q.fee ∧ 0 < ρ ∧ (Λ.rk top k.v.chain.length ≤ ρ - 1 ∧ (q.last = none ∨ ∀ j : St E.sys, Z.Vw j.v → Λ.Ext k.v j.v → want j q (want k q h.2.q.fee) = want k q h.2.q.fee) ∨
        Λ.rk top k.v.chain.length < ρ - 1 ∧ want k q h.2.q.fee = q.fee ∧ want k q h.2.q.fee ≠ 0) := by
      by_cases x : want k q h.2.q.fee = h.2.q.fee
      · have := lt x; rw [x]; exact ⟨fe, tl, rk.elim (fun r => Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt this) r.1) (Nat.zero_lt_of_lt ·.1), rk.imp (fun r => ⟨by omega, .inr fun i u v => r.2 i u (Λ.trans j2 v)⟩) fun r => ⟨by omega, r.2, fun z => Λ.fee.2.1 (z ▸ fe)⟩⟩
      · obtain ⟨y, l, g, W, r⟩ := W.resolve_left (x ·.1); rw [g] at R; rw [W] at x ⊢; have r := r.resolve_left x
        exact ⟨R.2.2.1, (Classical.em (top = 0)).elim (by omega) fun z => (fq.2 z).2 ▸ Nat.le_of_lt R.2.1, by omega, .inl ⟨by omega, .inr fun i u v => by simp [want, l, R.2.2.2 i u v, p, Λ.one.2.2.1]⟩⟩
    exact (form_me (ρ := ρ - 1) b (m.to rfl) o ar cm (.inr key.1) (fun z => ⟨key.2.1, sn z⟩) key.2.2.2 (by omega) (by simp [d])
      fun u x y => ⟨.due (by omega) (by simp [Phs.res] at y ⊢; omega), .inr ⟨_, _, rfl⟩, by rintro _ _ ⟨⟩ z; injection z; omega⟩).to
end LedgerRules.ConsentProgram.PressSources
