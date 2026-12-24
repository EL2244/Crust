import WalletProgram.TrackedFileInputLemmas
import WalletProgram.StreamingSync
import WalletProgram.QuietLaws
import WalletProgram.TestedAnswers
/-! The streaming host meets Owe: laws on plans in a calm window (LawD), facts of the safety proofs (BF). -/
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HostCore List
open LedgerRules.HushGames (Net Cfg Chain Univ Phs World Hon Drew devB sigOk named keyOf spentIn)
variable {N : Net} {E : Env} (L : Link N E) (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N) (X : LawEg L U)
abbrev vw (g : Cfg N) (k : E.K) (c : Chain N) := viewOf (S := (L.env g).sys) k (keptOf L S g k c)
def Rid (x : E.I) : Prop := ∃ g, ∃ h : Host L g, U.st ⟨g, h⟩ ∧ ∃ q ∈ h.s.pend, q.rid = x
def Jc (j x : E.I) : Prop := ∃ g k co c, U.host g k ∧ U.word co ∧ U.ch c ∧ j = E.hash "job" [E.saltOf k (L.dn co), x, L.dn (HushGames.tipOf c)]
def Job (j x : E.I) : Prop := Rid L U x ∧ Jc L U j x
/-- a pool plan of a single account, built on chain c for act i, owed until en -/
structure Debt (calm tk : Nat → Prop) where
  (g : Cfg N) (i en : Nat) (a : HushGames.Pay N.I) (lg : Bool) (v : Option Nat) (k : E.K) (r : E.I) (p : E.P) (d : E.Cd) (c : Chain N) (o : E.A) (rd : E.Rd) (x : E.Act)
  (short : lg = false) (one : g.grp = none) (host : U.host g k) (sng : ∀ z ∈ S.ks k, ∃ sd ∈ G.seeds, ∃ j < N.accts, z = N.one sd j) (act : U.act i (.pay a false lg v)) (is : Is L k i a false lg v.isSome x) (ch : U.ch c)
  (blt : ∃ o ins pl co, (L.fn g).build o k (vw L S g k c).chain x ins pl co = some p ∧ (∀ n ∈ ins, ∃ e ∈ (vw L S g k c).held, e.x = n ∧ (L.fn g).ok x c.length n e.born = true) ∧
    ∃ es ⊆ (vw L S g k c).held, ins = es.map (·.x) ∧ ∀ l e, es = l ++ [e] → (L.fn g).fits x c.length ((e :: l).map fun e => (e.x, e.born)) = true) (crd : Crds L U G k)
  (plan : U.plan k p) (fnd : FndA L S U k p) (rid : Rid L U r) (calm : calm en) (win : en ≤ c.length + N.life) (tk : tk i)
variable {L S U G}
theorem Debt.hon {calm tk} (d : Debt L S U G calm tk) : ∀ z ∈ S.ks d.k, Hon U G z := fun z m => let ⟨_, a, _, b, e⟩ := d.sng z m; e ▸ .one a b
def Debt.W {calm tk} (d : Debt L S U G calm tk) (l : Nat) : Prop := d.c.length ≤ l ∧ l + N.life / 5 ≤ d.en
def Debt.Due {calm tk} (d : Debt L S U G calm tk) (c : Chain N) : Prop := U.ch c ∧ d.c <:+ c ∧ Born S d.g d.k c ∧ d.W c.length ∧ N.row c.length = N.row d.c.length ∧ ∀ q : E.Q, q.plan = d.p → (vw L S d.g d.k c).due q = true
variable (L S U G)
structure LawD where
  (calm tk : Nat → Prop) (rk : Nat → Nat → Nat) (fu : Nat → Bool) (bp : E.P → Nat → Bool)
  par : N.pace = 10 ∧ L.bound.1 = 19 ∧ N.life ≤ 40 ∧ E.gap = 1000 * N.gap
  time : (∀ t n z, t ≤ E.due t n z ∧ n ≤ E.due t n z ∧ E.due t n z ≤ if n ≤ t then t + 90000 else n + 150000) ∧ 7000 ≤ E.slack ∧ E.gap / 3 ≤ 200000
  job : ∀ {j x y}, Job L U j x → Job L U j y → y = x
  word : ∀ p x, E.aid (E.same p x) = E.aid x
  pool : ∀ {k i y lg v x g a ch ins pl co p} f, Is L k i y false lg v x → (L.fn g).build a k ch x ins pl co = some p → E.redo p f = none
  grid : (∀ e a b, a ≤ b → rk e b ≤ rk e a) ∧ (∀ e l, e ≤ l + N.life → rk e l ≤ 5) ∧ ∀ a b, a ≤ b → fu a → fu b
  full : ∀ {g k b c y}, U.host g k → U.ch (b :: c) → g.born ≤ c.length → N.full b = true → (vw L S g k (b :: c)).chain.head? = some y → fu (E.units y)
  one : ∀ d : Debt L S U G calm tk, E.need d.k d.p = 1 ∧ E.rounds d.p = false ∧ d.g.born < d.c.length ∧ (∀ a ch n, E.fee0 a d.k ch d.p n ≠ 0) ∧ bp d.p 0 = false ∧ ∀ l v a, E.leave l d.p v a = true → a = E.aim l d.p v
  /-- the anchor moves with the grid until the first form, then stays -/
  aim : ∀ (d : Debt L S U G calm tk) {l m}, d.W l → d.W m → l ≤ m → let n := E.aim l d.p none; (n ≠ 0 ∧ n ≤ l) ∧ (rk d.en l ≤ rk d.en m → E.leave m d.p none n = true ∧ E.may d.p none m n = true) ∧
    (E.leave m d.p (n, true) n = true ∧ E.may d.p n m n = true) ∧ ∀ f u s, E.retry d.p f [u] m s n = if m < s + 4 then .wait else if fu u && bp d.p f then .bump (2 * f) else .resend
  grow : ∀ (d : Debt L S U G calm tk) {b c}, d.Due c → U.ch (b :: c) → d.W (c.length + 1) → N.row c.length = N.row (c.length + 1) →
    (∀ y ∈ S.ks d.k, ∀ x ∈ spentIn y 0 c b, ∃ k p, U.plan k p ∧ FndA L S U k p ∧ x = L.up (E.txid p) ∧ ∀ i ∈ E.ins p, i ∉ E.ins d.p) → ∀ q : E.Q, q.plan = d.p → (vw L S d.g d.k (b :: c)).due q = true
  /-- PROVER: on true advice a due plan is proved, and the own prover closes it -/
  prove : ∀ (d : Debt L S U G calm tk) {c e l sg fee} hs s pf, d.Due c → X.At e true c → d.W l → l ≤ c.length → Sgd L U (fun _ => True) d.k d.p sg → sg.length = 1 → Fee d.p fee → let n := E.aim l d.p none
    ∃ f, (L.fn d.g).prove (L.ora e hs s pf) d.k (vw L S d.g d.k c).chain d.p sg fee n = some f ∧ (c.reverse[n - 1]?).map S.anc = some (E.anc f)
  make : ∀ (d : Debt L S U G calm tk) {q : E.Q} {c e l hs s pf f} a rd co, q.plan = d.p → d.Due c → X.At e true c → d.W l → l ≤ c.length → Sgd L U (fun _ => True) d.k d.p q.sigs → q.sigs.length = 1 → Fee d.p q.fee →
    (L.fn d.g).prove (L.ora e hs s pf) d.k (vw L S d.g d.k c).chain d.p q.sigs q.fee (E.aim l d.p none) = some f → ∃ w ∈ (L.make a d.k q f none rd co).1, E.is w f = true
  fee : ∀ (d : Debt L S U G calm tk) {sg fee n f w}, Prv L S U d.k d.p sg fee n f → Fee d.p fee → E.is w f = true → N.fee (L.form w) = fee ∧ (bp d.p fee = false → N.top (L.form w) ≤ fee ∨ d.a.cap < 2 * fee)
  valid : LawV L S U G fun p => ∃ d : Debt L S U G calm tk, d.p = p
  /-- DEVICE: it answers its own host's request, on pages that name the account -/
  dev : ∀ (d : Debt L S U G calm tk) {u sd} co, G.seeds[u]? = some sd → CardOk L U G d.g d.k u d.d → (L.fn d.g).cdAcct d.d = E.acct d.p → let q := (d.g.grp, Req.press d.r (E.req d.o d.k d.p d.rd d.d))
    ∃ pg y sg z, L.dev sd q co = some (pg, .pressed d.r y, sg) ∧ N.read pg = some z ∧ (∀ e rd, E.good (L.ora e [] sg []) d.k d.p rd d.d y = true) ∧
      ∀ s n, z = .pay s n → Drew U G u q z (.pressed d.r y, sg) → ∃ j < N.accts, s.lab = some (true, N.nm j) ∧ N.avk (N.one sd j) = s.src
variable {L S U G X} (C : LawC L S U) (P : LawP L S U G) (Y : LawD L S U G X) (d : Debt L S U G Y.calm Y.tk)
theorem pick_fits {T : Sys} (v : View T) (p a) : ∀ l e, (v.pick p a).2 = l ++ [e] → a.fits (e :: l) = true := by
  refine foldlRecOn (motive := fun r => ∀ l e, r = l ++ [e] → a.fits (e :: l) = true) _ _ (foldlRecOn (motive := fun r => ∀ l e, r = l ++ [e] → a.fits (e :: l) = true) _ _ (by simp) fun r i q _ => ?_) fun r i y _ => ?_ <;> split <;> try exact i
  · cases f : find? _ _; simpa using i; intro l e z; obtain ⟨rfl, ⟨⟩⟩ := append_inj' z rfl; have := find?_some f; exact (Bool.and_eq_true_iff.1 this).2
  · rename_i f; intro l e z; obtain ⟨rfl, ⟨⟩⟩ := append_inj' z rfl; simp only [Bool.and_eq_true] at f; exact f.1.2
theorem kept_cons {g k b c} : ∃ y, keptOf L S g k (b :: c) = (⟨L.dn (N.id b), L.dn (HushGames.tipOf c), S.anc b, N.time b⟩, y) :: keptOf L S g k c := by unfold keptOf; split <;> exact ⟨_, rfl⟩
def Ext {T : Sys} (a b : View T) : Prop := a.chain <:+ b.chain ∧ ∀ n < a.chain.length, b.ids[n]? = a.ids[n]? ∧ b.ancs[n]? = a.ancs[n]?
theorem vw_ok {g k} : ∀ c, let v := vw L S g k c; Wf v ∧ v.chain.length = c.length ∧ v.ids.size = c.length ∧ v.ancs = (c.reverse.map S.anc).toArray
  | [] => by unfold vw keptOf; split <;> exact ⟨⟨nofun, nofun, nofun⟩, rfl, rfl, rfl⟩
  | b :: c => by
    obtain ⟨y, e⟩ := kept_cons (L := L) (S := S) (g := g) (k := k) (b := b) (c := c); obtain ⟨p, q, r, s⟩ := vw_ok (g := g) (k := k) c; unfold vw at *; rw [e]
    exact ⟨p.push .., congrArg (· + 1) q, (Array.size_push _).trans (congrArg (· + 1) r), (congrArg (Array.push · (S.anc b)) s).trans (by simp)⟩
theorem Ext.trans {T : Sys} {a b c : View T} (x : Ext a b) (y : Ext b c) : Ext a c := ⟨x.1.trans y.1, fun n l => have := y.2 n (Nat.lt_of_lt_of_le l x.1.length_le); ⟨this.1.trans (x.2 n l).1, this.2.trans (x.2 n l).2⟩⟩
theorem vw_ext {g k c} : ∀ {e}, c <:+ e → Ext (vw L S g k c) (vw L S g k e) := by
  rintro _ ⟨l, rfl⟩; induction l with | nil => exact ⟨suffix_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ | cons b l i => ?_
  refine i.trans ?_; obtain ⟨y, e⟩ := kept_cons (L := L) (S := S) (g := g) (k := k) (b := b) (c := l ++ c); obtain ⟨-, q, r, s⟩ := vw_ok (L := L) (S := S) (g := g) (k := k) (l ++ c); unfold vw at *; rw [cons_append, e]
  exact ⟨suffix_cons .., fun n m => ⟨Array.getElem?_push.trans (if_neg (by omega)), Array.getElem?_push.trans (if_neg (by rw [s]; simp at q m ⊢; omega))⟩⟩
def win : Win (L.env d.g) where
  K := d.k; r := d.r; aid := L.aid d.i; p := d.p; l0 := d.c.length; d := d.d
  Vw v := ∃ c, d.Due c ∧ v = vw L S d.g d.k c; Ora a v := ∀ c, d.Due c → v = vw L S d.g d.k c → ∃ e hs s pf, X.At e true c ∧ a = L.ora e hs s pf
  Rid x := Rid L U x; J j x := Job L U j x; Tx w := N.txid (N.tx (L.form w)) = L.up (E.txid d.p)
  inj a b := Y.job a b; oth a b c := (C.du _).symm.trans ((congrArg L.dn ((P.form a b).symm.trans c)).trans (C.du _))
  due := by rintro _ q ⟨c, u, rfl⟩ e; have := Y.par; have := d.win; have w := u.2.2.2.1; rw [(vw_ok c).2.1]; exact ⟨u.2.2.2.2.2 q e, w.1, by have := w.2; omega⟩
theorem vw_W {v} (u : (win C P Y d).Vw v) : d.W v.chain.length ∧ v.ids.size = v.chain.length := by obtain ⟨c, u, rfl⟩ := u; rw [(vw_ok c).2.1]; exact ⟨u.2.2.2.1, (vw_ok c).2.2.1⟩
def Lst (t : Nat) (v : View (L.env d.g).sys) (x : Option Nat × Option (E.Wi × Nat × E.I) × Nat) : Prop := t = 0 ∧ x = (none, none, 0) ∨
  t ≠ 0 ∧ Fee d.p t ∧ ∃ l w i, d.W l ∧ l ≤ v.chain.length ∧ x = (some (E.aim l d.p none), some (w, E.aim l d.p none, i), t) ∧ v.ids[E.aim l d.p none - 1]? = some i
theorem Lst.up {t a b x} (h : Lst Y d t a x) (e : Ext a b) : Lst Y d t b x := h.imp_right (.imp_right (.imp_right fun ⟨l, w, i, p, q, r, s⟩ =>
  ⟨l, w, i, p, Nat.le_trans q e.1.length_le, r, (e.2 _ (by have := (Y.aim d p p (Nat.le_refl _)).1; omega)).1.trans s⟩))
/-- the anchor aimed at -/
theorem Lst.aim {t} {k : St (L.env d.g).sys} {q : (L.env d.g).Q} (h : Lst Y d t k.v q.his) (u : d.W k.v.chain.length) : ∃ l, d.W l ∧ l ≤ k.v.chain.length ∧ E.aim k.v.chain.length d.p (prev k q) = E.aim l d.p none ∧
    (t = 0 ∧ l = k.v.chain.length ∧ q.first = none ∧ q.last = none ∧ q.fee = 0 ∨ t ≠ 0 ∧ q.first = E.aim l d.p none ∧ prev k q = (E.aim l d.p none, true) ∧ q.fee = t ∧ Fee d.p t) := by
  rcases h with ⟨z, e⟩ | ⟨z, f, l, w, i, p, r, e, s⟩ <;> simp only [Prod.mk.injEq] at e
  · exact ⟨_, u, Nat.le_refl _, by simp [prev, e], .inl ⟨z, rfl, e⟩⟩
  · have : prev k q = (E.aim l d.p none, true) := by simp [prev, e, s]
    exact ⟨l, p, r, this ▸ ((Y.one d).2.2.2.2.2 _ _ _ (Y.aim d p u r).2.2.1.1).symm, .inr ⟨z, e.1, this, e.2.2, f⟩⟩
theorem mx_le {l : List Nat} {m} : l.foldl max 0 ≤ m ↔ ∀ y ∈ l, y ≤ m := by rw [foldl_max, Nat.zero_max]; cases h : l.max?; simp_all; exact max?_le_iff h
theorem try_eq {t} {k : St (L.env d.g).sys} {q : (L.env d.g).Q} (h : Lst Y d t k.v q.his) (u : d.W k.v.chain.length) (e : q.plan = d.p) : try' k q = if k.v.chain.length < q.sent + 4 then .wait else
    if Y.fu (((k.v.chain.take (k.v.chain.length - q.sent)).map E.units).foldl max 0) && Y.bp d.p q.fee then .bump (2 * q.fee) else .resend := by
  obtain ⟨l, p, r, a, b⟩ := h.aim Y d u; unfold try'; dsimp only; rw [if_neg (by rcases b with b | b; simp [prev, b]; simp [b]), e]; erw [a]; exact (Y.aim d p u r).2.2.2 ..
def law : (win C P Y d).Law where
  Ext := Ext; Sg l := Sgd (E := E) L U (fun _ => True) d.k d.p l ∧ l.length = 1; Fee f := Fee d.p f ∧ f ≠ 0; Lst := Lst Y d; rk t l := if t = 0 then Y.rk d.en l else 0
  Slack v f := (∀ y ∈ v.chain.head?, ¬Y.fu (E.units y)) ∨ Y.bp d.p f = false
  Mk sg w := ∃ (q : E.Q) (a f b rd co an : _), (L.make a d.k q f b rd co).1 = some w ∧ q.plan = d.p ∧ q.sigs = sg ∧ Prv L S U d.k d.p sg q.fee an f ∧ Fee d.p q.fee
  refl _ := ⟨suffix_rfl, fun _ _ => ⟨rfl, rfl⟩⟩; trans := Ext.trans; len e := e.1.length_le; up a b _ := a.up Y d b
  anti l := by split; exact Y.grid.1 _ _ _ l; exact Nat.le_refl _
  one := ⟨(Y.one d).1, (Y.one d).2.1, fun f => let ⟨_, _, _, _, b, _⟩ := d.blt; Y.pool f d.is b, d.rid, by simp [d.one]⟩
  time := Y.time
  fee := ⟨fun _ _ _ => ⟨.first, (Y.one d).2.2.2.1 _ _ _⟩, (·.2 rfl), by rintro t v _ (⟨z, rfl⟩ | ⟨z, f, _, _, _, _, _, rfl, _⟩); exact ⟨.inl ⟨rfl, rfl⟩, (absurd z ·)⟩; exact ⟨.inr ⟨f, z⟩, fun _ => ⟨rfl, rfl⟩⟩⟩
  form := fun {t a fee k q} u o h _ s f => by
    obtain ⟨l, p, r, e, -⟩ := h.aim Y d (vw_W C P Y d u).1; obtain ⟨c, u, v⟩ := u; obtain ⟨_, hs, sg, pf, t, rfl⟩ := o c u v; dsimp only; erw [e]; rw [v] at r ⊢
    obtain ⟨w, x, y⟩ := Y.prove d hs sg pf u t p ((vw_ok c).2.1 ▸ r) s.1 s.2 f.1; exact ⟨(Y.aim d p p (Nat.le_refl _)).1.1, w, x, by rw [(vw_ok c).2.2.2, getElem?_toArray, getElem?_map]; exact y⟩
  stay := fun {t j k q} u v e h r => by
    obtain ⟨l, p, i, a, b⟩ := h.aim Y d (vw_W C P Y d u).1; obtain ⟨m, -, -, -, c⟩ := (h.up Y d e).aim Y d (vw_W C P Y d v).1; have A := Y.aim d p (vw_W C P Y d v).1 (Nat.le_trans i e.1.length_le)
    dsimp only; erw [a]; refine and_assoc.1 ⟨?_, (e.2 _ (by have := A.1; omega)).2⟩
    rcases b with ⟨rfl, rfl, b, c, -⟩ | ⟨z, b, -⟩; simpa [prev, b, c, win] using A.2.1 r
    have c := c.resolve_left (z ·.1); rw [c.2.2.1, ← Option.some.inj (b.symm.trans c.2.1), b]; exact A.2.2.1
  retry := fun {t k q} u h e => by
    have w := (vw_W C P Y d u).1; obtain ⟨l, p, r, a, b⟩ := h.aim Y d w; have T := try_eq Y d h w e; split at T; rw [T]; assumption; split at T <;> rw [T] <;> rename_i n z
    · simp only [Bool.and_eq_true] at z; have f : q.fee ≠ 0 := fun f => by rw [f, (Y.one d).2.2.2.2.1] at z; cases z.2
      have b := b.resolve_left (f ·.2.2.2.2); refine ⟨by omega, by omega, ⟨.bump (fun _ => b.2.2.2.1 ▸ b.2.2.2.2) (((Y.aim d p w r).2.2.2 _ _ q.sent).trans (by rw [if_neg n, if_pos (Bool.and_eq_true_iff.2 z)])) (by omega), by omega⟩, fun j v x => ?_⟩
      have ln := x.1.length_le; rw [try_eq Y d (h.up Y d x) (vw_W C P Y d v).1 e, if_neg (by omega), if_pos]; refine Bool.and_eq_true_iff.2 ⟨Y.grid.2.2 _ _ (mx_le.2 fun y m => mx_le.1 (Nat.le_refl _) y ?_) z.1, z.2⟩
      obtain ⟨s, x⟩ := x.1; rw [← x, length_append, Nat.add_sub_assoc (by omega), take_length_add_append, map_append]; exact mem_append_right _ m
    · refine fun i => ⟨by omega, ?_⟩; rw [← (b.resolve_left (i ·.1)).2.2.2.1]; cases g : Y.bp d.p q.fee; exact .inr rfl
      refine .inl fun y m f => z (Bool.and_eq_true_iff.2 ⟨Y.grid.2.2 _ _ (mx_le.1 (Nat.le_refl _) _ (mem_map_of_mem ?_)) f, g⟩)
      obtain ⟨s, x⟩ := head?_eq_some_iff.1 m; rw [x] at n ⊢; rw [show (y :: s).length - q.sent = s.length - q.sent + 1 by simp at n ⊢; omega]; exact mem_cons_self
  sent := fun {t n fee w k q} u h lv _ _ f => by
    have v := vw_W C P Y d u; obtain ⟨l, p, r, a, b⟩ := h.aim Y d v.1; cases ((Y.one d).2.2.2.2.2 _ _ _ lv).trans a; have A := (Y.aim d p p (Nat.le_refl _)).1
    exact .inr ⟨f.2, f.1, l, w, k.v.ids.getD (E.aim l d.p none - 1) E.gen, p, r, by rcases b with b | b <;> simp [b], by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl⟩
theorem Hf.prv {t v q h ρ} (a : Hf (law C P Y d) t v q h ρ) : Prv L S U d.k d.p q.sigs h.q.fee h.m.an h.m.w ∧ Fee d.p h.q.fee ∧ h.q.plan = d.p ∧ h.q.sigs = q.sigs := by
  obtain ⟨j, ⟨⟨c, u, e⟩, -⟩, ⟨-, -, -, -, x, y, o, -, z⟩, f, -⟩ := a; rw [e, vw, viewOf_eq] at z; exact ⟨⟨d.g, o, c, d.host, u.1, z⟩, f.1, x, y⟩
theorem Hf.make {t v q h ρ} (a : Hf (law C P Y d) t v q h ρ) (s : (law C P Y d).Sg q.sigs) (o rd co) : ∃ w ∈ (L.make o d.k h.q h.m.w none rd co).1, E.is w h.m.w = true := by
  obtain ⟨j, ⟨jv, -, jl⟩, ⟨an, -, -, -, x, y, _, or, z⟩, f, -⟩ := a; obtain ⟨l, p, r, e, -⟩ := Lst.aim Y d jl (vw_W C P Y d jv).1; obtain ⟨c, u, v⟩ := jv; obtain ⟨_, _, _, _, t, rfl⟩ := or c u v
  rw [an.trans e, v, ← y] at z; rw [v, (vw_ok c).2.1] at r; rw [← y] at s; exact Y.make d o rd co x u t p r s.1 s.2 f.1 z
end LedgerRules.ConsentProgram.PressSources
