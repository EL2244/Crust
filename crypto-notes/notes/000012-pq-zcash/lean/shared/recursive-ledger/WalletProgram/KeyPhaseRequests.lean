import WalletProgram.KeyPhaseRequestsLemmas
/-! Every request of the key phase is answered or open. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames hiding Env Host In Out step
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} (U : Univ L.prog) (G : HushGames.Env N) (w : World L.prog)
abbrev WH (L : Link N E) := HushGames.Host L.prog
abbrev _root_.LedgerRules.HushGames.Host.ks (h : WH L) : KS (L.env h.st.1) := h.st.2.s.ks
def Will (g : Cfg N) (p : Nat) (q : Gp N × Req E) : Prop := ∃ s y, Ans L G p q s y ∧ Fit L g q.2 y.1 ∧ (∀ id, approves G w p id s = true) ∧ ∀ z n, s ≠ .pay z n
/-- when founding is fair -/
structure Fd where
  (ok : World L.prog → Nat → Prop) (anti : ∀ {w v n}, Le w v → ok v n → ok w n)
  will : ∀ {z w} {j : Nat} {n m p q} {h : WH L}, Mid U G z w → w.hosts[j]? = some h → h.grp = some n → h.file = false → h.ks.found = true → ok w n → h.who G m = some p → Rq h.ks m q → Will G w h.st.1 p q
  r1 : ∀ {z w} {j : Nat} {n} {h : WH L}, Mid U G z w → w.hosts[j]? = some h → h.grp = some n → ok w n → (h.ks.got false).isSome → ((h.ks.got false).bind (L.fn h.st.1).ros1).isSome
variable {U G} (Φ : Fd U G)
def Gd (h : WH L) : Prop := h.grp = none ∨ h.file = true ∨ ∃ n ∈ h.grp, Φ.ok w n
def Opq (i m : Nat) (q : Gp N × Req E) (A : Nat → Prop) : Prop := ∃ k r, w.recs[k]? = some r ∧ (r.h = i ∧ r.m = m ∧ r.q = q ∧ r.lie = false) ∧ r.back = false ∧ r.ans ≠ some none ∧ A k
def Pnd (i : Nat) (h : WH L) (σ : Nat) (A : Nat → Prop) (D : Nat → Gp N × Req E → Prop) : Prop := σ ≤ stage h.ks ∧
  (Gd w Φ h → ∀ m ∈ h.on, ∀ p, h.who G m = some p → ∀ q, Rq h.ks m q → Gt h.ks m q.2 ∨ Opq w i m q (fun k => A k ∨ σ < stage h.ks) ∨ D m q)
variable (G) in
def AllOn (h : WH L) : Prop := ∃ γ ∈ h.g G, ∀ m < γ.mem.length, m ∈ h.on ∧ (h.who G m).isSome
variable (G) in
structure Sq (h : WH L) : Prop where
  (kept : ∀ m ∈ h.on, ∀ p, h.who G m = some p → Kept h.ks m) (whole : h.on ≠ [] → Whole h.ks) (num : 0 < h.passes → 0 < h.beat)
  file : h.on ≠ [] → ∀ γ ∈ h.g G, (h.file = true → ∃ r ∈ h.ks.en.file, γ.key w = some (N.many (L.ro γ.gp r)) ∧ Ft L γ (L.ro γ.gp r)) ∧ (h.file = false → h.ks.found = true ∧ (h.ks.en.file.isSome → γ.mem.length ≤ h.ks.en.seen.length))
  vault : ∀ n ∈ h.grp, h.ks.key.isSome → h.on ≠ [] → ∃ R, ((h.own, n), R) ∈ w.vault
def Prg (h : WH L) (σ : Nat) : Prop := Gd w Φ h → AllOn G h → h.ks.key.isSome ∨ h.passes ≤ σ
def PrPass (h : WH L) (σ : Nat) : Prop := Prg w Φ h σ ∧ (h.on ≠ [] → h.grp = none ∨ h.file = true → 2 ≤ σ)
/-- what a pass adds for its host: place, stage, open requests, devices -/
abbrev Xq := Option (Nat × Nat × (Nat → Prop) × List Nat)
def Ob (X : Xq) (j : Nat) (h : WH L) (σ : Nat) (A : Nat → Prop) : Prop := (σ = 0 ∧ A = fun _ => True) ∨ (σ = 2 ∧ (A = fun _ => False) ∧ (0 < h.beat ∧ (h.grp = none ∨ h.file = true)) ∧ h.on ≠ []) ∨ ∃ o, X = some (j, σ, A, o)
def Iq (X : Xq) (D : Nat → Nat → Gp N × Req E → Prop) : Prop := ∀ j h, w.hosts[j]? = some h → Sq G w h ∧ Prg w Φ h (stage h.ks) ∧ (∀ σ A o, X = some (j, σ, A, o) → h.on ⊆ o ∧ PrPass w Φ h σ) ∧ ∀ σ A, Ob X j h σ A → Pnd w Φ j h σ A (D j)
abbrev No : Nat → Nat → Gp N × Req E → Prop := fun _ _ _ => False
structure Nx (h g : WH L) : Prop where (fix : g.own = h.own ∧ g.grp = h.grp ∧ g.file = h.file ∧ g.beat = h.beat) (on : g.on ⊆ h.on) (ps : g.passes ≤ h.passes)
variable {w Φ} {v z : World L.prog} {h g : WH L} {X : Xq} {D : Nat → Nat → Gp N × Req E → Prop} {i : Nat}
theorem Nx.who (a : Nx h g) : g.who G = h.who G ∧ g.g G = h.g G := ⟨who_eq a.fix.1 a.fix.2.1, by unfold HushGames.Host.g; rw [a.fix.2.1]⟩
theorem Nx.gd (a : Nx h g) (l : Le w v) (x : Gd v Φ g) : Gd w Φ h := by unfold Gd at *; rw [a.fix.2.1, a.fix.2.2.1] at x; exact x.imp_right (.imp_right fun ⟨n, p, q⟩ => ⟨n, p, Φ.anti l q⟩)
theorem Nx.prg {σ τ} (a : Nx h g) (l : Le w v) (k : h.ks.key.isSome → g.ks.key.isSome) (t : σ ≤ τ) (x : Prg w Φ h σ) : Prg v Φ g τ := fun p ⟨γ, q, r⟩ =>
  (x (a.gd l p) ⟨γ, a.who.2 ▸ q, fun m u => ⟨a.on (r m u).1, a.who.1 ▸ (r m u).2⟩⟩).imp k (by have := a.ps; omega)
theorem Nx.ne (a : Nx h g) (x : g.on ≠ []) : h.on ≠ [] := fun e => x (by simpa [e] using a.on)
theorem Nx.pr2 {σ} (a : Nx h g) (l : Le w v) (k : h.ks.key.isSome → g.ks.key.isSome) (x : PrPass w Φ h σ) : PrPass v Φ g σ := ⟨a.prg l k (Nat.le_refl _) x.1, fun o u => x.2 (a.ne o) (by simpa only [a.fix] using u)⟩
theorem Nx.ob {j σ A} (a : Nx h g) (x : Ob X j g σ A) : Ob X j h σ A := x.imp_right (.imp_left fun ⟨p, q, r, s⟩ => ⟨p, q, by simpa only [a.fix] using r, a.ne s⟩)
theorem Opq.imp {m q A B} (x : Opq w i m q A) (a : ∀ k, A k → B k) : Opq w i m q B := let ⟨k, r, p, q, s, t, u⟩ := x; ⟨k, r, p, q, s, t, a k u⟩
theorem g_mem {γ} (a : h.g G = some γ) : γ ∈ G.grps := let ⟨_, _, z⟩ := Option.bind_eq_some_iff.1 a; mem_of_getElem? z
theorem KWq.at (k : KWq U G w) {j : Nat} (a : w.hosts[j]? = some h) : KH U G w h := k.hs h (mem_append_left _ (mem_of_getElem? a))
theorem KI.gr (k : KH U G w h) {γ} (a : h.g G = some γ) : KG w γ h.st.1 h.ks ∧ h.own ∈ γ.hon ∧ h.st.1.me = γ.mem.idxOf (some h.own) ∧ ∀ m p, h.who G m = some p ↔ γ.mem[m]? = some (some p) := by
  obtain ⟨n, j, -⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨_, x, y, z, c⟩ := k.many n j; cases a.symm.trans (who_grp j x).1; exact ⟨c, y, z, (who_grp j x).2⟩
theorem KI.cases (k : KH U G w h) : h.grp = none ∨ ∃ γ, h.g G = some γ := by cases j : h.grp; exact .inl rfl; obtain ⟨γ, x, -⟩ := k.many _ j; exact .inr ⟨γ, (who_grp j x).1⟩
theorem ans_scr {r : Rec L.prog} {p s y} (a : r.seen0 G) (b : r.who = some p) (c : Ans L G p r.q s y) : ∀ t ∈ r.scr, t = s := fun t u => by
  obtain ⟨_, x, sd, e, co, pg, _, d, f⟩ := a t u; cases b.symm.trans x; obtain ⟨_, d', f'⟩ := c sd e co; cases d.symm.trans d'; exact Option.some.inj (f.symm.trans f')
theorem ans_pay {r : Rec L.prog} {p s y} (a : r.seen0 G) (b : r.who = some p) (c : Ans L G p r.q s y) (n : ∀ z n, s ≠ .pay z n) : r.pay = none := by
  unfold Rec.pay; split; exact absurd (ans_scr a b c _ ‹_›).symm (n _ _); rfl
variable (Λ : LawsQ L U G)
include Λ
theorem KI.who (k : KH U G w h) {m p} (a : h.who G m = some p) : m < (L.env h.st.1).n ∧ p < G.seeds.length ∧ ((L.env h.st.1).n = 1 ↔ h.grp = none) := by
  rcases k.cases with j | ⟨γ, x⟩
  · obtain ⟨rfl, rfl⟩ := ((who_one j).2 ..).1 a; simp [(k.one j).cfg.1, j, k.own]
  · obtain ⟨c, -, -, y⟩ := k.gr x; have u := (y ..).1 a; have wf := grp_wf Λ.wf (g_mem x); rw [c.n.1]
    exact ⟨(List.getElem?_eq_some_iff.1 u).1, wf.2.2.2.2 p (mem_filterMap.2 ⟨_, mem_of_getElem? u, rfl⟩), by omega, fun j => nomatch x.symm.trans (who_one j).1⟩
theorem will_dev {c p q s y co} (l : p < G.seeds.length) (a : Ans L G p q s y) (f : Fit L c q.2 y.1) : devB G w p q co = some (s, y) := by
  have e := getElem?_eq_getElem l; obtain ⟨pg, b, d⟩ := a _ e co
  have t : L.prog.tags q = [] := Λ.Q.tag b (by revert f; cases q.2 <;> cases y.1 <;> simp [Fit])
  simp only [devB, e, Option.bind_some, t, all_nil, if_true, show L.prog.dev _ q co = _ from b]; exact congrArg (Option.map (·, y)) d
theorem will (m : Mid U G z w) {j : Nat} (a : w.hosts[j]? = some h) (s : Sq G w h) (x : Gd w Φ h) {n p q} (o : n ∈ h.on) (u : h.who G n = some p) (r : Rq h.ks n q) (rq : U.rq p q) : Will G w h.st.1 p q := by
  obtain ⟨k, wi⟩ := mid_kw Λ m; have k := k.at a; have c := k.who Λ u; obtain ⟨gp, q⟩ := q; have r0 := r; obtain ⟨r1, -, r2⟩ := r; dsimp only at r1 r2
  rcases k.cases with e | ⟨γ, e⟩
  · rw [(k.one e).cfg.1] at r1; subst r1; have n1 := c.2.2.2 e; cases q <;> first | exact absurd n1 r2.1 | exact r2.elim | skip
    obtain ⟨_, d, y, b, f⟩ := Λ.Q.one r2.2 rq; exact ⟨_, _, b, by have := f h.st.1.born; rwa [← (k.one e).cfg.1] at this, fun _ => decide_eq_true (Λ.Q.accts.2 ▸ r2.2), nofun⟩
  cases f : h.file
  · rcases x with x | x | ⟨_, x, y⟩; cases e.symm.trans (who_one x).1; cases f.symm.trans x; exact Φ.will m a x f ((s.file (ne_nil_of_mem o) γ e).2 f).1 y u r0
  obtain ⟨kg, -, -, wh⟩ := k.gr e; obtain ⟨R, f1, f2, f3⟩ := (s.file (ne_nil_of_mem o) γ e).1 f; have ro := kg.ros R f1; have wf := grp_wf Λ.wf (g_mem e); have n := kg.n.1; rw [kg.cfg] at r1; subst r1
  cases q <;> simp only [ro] at r2 <;> first | (simp at r2; done) | exact absurd (n.symm.trans r2.1) (by omega) | skip
  cases r2.2; have ph : p ∈ γ.hon := mem_filterMap.2 ⟨_, mem_of_getElem? ((wh ..).1 u), rfl⟩
  obtain ⟨q0, t, n', y, ap⟩ := (wi.key_full Λ.A.M f2).2 p ph; obtain ⟨R0, a1, a2, a3⟩ := wi.ap_key Λ.A ap; obtain ⟨γ', b1, b2, -, rfl, rfl⟩ := (wi.ap ap).2
  have f := Λ.wf; simp only [HushGames.Env.wf, Bool.and_eq_true, decide_eq_true_eq] at f; cases nodup_inj f.1.2 _ b1 _ (g_mem e) b2
  obtain ⟨d, y, b, f⟩ := (Λ.M γ b1).enrol (wi.ap ap).1 a1 (Λ.A.avk a3 (wi.key_hon Λ.A f2) a2) f3 rq
  exact ⟨_, _, b, by have := f h.st.1.born; rwa [← kg.cfg] at this, fun _ => any_eq_true.2 ⟨γ, b1, by simp [f2, ph]⟩, nofun⟩
theorem Iq.soft (I : Iq w Φ X No) (m : Mid U G z w) (n : Mid U G z v) (l : Le w v) (f : ∀ (j : Nat) g, v.hosts[j]? = some g → ∃ h, w.hosts[j]? = some h ∧ g.st = h.st ∧ Nx h g ∧ (g.on ≠ [] → ∀ x ∈ w.vault, x.1.1 = h.own → x ∈ v.vault) ∧
    ∀ m ∈ g.on, ∀ p q A, h.who G m = some p → Will G w h.st.1 p q → Opq w j m q A → Opq v j m q A ∨ D j m q) : Iq v Φ X D := fun j g a => by
  obtain ⟨h, b, e, x, y, o⟩ := f j g a; obtain ⟨s, p, q, r⟩ := I j h b; have ww := x.who (G := G); have k : h.ks.key.isSome → g.ks.key.isSome := by unfold HushGames.Host.ks; rw [e]; exact id
  refine ⟨⟨?_, ?_, fun u => x.fix.2.2.2 ▸ s.num (Nat.lt_of_lt_of_le u x.ps), ?_, ?_⟩, x.prg l k (by unfold HushGames.Host.ks; rw [e]; exact Nat.le_refl _) p, fun σ A c u => (q σ A c u).imp x.on.trans (x.pr2 l k), fun σ A u => ?_⟩
  all_goals try unfold Pnd
  all_goals unfold HushGames.Host.ks; rw [e]; try simp only [ww, x.fix]
  · exact fun m u => s.kept m (x.on u)
  · exact fun c => s.whole (x.ne c)
  · exact fun c γ u => (s.file (x.ne c) γ u).imp_left fun a f => let ⟨r, p, q⟩ := a f; ⟨r, p, key_mono Λ.A (mid_kw Λ m).2 (mid_kw Λ n).2 (le_ap l) (g_mem u) q.1, q.2⟩
  · exact fun n u t c => (s.vault n u t (x.ne c)).imp fun _ z => y c _ z rfl
  · refine (r σ A (x.ob u)).imp_right fun r c t u p d q z => (r (x.gd l c) t (x.on u) p d q z).imp_right fun r => ?_
    have r := r.resolve_right id; refine o t u p q _ d (will Λ m b s (x.gd l c) (x.on u) d z ?_) r
    obtain ⟨_, r0, r1, ⟨rfl, rfl, rfl, r2⟩, r3, -⟩ := r; obtain ⟨_, t1, t2⟩ := (m.who r0 (mem_of_getElem? r1)).2 r2 r3; cases b.symm.trans t1; exact (m.fin.ins.le m.le).rq r0 (mem_of_getElem? r1) p (t2.trans d)
omit Λ in
theorem Opq.app {j m q A l} (e : v.recs = w.recs ++ l) (x : Opq w j m q A) : Opq v j m q A := let ⟨k, r, p, q⟩ := x; ⟨k, r, by rw [e, getElem?_append_left (List.getElem?_eq_some_iff.1 p).1, p], q⟩
omit Λ in
theorem em_op {u os m id q} {c : Prop} (e : Emq G i u v h os) (a : .ask m id q ∈ os) (y : c) : Opq v i m q fun _ => c := by
  obtain ⟨l, e1, e2, e3⟩ := e.recs; obtain ⟨r, p, rfl, -, rfl⟩ := e3 _ _ _ a; obtain ⟨k, t⟩ := mem_iff_getElem?.1 (e1 ▸ mem_append_right u.recs p); have := (e2 r p).1
  exact ⟨k, r, t, ⟨this.1, rfl, rfl, this.2.1⟩, this.2.2.1, by simp [this], y⟩
theorem Sq.le (s : Sq G w h) (m : Mid U G z w) (n : Mid U G z v) (l : Le w v) (y : w.vault ⊆ v.vault) : Sq G v h := ⟨s.kept, s.whole, s.num,
  fun c γ u => (s.file c γ u).imp_left fun a f => let ⟨r, p, q⟩ := a f; ⟨r, p, key_mono Λ.A (mid_kw Λ m).2 (mid_kw Λ n).2 (le_ap l) (g_mem u) q.1, q.2⟩, fun n u t c => (s.vault n u t c).imp fun _ z => y z⟩
omit Λ in
theorem Nx.refl : Nx h h := ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => id, Nat.le_refl _⟩
theorem Iq.oth {j} (I : Iq w Φ X D) (m : Mid U G z w) (n : Mid U G z v) (l : Le w v) (y : w.vault ⊆ v.vault) (a : w.hosts[j]? = some h) (o : ∀ m q A, Opq w j m q A ∨ D j m q → Opq v j m q A) :
    Sq G v h ∧ Prg v Φ h (stage h.ks) ∧ (∀ σ A o, X = some (j, σ, A, o) → h.on ⊆ o ∧ PrPass v Φ h σ) ∧ ∀ σ A, Ob X j h σ A → Pnd v Φ j h σ A (No j) := let ⟨s, p, q, r⟩ := I j h a
  ⟨s.le Λ m n l y, Nx.refl.prg l id (Nat.le_refl _) p, fun σ A c u => (q σ A c u).imp_right (Nx.refl.pr2 l id), fun σ A u => (r σ A u).imp_right fun r c t u p d q z => (r (Nx.refl.gd l c) t u p d q z).imp_right fun r => .inl (o _ _ _ r)⟩
theorem Iq.feed {co x} (I : Iq w Φ X D) (m : Mid U G z w) (n : Mid U G z (feed G i co w x)) (pr : ∀ h ∈ w.hosts[i]?, (∀ m q a, x = .rep m q a → Pre G w h (.rep m q a)) ∧ ∀ m ∈ h.on, (h.who G m).isSome → Hnd m x := by exact fun _ _ => ⟨nofun, fun _ _ _ => nofun⟩)
    (d : ∀ j m q, D j m q → j = i ∧ ∃ h ∈ w.hosts[i]?, ∃ y sg, x = .rep m q (some (y, sg)) ∧ Fit L h.st.1 q.2 y := by exact nofun) : Iq (feed G i co w x) Φ X No := by
  cases a : w.hosts[i]? with
  | none => rw [show LedgerRules.HushGames.feed G i co w x = w by unfold LedgerRules.HushGames.feed; rw [a]]; exact fun j h b => I.oth Λ m m (.refl _) (fun _ => id) b fun _ _ _ u => u.resolve_right fun u => by simpa [a] using (d _ _ _ u).2
  | some h =>
    obtain ⟨k, wi⟩ := mid_kw Λ m; have k := k.at a; obtain ⟨g, b, r, q⟩ := feed_ky Λ (b := h.st.2) a rfl (pr h a).1 k wi n.le n.fin; obtain ⟨_, e, -⟩ := feed_em (E := G) (co := co) (x := x) a
    have l := (feed_fm (E := G) i co w x).le; generalize LedgerRules.HushGames.feed G i co w x = v at *; have f := q.fed; obtain ⟨ls, er, -⟩ := e.recs; intro j t u
    by_cases c : j = i; rotate_left; exact I.oth Λ m n l f.rest.2.2 (f.oth j c ▸ u) fun _ _ _ u => (u.resolve_right fun u => c (d _ _ _ u).1).app er
    subst c; cases f.new.symm.trans u; obtain ⟨s, p, o, y⟩ := I j h a; have s := s.le Λ m n l f.rest.2.2
    have nx : Nx h g := ⟨⟨f.cfg.1, f.cfg.2.1, f.fix.2.2, f.fix.1⟩, f.fix.2.1 ▸ fun _ => id, by have := f.fair; split at this <;> simp at this <;> omega⟩
    have ww := nx.who (G := G); have ky : h.ks.key.isSome → g.ks.key.isSome := by unfold HushGames.Host.ks; rw [q.st]; intro u; dsimp only; rwa [q.ks, q.key u]
    have k1 {m p} (u : h.who G m = some p) (n : (L.env h.st.1).n = 1) : K1 U G w g.own h.st.1 r.1 := by have := q.ki.one (f.cfg.2.1.trans ((k.who Λ u).2.2.1 n)); rw [q.st] at this; exact q.ks ▸ this
    have hn {m p} (o : m ∈ h.on) (u : h.who G m = some p) : Hnd m x := (pr h a).2 m o (by rw [u]; rfl)
    have t0 : stage h.ks ≤ stage r.1 ∧ (Whole h.ks → Whole r.1) ∧ r.1.found = h.ks.found := by
      have t := q.tr; cases t <;> first | exact ⟨Nat.le_refl _, id, rfl⟩ | exact (q.tr.rq (m := 0) nofun).imp_right (.imp_right (·.1))
    refine ⟨⟨?_, ?_, fun u => nx.fix.2.2.2 ▸ s.num (Nat.lt_of_lt_of_le u nx.ps), ?_, ?_⟩, nx.prg l ky (by unfold HushGames.Host.ks; rw [q.st]; exact q.ks ▸ t0.1) p, fun σ A c u => (o σ A c u).imp nx.on.trans (nx.pr2 l ky), fun σ A u => ?_⟩
    all_goals try unfold Pnd
    all_goals unfold HushGames.Host.ks; rw [q.st]; simp only [ww, nx.fix, q.ks, f.fix.2.1]
    · exact fun m o p u => q.tr.kept (hn o u) (k.who Λ u).1 (k1 u) (s.kept m o p u)
    · exact fun c => t0.2.1 (s.whole c)
    · intro o γ u; have kg := (k.gr u).1; have t := q.tr.file kg.ros; rw [kg.n.1] at t
      exact (s.file o γ u).imp (fun a c => let ⟨r, p, q⟩ := a c; ⟨r, (t.1 (by rw [show _ = some r from p]; rfl)).trans p, q⟩) fun a c => (a c).imp t0.2.2.trans t.2
    · exact fun n u t c => (q.new (by rw [u]; rfl) t).elim (s.vault n u · c) fun ⟨y, z⟩ => ⟨_, (e.vault _).2 (.inr ⟨_, q.qs.keep.2 ⟨y, z, rfl⟩, by rw [u]; rfl⟩)⟩
    · obtain ⟨y1, y2⟩ := y σ A (nx.ob u); refine ⟨Nat.le_trans y1 t0.1, fun c m o p u z rq => ?_⟩; obtain ⟨g1, g2⟩ := (q.tr.rq (hn o u)).2.2.2 z
      rcases g2 rq with r0 | ⟨r1, r2⟩; rotate_left
      · exact .inr (.inl ((em_op e ((q.qs.mem (by obtain ⟨_, z⟩ := z; cases z <;> first | rfl | exact rq.2.2.elim)).2 r2) (Nat.lt_of_le_of_lt y1 r1)).imp fun _ => .inr))
      rcases y2 (nx.gd l c) m o p u z r0 with t | t | t; exact .inl (g1 t); exact .inr (.inl ((t.app er).imp fun _ => .imp_right (Nat.lt_of_lt_of_le · t0.1)))
      obtain ⟨-, _, t1, _, _, rfl, t⟩ := d _ _ _ t; cases a.symm.trans t1; exact .inl (q.tr.dl (k1 u) (s.kept m o p u) r0 t)
end LedgerRules.ConsentProgram
