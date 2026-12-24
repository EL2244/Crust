import WalletProgram.EveryInput
/-! All lives of all copies, and what each output means on the true chain. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {T : E.I → Option (Ch E.sys)} {X : E.Pv} {c : Ctx E} {s : State E} {U U' : List E.I} {i : In E}
def slept (c : Ctx E) (s : State E) : Prop := c.now < s.seen ∨ s.seen + E.gap < c.now
instance : Decidable (slept c s) := inferInstanceAs (Decidable (_ ∨ _))
/-- the state on which the input acts -/
def wk (c : Ctx E) (s : State E) : State E := if slept c s then
  { s with core := s.core.map fun k => if c.now < s.seen then boot k.k k.v else k.sleep, pend := s.pend.map shut, held := [], rds := [], asked := [], beat := 0, ok := 0, sureOf := [], seen := c.now } else { s with seen := c.now }
theorem kept_len (k) (L : Ch E.sys) : (kept k L).map (·.1) = L.map (·.1) := by unfold kept; split; exact thin_hd L; rfl
theorem reboot (tr : Truth (S := E.sys) T) {k} (r : Rch T k U) : (boot k.k k.v).v = k.v := by
  obtain ⟨⟨L, -, e, -⟩, -⟩ := inv (Tk_truth tr _) r; have : k.v.tag = E.tag k.k := by rw [e, viewOf_eq]
  rw [(boot_eq ..).2.1]; simp [Option.filter, this]
theorem wk_inv (j : Inv T X s U) : Inv T X (wk c s) (if slept c s then [] else U) := by
  unfold wk; split; rotate_left; exact j.of rfl rfl rfl fun _ => .inl
  refine ⟨⟨by simp only [State.sig, shut_id]; exact j.sig.fn, by simp only [State.sig, shut_st]; exact j.sig.fs, j.sig.load, ?_⟩, fun k u => ?_, fun q u => ⟨⟨mem_map_of_mem u, mem_map_of_mem u⟩, fun k v => ?_⟩, nofun⟩
  · have := j.sig.en; simp only [State.sig, Option.map_map] at this ⊢; split <;> exact this
  · obtain ⟨k0, a, rfl⟩ := Option.map_eq_some_iff.1 u; split; exact .load k0.k (j.core _ a) fun _ => rfl; exact .sleep (j.core _ a)
  · obtain ⟨y, u', rfl⟩ := mem_map.1 u; simp only [State.sig, Option.map_map] at v; obtain ⟨k0, a, rfl⟩ := Option.map_eq_some_iff.1 v
    have := (j.pend y u').2 _ (Option.mem_map_of_mem _ a); dsimp only [Function.comp]; split <;> exact shut_fine this
/-- The step -/
theorem step_ok (tr : Truth (S := E.sys) T) (j : Inv T X s U) (ok : InOk T X c (wk c s) (if slept c s then [] else U) i) : ∃ U', Step T X c (wk c s) (if slept c s then [] else U) i (step c s i) U' := by
  obtain ⟨U', p⟩ := act_step tr (wk_inv (c := c) j) ok; refine ⟨U', ?_⟩
  show Step _ _ _ _ _ _ ((act c (wk c s) i).then _) _; generalize act .. = r at p; generalize (if slept c s then [] else U) = V at p; unfold R.then; dsimp only; split; simpa using p
  refine ⟨p.inv.of rfl rfl rfl fun _ => .inl, fun o u => (mem_append.1 u).elim (fun u => (p.outs o u).imp_right fun a => by cases o <;> exact a) fun u => by cases mem_singleton.1 u; exact .inl trivial,
    p.word.imp_right (.imp_right fun ⟨q, a, b, d⟩ => ⟨q, a, b.imp_right fun ⟨x, y, z⟩ => ⟨x, y, mem_append_left _ z⟩, d⟩), p.keeps,
    fun a y u => (p.news a y u).imp_right fun ⟨x, y, z, w, v, a, b, d, e⟩ => ⟨x, y, z, mem_append_left _ w, v, a, b, d, mem_append_left _ e⟩, p.key, p.boot, p.file⟩
theorem wk_pl : (wk c s).sig.pl = s.sig.pl ∧ (wk c s).sig.st = s.sig.st := by unfold wk; split <;> simp only [State.sig, shut_id, shut_st, and_self]
abbrev nameOf (p : E.I × E.I × E.P) : E.I := E.hash "rid" [p.1, E.txid p.2.2]
/-- armed and not stopped -/
def Act (g : Sig E) (U : List E.I) (p : E.I × E.I × E.P) : Prop := p ∈ g.pl ∧ (p.1, false) ∈ g.st ∧ nameOf p ∈ U
theorem Step.old {r} (p : Step T X c s U i r U') (n : s.core ≠ none) {y} (a : y ∈ r.1.sig.pl) (b : (y.1, false) ∈ s.sig.st) : y ∈ s.sig.pl := by
  refine (p.news n y a).elim id fun ⟨x, l, q, m, e⟩ => ?_; obtain ⟨z, u, v⟩ := mem_map.1 b
  rcases p.keeps n z u with w | ⟨w, -⟩; exact p.inv.sig.fn _ w _ a (congrArg (·.1) v) ▸ mem_map_of_mem u
  rcases ((p.outs _ m).resolve_left id).2.1 with ⟨_, rfl, -⟩ | ⟨_, -, rfl, -⟩ <;> cases w
/-- what is active after a step was active before and is not dropped now, or bears the name that the user's word arms -/
theorem Step.act {r} (p : Step T X c s U i r U') (j : s.core = none → U = []) {y} (a : Act r.1.sig U' y) : U' = U ∧ Act s.sig U y ∧ i ≠ .user (.drop y.1) ∨ ∃ q, U' = E.sys.rid q :: U ∧ q.id ∈ r.1.sig.pl ∧
    (q ∈ s.pend ∧ ((i = .user (.go .plan q.rid) ∨ i = .user (.go .press q.rid)) ∨ ∃ x, i = .user (.pay x) ∧ q.aid = E.aid x) ∨ ∃ x ins, .planned x ins c.co q ∈ r.2) ∧
    (nameOf y = nameOf q.id ∨ Act s.sig U y ∧ y.2.1 ≠ q.aid) := by
  have o (u : nameOf y ∈ U) (v) : Act s.sig U y := ⟨p.old (fun n => by simp [j n] at u) a.1 v, v, u⟩
  rcases p.word with ⟨rfl, w⟩ | ⟨-, rfl⟩ | ⟨q, rfl, h, m, w⟩; exact .inl ⟨rfl, o a.2.2 (w _ a.2.1).1, (w _ a.2.1).2⟩; exact nomatch a.2.2
  exact .inr ⟨q, rfl, m, h, (w y a.1 a.2.1).elim (fun e => .inl (e ▸ rfl)) fun v => (mem_cons.1 a.2.2).imp_right fun u => ⟨o u v.1, v.2⟩⟩
theorem Step.nil {r} (p : Step T X c s U i r U') (j : s.core = none → U = [] ∧ s.pend = []) (n : r.1.core = none) : U' = [] := by
  have z : s.core = none := by cases e : s.core; rfl; obtain ⟨_, a, -⟩ := p.key _ (Option.mem_map_of_mem _ e); simp [State.sig, n] at a
  rcases p.word with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨q, -, ⟨m, -⟩ | ⟨_, _, m⟩, -⟩; exact (j z).1; rfl; simp [(j z).2] at m
  obtain ⟨-, -, -, k, o, -⟩ := (p.outs _ m).resolve_left id; have := o.2.1; simp [State.sig, z] at this
variable (tr : Truth (S := E.sys) T)
include tr
/-- Op: the View is the stateless one on a true chain whose tip was adopted in this life and is fresh, or waived -/
theorem Op.view {g k} (o : Op T c g U k) : ∃ L, T k.v.tip = some L ∧ k.v = viewOf (S := E.sys) k.k (kept k.k L) ∧ k.time ≠ 0 ∧ g.t c ≤ k.got + 900 ∧ (∃ y ∈ L.take 11, g.t c ≤ y.1.time + 900) ∧
    ((E.stream = true → Thin (S := E.sys) k.k (E.thin k.k) ∧ Late (S := E.sys) k.k L) → k.v.box = (viewOf (S := E.sys) k.k L).box) := by
  obtain ⟨M, a⟩ := tip_true (Tk_truth tr _) o.1; have v := (cache (Tk_truth tr _) o.1 a).1; obtain ⟨L, b, rfl⟩ := Option.map_eq_some_iff.1 a
  have f := o.2.2.1; simp only [St.fresh, Bool.and_eq_true, decide_eq_true_eq] at f
  refine ⟨L, b, v, f.1.1, f.1.2, ?_, fun h => ?_⟩
  · obtain ⟨y, m, u⟩ := young_spec (v ▸ f.2); have m := mem_map_of_mem (f := (·.1)) m; rw [map_take, kept_len, ← map_take] at m
    obtain ⟨z, m', e⟩ := mem_map.1 m; exact ⟨z, m', e ▸ u⟩
  · rw [v]; unfold kept; split; exact thin_box (h ‹_›).1 (h ‹_›).2; rfl
/-- a pack: armed file, gate open on the kept true chain, bytes are E.prove's form on a true chain of the same keys, anchor on the chain now -/
theorem pack_spec {g nd w q t0} (h : Spec T X c g U (.pack nd w q t0)) : ∃ k L an f, Op T c g U k ∧ Tk T k.k k.v.tip = some L ∧ Act g U q.id ∧ E.is w f = true ∧
    (∀ j ∈ E.ins q.plan, Unspent (S := E.sys) k.k L j) ∧ (∀ y ∈ L, E.txid q.plan ∉ E.txids y.2) ∧ (E.till q.plan = 0 ∨ L.length ≤ E.till q.plan) ∧ E.lives q.plan L.length = true ∧
    E.may q.plan q.first L.length an = true ∧ (L.reverse[an - 1]?).map (·.1.anc) = some (E.anc f) ∧
    ∃ a i0 L0 sg fee, Tk T k.k i0 = some L0 ∧ E.prove a k.k (L0.map (·.2)) q.plan sg fee an = some f ∧ E.need k.k q.plan ≤ sg.length ∧ X.fine k.k q.id sg := by
  obtain ⟨k, o, hq, ns, q0, m, e1, ⟨-, fi, nd, k0, U0, n, a, co, k1, r0, e0, md⟩, is, lv, -⟩ := h; have t := Tk_truth tr k.k
  obtain ⟨L, x⟩ := tip_true t o.1; obtain ⟨y1, y2, y3, y4, y5⟩ := leave_spec t o.1 md x lv; obtain ⟨z1, z2, z3, z4, z5⟩ := gate_spec t o.1 x y3
  have e : q0.plan = q.plan := congrArg (·.2.2) e1; obtain ⟨L0, x0⟩ := tip_true (Tk_truth tr _) r0; have p := (out_eq y1).2.1; rw [(cache (Tk_truth tr _) r0 x0).1, viewOf_eq] at p
  exact ⟨k, L, _, _, o, x, ⟨hq.1.1, ns ▸ hq.1.2, (y2 ▸ y4 : E.sys.rid q ∈ U)⟩, is, z1, fun y u v => (z2 y u).1 _ v rfl, z3, z4, z5, y5, a, _, L0, q0.sigs, q0.fee, e0 ▸ x0, e ▸ e0 ▸ p, e ▸ nd, e1 ▸ fi⟩
/-- a plan: E.build on the kept true chain, inputs unspent, off other acts' files, on the files of its act -/
theorem plan_spec {k x ins q} (r : Rch T k U) (p : Plan c s k x ins q) : ∃ L, Tk T k.k k.v.tip = some L ∧ E.build c.a k.k (L.map (·.2)) x ins (s.cards.map (E.place ·.2)) c.co = some q.plan ∧
    q.aid = E.aid x ∧ (∀ y ∈ ins, Unspent (S := E.sys) k.k L (E.nid y) ∧ (∀ f ∈ s.pend, f.aid ≠ E.aid x → loose s k f = false → k.v.void f = false → E.nid y ∉ E.ins f.plan)) ∧
    ((askOf c s k x).sure = false → ∀ f ∈ s.pend, f.aid = E.aid x ∨ owed s k x f = true → ∃ y ∈ ins, E.nid y ∈ E.ins f.plan) := by
  obtain ⟨l, rd, _, pk, rfl, su, b⟩ := p; have t := Tk_truth tr k.k; obtain ⟨L, o⟩ := tip_true t r; have h := (pick_spec t r o pk).2.1
  simp only [St.build, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at b; obtain ⟨-, p, b, rfl⟩ := b; rw [(cache t r o).1, viewOf_eq] at b
  refine ⟨L, o, b, rfl, fun y u => ?_, fun z f u v => by have := su z f u v; simp [meets] at this; exact let ⟨e, a, b⟩ := this; ⟨_, mem_map_of_mem a, b⟩⟩
  obtain ⟨e, u', rfl⟩ := mem_map.1 u; refine ⟨(h e u').1, fun f v w w' z => ?_⟩; have := (h e u').2.1
  simp only [askOf, Bool.and_eq_true, all_eq_true] at this; simpa [w, w', z, meets] using this.2 f v
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.step_ok
#print axioms LedgerRules.ConsentProgram.Op.view
#print axioms LedgerRules.ConsentProgram.pack_spec
#print axioms LedgerRules.ConsentProgram.plan_spec
