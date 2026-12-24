import LedgerRules.SafeAcct
import SharedAccounts.AccountFounding
/-! same, wall; quorums on leaves; prefix roots. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D : List (Call W)} {r d : Nat}
variable (o d) in
def polL (t : U) (lv : List W) (v : W) : List (Call W) :=
  (DomainTagNumber.au, [(val o).pk t 1 (.ofNat d) 0, root o DomainTagNumber.kn d lv, o.H DomainTagNumber.hv [v]]) :: (DomainTagNumber.hv, [v]) :: treeC o (zero o) DomainTagNumber.kn d lv
variable (o d) in
abbrev auL (t : U) (lv : List W) (v : W) : W := auOf (val o) 1 d t [root o DomainTagNumber.kn d lv, o.H DomainTagNumber.hv [v]]
variable (o d) in
def opC (y : Op W) : List (Call W) := (DomainTagNumber.vr, [y.vf, y.mk0]) :: (polL o d y.t y.lv (y.vr o) ++ polL o d (.ofNat y.lv.length) y.lv y.vf)
variable (o P d) in
/-- the calls of Join on a filled request -/
def jnC (J : Jn W) : List (Call W) := (DomainTagNumber.vr, J.label :: J.lz :: (val o).n J.t :: J.cs) :: (DomainTagNumber.mk, [J.nk, (J.pak o P d).hd o, J.rcm, J.psi]) ::
  (keyC o (J.pak o P d) ++ opC o d (J.op o P d []))
theorem Cx.pol (c : Cx o P D) {t t' lv lv' v v'} (a : polL o d t lv v ⊆ D) (b : polL o d t' lv' v' ⊆ D) (e : auL o d t lv v = auL o d t' lv' v') :
    t = t' ∧ root o DomainTagNumber.kn d lv = root o DomainTagNumber.kn d lv' ∧ v = v' ∧ (lv.length = lv'.length → lv.length ≤ 2 ^ d → lv = lv') := by
  simp only [polL, cons_subset] at a b
  have := (c.nc.args a.1 b.1 e).2
  simp only [cons.injEq, and_true] at this
  exact ⟨(c.num.pk this.1).1, this.2.1, (cons.inj (c.nc.args a.2.1 b.2.1 this.2.2).2).1, fun l s => c.nc.root a.2.2 b.2.2 l s (by simpa only [root_tr] using this.2.1)⟩
theorem avkF_on (h : P.Ok) (t lv vf) : avkF o P d t lv vf = auL o d (.ofNat lv.length) lv vf := by simp [avkF, h.on]
theorem vf_on (h : P.Ok) (J : Jn W) : J.vf o P = o.H DomainTagNumber.vr (J.label :: J.lz :: (val o).n J.t :: J.cs) := by simp [Jn.vf, u_on h.on]
theorem mk_on (h : P.Ok) (J : Jn W) : J.mk0 o P d = o.H DomainTagNumber.mk [J.nk, (J.pak o P d).hd o, J.rcm, J.psi] := by simp [Jn.mk0, mkOf, u_on h.on]
theorem card_avk (KL sd) (y : Op W) : (y.card o KL d sd).avk o d sd = y.avk o d := rfl
theorem fill_on (h : P.Ok) (KL sd) (J : Jn W) : J.fill o P KL sd =
    { J with lv := J.lv.set J.p (leafOf o KL sd J.label), cs := J.cs.set J.p (partOf o (findKey o sd) (nu o J.label)) } := by simp [Jn.fill, h.on]
theorem fill_fits (h : P.Ok) (KL sd) (J : Jn W) : (J.fill o P KL sd).fits d = J.fits d := by simp [fill_on h, Jn.fits]
theorem fill_own (h : P.Ok) (KL sd) {J : Jn W} (f : J.fits d = true) : let J' := J.fill o P KL sd
    J'.lv[J'.p]? = some (leafOf o KL sd J'.label) ∧ J'.cs[J'.p]? = some (partOf o (findKey o sd) (nu o J'.label)) := by
  simp only [Jn.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at f
  simp [fill_on h, f.1.1, f.1.2]
/-- vf fixes label, lz, t and the parts -/
theorem Cx.vf (c : Cx o P D) {J J' : Jn W} (a : jnC o P d J ⊆ D) (b : jnC o P d J' ⊆ D) (e : J.vf o P = J'.vf o P) :
    J.label = J'.label ∧ J.lz = J'.lz ∧ J.t = J'.t ∧ J.cs = J'.cs := by
  rw [vf_on c.ok, vf_on c.ok] at e
  have := (c.nc.args (a (.head _)) (b (.head _)) e).2
  simp only [cons.injEq] at this
  exact ⟨this.1, this.2.1, c.num.n this.2.2.1, this.2.2.2⟩
theorem jn_op {J : Jn W} (a : jnC o P d J ⊆ D) : opC o d (J.op o P d []) ⊆ D ∧ keyC o (J.pak o P d) ⊆ D :=
  (append_subset.1 (cons_subset.1 (cons_subset.1 a).2).2).symm
theorem op_pol {y : Op W} (a : opC o d y ⊆ D) : polL o d y.t y.lv (y.vr o) ⊆ D ∧ polL o d (.ofNat y.lv.length) y.lv y.vf ⊆ D := append_subset.1 (cons_subset.1 a).2
/-- avk fixes all of a request but the place -/
theorem Cx.sameJ (c : Cx o P D) {J J' : Jn W} (a : jnC o P d J ⊆ D) (b : jnC o P d J' ⊆ D) (f : J.fits d = true) (f' : J'.fits d = true)
    (e : (J.op o P d []).avk o d = (J'.op o P d []).avk o d) : J = { J' with p := J.p } := by
  simp only [Jn.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at f f'
  obtain ⟨_, _, v, l⟩ := c.pol (op_pol (jn_op a).1).1 (op_pol (jn_op b).1).1 e
  obtain ⟨v, k⟩ := c.two ((jn_op a).1 (.head _)) ((jn_op b).1 (.head _)) v
  obtain ⟨e1, e2, e3, e4⟩ := c.vf a b v
  have l : J.lv = J'.lv := l (by show J.lv.length = J'.lv.length; rw [← f.1.2, ← f'.1.2, e4]) f.2
  have k := (c.nc.args (a (.tail _ (.head _))) (b (.tail _ (.head _))) ((mk_on c.ok J).symm.trans (k.trans (mk_on c.ok J')))).2
  simp only [cons.injEq, and_true] at k
  have w := (c.two ((jn_op a).2 (.head _)) ((jn_op b).2 (.head _)) k.2.1).2
  cases J; cases J'; simp only [Jn.pak] at *; simp [*]
/-- Two devices that draw one word, whether or not their tests pass, were given one roster; each has its own leaf and part at its place. -/
theorem same (c : Cx o P D) {KL KL' sd sd' w} {J J' : Jn W} (h : J.word o P KL d sd = some w) (h' : J'.word o P KL' d sd' = some w)
    (a : jnC o P d (J.fill o P KL sd) ⊆ D) (b : jnC o P d (J'.fill o P KL' sd') ⊆ D) : let R := J.fill o P KL sd
    J'.fill o P KL' sd' = { R with p := J'.p } ∧ R.lv[J.p]? = some (leafOf o KL sd R.label) ∧ R.lv[J'.p]? = some (leafOf o KL' sd' R.label) ∧
    R.cs[J'.p]? = some (partOf o (findKey o sd') (nu o R.label)) ∧ (leafOf o KL sd R.label ≠ leafOf o KL' sd' R.label → J.p ≠ J'.p) := by
  obtain ⟨f, h⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨f', h'⟩ := Option.ite_none_right_eq_some.1 h'
  have e := c.sameJ b a ((fill_fits c.ok KL' sd' J').trans f') ((fill_fits c.ok KL sd J).trans f) (Option.some.inj (h'.trans h.symm))
  have p : ∀ KL sd (J : Jn W), (J.fill o P KL sd).p = J.p := fun _ _ _ => by rw [fill_on c.ok]
  have u := fill_own (o := o) c.ok KL sd f; have u' := fill_own (o := o) c.ok KL' sd' f'
  rw [p] at e; simp only [p] at u; rw [e] at u'
  exact ⟨e, u.1, u'.1, u'.2, fun n q => n (Option.some.inj (u.1.symm.trans (q ▸ u'.1)))⟩
variable (o P r d D) in
/-- the cards that a device issues: singles, and joins -/
def Iss (KL : W → W × W) (sd : W) (x : Card W) : Prop := cardC o d sd x ⊆ D ∧ Small x ∧
  ((x.single = true ∧ (DomainTagNumber.key, [x.seed o sd, o.num (4 : Nat), o.num (0 : Nat)]) ∈ D) ∨ ∃ J en, join o P KL r d sd J = some (x, en) ∧ jnC o P d (J.fill o P KL sd) ⊆ D)
theorem join_ok (h : P.Ok) {KL sd J x en} (e : join o P KL r d sd J = some (x, en)) : x = J.card o P KL d sd ∧ en = x.tag o d sd ∧ J.fits d = true ∧
    2 ≤ J.t.toNat ∧ J.t.toNat ≤ J.lv.length ∧ J.lv.length ≤ r ∧ (J.fill o P KL sd).lv.Nodup := by
  simp only [join, Jn.cks, h.on, Option.ite_none_right_eq_some, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨⟨⟨a, b⟩, n⟩, _⟩, rfl, rfl⟩ := e
  exact ⟨rfl, rfl, a, b.1.1, b.1.2, b.2, n⟩
/-- No issued card stands on a founding policy. -/
theorem wall (c : Cx o P D) {KL sd x} {J : Jn W} (i : Iss o P D r d KL sd x) (a : jnC o P d J ⊆ D) : x.avk o d sd ≠ (J.pak o P d).au := fun e => by
  have p := (op_pol (jn_op a).1).2
  obtain ⟨k, _, i⟩ := i
  simp only [cardC, polL, cons_subset] at k p
  have := (c.nc.args k.2.1 p.1 (e.trans (avkF_on c.ok ..))).2
  simp only [cons.injEq, and_true] at this
  have v := ((cons.inj (c.nc.args k.2.2.1 p.2.1 this.2.2).2).1).trans (vf_on c.ok J)
  rcases i with ⟨s, m⟩ | ⟨J', _, j, b⟩
  · rw [Card.view, s] at v; cases (c.nc.args m (a (.head _)) v).1
  · obtain rfl := (join_ok c.ok j).1
    simpa using congrArg length (c.nc.args ((jn_op b).1 (.head _)) (a (.head _)) v).2
variable (o d) in
/-- Sg on leaves: a corrupt member's leaf needs no known opening -/
def SgL (Ver : W × W → Prop) (D : List (Call W)) (x : W × W) : Prop := ∀ t lv v, polL o d t lv v ⊆ D → auL o d t lv v = x.1 →
  ∃ s : List Nat, s.Nodup ∧ t.toNat ≤ s.length ∧ ∀ i ∈ s, ∃ ws, (DomainTagNumber.kl, ws) ∈ D ∧ lv[i]? = some (o.H DomainTagNumber.kl ws) ∧ Ver (ws.headD (zero o), x.2)
/-- what the node's relation gives -/
theorem true_quorumL (c : Cx o P D) (rl : r < 2 ^ 64) {Ver x w l} (h : R o P Hs (quorum r d) (.s x) (.s w) = some l)
    (v : ∀ y ∈ l, Ver y) (cs : rowsQ o d 1 w.auth ⊆ D) : True1 o P Hs (quorum r d) (SgL o d Ver D) (.s x, .s w) := by
  refine ⟨Option.isSome_of_eq_some h, ?_⟩
  rintro _ _ ⟨⟩ ⟨⟩ t lv hv pc e
  simp only [R, c.ok.on, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at h
  obtain ⟨⟨⟨_, sh⟩, ok⟩, rfl⟩ := h
  have mt := (S_ok c.ok.on ok).met
  simp only [polL, cons_subset] at pc
  rw [← show _ = w.au from e] at mt
  have k : allOk _ := fun y m => by simpa [c.ok.on] using all_eq_true.1 mt y m
  match g : w.auth with
  | [] => rw [g] at sh; cases sh
  | [_] => simp [g, quorum, quorumMet, allOk, Chk.ok, Alg.tt, val] at k
  | hd :: y :: l =>
  rw [g] at sh k cs v
  simp only [quorum, quorumMet, allOk, forall_mem_cons] at k
  have sh := (cons.inj sh).2
  have e : auL o d t lv hv = auOf (val o) 1 d (hd.ns.headD 0) hd.ws := by simpa [Chk.ok, Alg.tt, val, zero] using k.1
  have e := cons.inj (c.nc.args pc.1 (cs (.head _)) e).2
  have d4 : rowC o (y :: l) ⊆ D := fun _ m => cs (.tail _ m)
  have kr : hd.key (val o) = root o DomainTagNumber.kn d lv := by rw [Row.key, ← e.2]; rfl
  have ln : l.length + 1 = r := by simpa using congrArg length sh
  obtain ⟨s, a, u, q, f⟩ := rise_ok _ _ l 1 _ (by omega) k.2.2
  have a := cons_subset_cons y a; have f : ∀ r ∈ y :: l, (r.under (val o) (hd.key (val o))).2.ok = true := forall_mem_cons.2 ⟨k.2.1, f⟩
  refine ⟨(y :: s).map fun r => AppendTrees.idx r.path, pairwise_map.2 ((pairwise_map.1 (show ((y :: s).map (·.place (val o))).Pairwise (· < ·) from q)).imp fun z u => ?_), by simpa [(c.num.pk e.1).1, val, Nat.add_comm] using u, ?_⟩
  · simp only [Row.place, val, ofBits_idx, u] at z; exact UInt64.lt_irrefl _ z
  simp only [forall_mem_map]
  intro b m
  have pl : b.path.length = d := by
    have := mem_map_of_mem (f := Row.shape) (a m); rw [sh] at this
    simpa [Row.shape] using congrArg (·.2.2.2) (eq_of_mem_replicate this)
  have z := c.nc.climb (fun _ z => d4 (mem_flatMap.2 ⟨b, a m, .tail _ z⟩)) pc.2.2 pl (by rw [← climb_val, ← root_tr, ← kr]; simpa [Row.under, Chk.ok, Alg.tt, val] using f b (a m))
  rw [getD_eq_getElem?_getD] at z
  have u := d4 (mem_flatMap.2 ⟨b, a m, .head _⟩)
  cases w : lv[AppendTrees.idx b.path]? with
  | none => simp [w] at z; exact (c.nc.ne u z).elim
  | some j => simp [w] at z; exact ⟨b.ws, u, by rw [z], v _ (mem_map.2 ⟨b, a m, rfl⟩)⟩
theorem calls_path (f : W → W → W) (z : W) : ∀ d (xs : List W) i, i < xs.length → AppendTrees.calls f (xs.getD i z) (AppendTrees.path f z d xs i) ⊆ AppendTrees.tcalls f z d xs
  | 0, _, _, _ => nil_subset _
  | d + 1, xs, i, h => by
    simp only [AppendTrees.path, AppendTrees.calls, AppendTrees.tcalls]
    rw [AppendTrees.step_getD _ _ _ _ (by omega)]
    refine cons_subset.2 ⟨mem_append_left _ ?_, (calls_path f z d _ _ (by simp; omega)).trans (subset_append_right ..)⟩
    have := AppendTrees.pairs_mem z xs (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · have a : 2 * (i / 2) = i := by omega
      simpa [AppendTrees.arg, AppendTrees.sib, e, a] using this
    · have a : 2 * (i / 2) = i - 1 := by omega
      have b : i - 1 + 1 = i := by omega
      simpa [AppendTrees.arg, AppendTrees.sib, e, a, b] using this
theorem NC.climb_nz (h : NC o.H (zero o) D) {t} : ∀ (p : List (Bool × W)) x, x ≠ zero o → climbC o t x p ⊆ D → AppendTrees.climb (nd o t) x p ≠ zero o
  | [], _, n, _ => n
  | s :: p, x, _, a => h.climb_nz p (AppendTrees.step (nd o t) x s) (by rw [AppendTrees.step_arg]; exact h.ne (a (.head _))) fun _ m => a (.tail _ m)
variable (o P) in
def hostC (L : List W) (k g : Nat) : List (Call W) := treeC o (zero o) DomainTagNumber.nd (P.dH - g) (L.take k) ++ treeC o (zero o) DomainTagNumber.nd (P.dH - g) L
/-- a word under a prefix root lies under the whole root -/
theorem Cx.prefix (c : Cx o P D) {x rt L k g} {p : List (Bool × W)} (h : hostOk o P ((val o).climb DomainTagNumber.nd x p) rt L k g = true) (n : x ≠ zero o)
    (l : p.length = P.dI + P.dH) (a : climbC o DomainTagNumber.nd x p ⊆ D) (b : hostC o P L k g ⊆ D) :
    ∃ q : List (Bool × W), q.length = P.dI + P.dH ∧ climbC o DomainTagNumber.nd x q ⊆ D ∧ AppendTrees.climb (nd o DomainTagNumber.nd) x q = rt := by
  simp only [hostOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, climb_val, root_tr] at h
  obtain ⟨⟨u, e⟩, rfl⟩ := h
  rw [← take_append_drop (P.dI + g) p] at a e
  simp only [climbC, calls_append, ndC, map_append, append_subset] at a
  rw [AppendTrees.climb_append] at e
  have dl : (p.drop (P.dI + g)).length = P.dH - g := by simp [l]; omega
  have y := c.nc.climb a.2 (append_subset.1 b).1 dl e
  have nz := c.nc.climb_nz _ _ n a.1
  have lt := dl ▸ AppendTrees.idx_lt (p.drop (P.dI + g))
  generalize AppendTrees.idx (p.drop (P.dI + g)) = i at y lt
  have il : i < k ∧ i < L.length := by
    by_contra q; exact nz (by rw [y, getD_eq_getElem?_getD, getElem?_eq_none (by simp; omega)]; rfl)
  have y : AppendTrees.climb (nd o DomainTagNumber.nd) x (p.take (P.dI + g)) = L.getD i (zero o) := by simp [y, getD_eq_getElem?_getD, il.1]
  refine ⟨p.take (P.dI + g) ++ AppendTrees.path (nd o DomainTagNumber.nd) (zero o) (P.dH - g) L i, by simp [l]; omega, ?_, by rw [AppendTrees.climb_append, y, AppendTrees.climb_path _ _ _ _ _ il.2 lt]⟩
  simp only [climbC, calls_append, ndC, map_append, append_subset, y]
  exact ⟨a.1, (map_subset _ (calls_path _ _ _ _ _ il.2)).trans (append_subset.1 b).2⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.same
#print axioms LedgerRules.Safe.wall
#print axioms LedgerRules.Safe.true_quorumL
#print axioms LedgerRules.Safe.Cx.prefix
