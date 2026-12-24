import SharedAccounts.SeveralHosts
import SharedAccounts.LabelNameText
import SharedAccounts.AddressPolicy
/-! ready, host_issue, slots. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d tf : Nat} {m : Mask W} {KL : W → W × W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {z : WB W} {iss : W → List (Card W)}
theorem mem_watch {g n f t k p c} (a : f < k * 2 ^ g) (b : k * 2 ^ g ≤ t) (u : p < n) (v : c < 16) : adr k p c ∈ watch g n f t := by
  have h := Nat.two_pow_pos g
  have a' := (Nat.div_lt_iff_lt_mul h).2 a
  have b' := (Nat.le_div_iff_mul_le h).2 b
  exact mem_flatMap.2 ⟨k, mem_range'_1.2 ⟨a', by omega⟩, mem_flatMap.2 ⟨p, mem_range.2 u, mem_map.2 ⟨c, mem_range.2 v, rfl⟩⟩⟩
theorem ups_len (f : W → W → W) (z : W) : ∀ g l j, j < (ups f z g l).length → j * 2 ^ g < l.length
  | 0, _, _, h => by simpa [ups] using h
  | g + 1, l, j, h => by have := ups_len f z g _ j h; rw [AppendTrees.up_length] at this; rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
theorem ups_calls (f : W → W → W) (z : W) (e) : ∀ g l, AppendTrees.tcalls f z e (ups f z g l) ⊆ AppendTrees.tcalls f z (e + g) l
  | 0, _ => Subset.refl _
  | g + 1, l => (ups_calls f z e g _).trans (by rw [← Nat.add_assoc]; exact subset_append_right ..)
/-- a word under the prefix root lies under the whole root, in a block below the prefix's end -/
theorem Cx.prefixRoot (c : Cx o P D) {x rt L k g} {p : List (Bool × W)} (h : hostOk o P ((val o).climb DomainTagNumber.nd x p) rt L k g = true) (n : x ≠ zero o)
    (l : p.length = P.dI + P.dH) (a : climbC o DomainTagNumber.nd x p ⊆ D) (b : hostC o P L k g ⊆ D) :
    ∃ q : List (Bool × W), q.length = P.dI + P.dH ∧ climbC o DomainTagNumber.nd x q ⊆ D ∧ AppendTrees.climb (nd o DomainTagNumber.nd) x q = rt ∧ AppendTrees.idx (q.drop P.dI) < k * 2 ^ g := by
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
  refine ⟨p.take (P.dI + g) ++ AppendTrees.path (nd o DomainTagNumber.nd) (zero o) (P.dH - g) L i, by simp [l]; omega, ?_, by rw [AppendTrees.climb_append, y, AppendTrees.climb_path _ _ _ _ _ il.2 lt], ?_⟩
  · simp only [climbC, calls_append, ndC, map_append, append_subset, y]
    exact ⟨a.1, (map_subset _ (calls_path _ _ _ _ _ il.2)).trans (append_subset.1 b).2⟩
  · have tl : ((p.take (P.dI + g)).drop P.dI).length = g := by simp [l]; omega
    have w := tl ▸ AppendTrees.idx_lt ((p.take (P.dI + g)).drop P.dI)
    rw [drop_append_of_le_length (by simp [l]), AppendTrees.idx_append, tl, AppendTrees.idx_path _ _ _ _ _ lt]
    have : 2 ^ g * (i + 1) ≤ 2 ^ g * k := Nat.mul_le_mul_left _ il.1
    rw [Nat.mul_comm k]; rw [Nat.mul_add] at this; omega
/-- check 129: the true chain under rt is longer than the prefix -/
theorem Cx.past (c : Cx o P D) {X L k g} {bs : List W} (h : hostOkPast o P X (AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dH bs) L k g = true) (b : hostC o P L k g ⊆ D)
    (t : treeC o (zero o) DomainTagNumber.nd P.dH bs ⊆ D) : k * 2 ^ g < bs.length := by
  simp only [hostOkPast, hostOk, c.ok.on, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, root_tr, any_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨u, _⟩, e⟩, l⟩, w, mw, nz⟩ := h
  obtain ⟨i, q⟩ := getElem?_of_mem mw
  rw [getElem?_drop] at q
  have il := (List.getElem?_eq_some_iff.1 q).1
  have gw : L.getD (k + i) (zero o) = w := by rw [getD_eq_getElem?_getD, q]; rfl
  rw [← Nat.sub_add_cancel u] at t
  rw [← Nat.sub_add_cancel u, root_ups, Nat.add_sub_cancel, ← AppendTrees.climb_path _ _ _ L (k + i) il (by omega)] at e
  have y := c.nc.climb ((map_subset _ (calls_path _ _ _ _ _ il)).trans (append_subset.1 b).2) ((map_subset _ (ups_calls _ _ _ g bs)).trans t) (by simp) e.symm
  rw [AppendTrees.idx_path _ _ _ _ _ (by omega), gw] at y
  have j : k + i < (ups (nd o DomainTagNumber.nd) (zero o) g bs).length := by
    by_contra n; exact nz (by rw [y, getD_eq_getElem?_getD, getElem?_eq_none (by omega)]; rfl)
  have := ups_len _ _ g bs _ j
  rw [Nat.add_mul] at this; omega
variable (F D d m KL iss Z) in
/-- found_end's conclusion: y is mined, spends the seed key, and each honest member pressed it and finds its card and tag there -/
def End (bad : W → Prop) (Lf : List (Fp W × List (W × W))) (R : Jn W) (y : WB W) : Prop := y ∈ Z ∧ (∃ a ∈ F.sps y, a.mkk o P = R.mk0 o P d) ∧
  ∀ i s, R.lv[i]? = some (leafOf o KL s R.label) → (DomainTagNumber.kl, [(myLeaf o KL s R.label).1, (myLeaf o KL s R.label).2]) ∈ D → ¬ bad (myLeaf o KL s R.label).1 →
    (∀ f ∈ Lf, (myLeaf o KL f.1.sd R.label).1 = (myLeaf o KL s R.label).1 → f.1.sd = s) → (∃ f ∈ Lf, f.1.sd = s ∧ f.1.q.hd = y.b.toHd) ∧ Finds o P d m KL iss s y.b.toHd R i
variable (F D r d m KL iss lv vs Z M) in
/-- the premises on chain and logs that found_end has -/
structure World (bad : W → Prop) (Lg : List (Pr W × List (W × W))) (Lf : List (Fp W × List (W × W))) : Prop where
  c : Cx o P D
  is : ∀ sd, ∀ x ∈ iss sd, Iss o P D r d KL sd x
  rl : r < 256
  lg : ∀ x ∈ Lg, x.1.Any o P D d x.2
  lf : ∀ x ∈ Lf, x.1.Ok F D d m KL x.2
  H : F.Ok (SgL o d (VerLists bad Lg Lf) D) D lv vs Z M
  n1 : ∀ p ∈ Lg, ¬ TagForged o d iss p.1.sd p.1.c
  n2 : ∀ f ∈ Lf, ∀ u, opn o d m (findKey o f.1.sd) f.1.q.hd = some u → ¬ TagForged o d iss f.1.sd (u.card o KL d f.1.sd)
variable {bad : W → Prop} {Lg : List (Pr W × List (W × W))} {Lf : List (Fp W × List (W × W))} (w : World F D r d m KL lv vs Z M iss bad Lg Lf)
include w
/-- READY. No payer: a path from the seed key's nullifier to the note root of n blocks of the chain (one true view) gives the end. -/
theorem ready {sd x vf mk0 e n} {q : List (Bool × W)} (mi : x ∈ iss sd) (s : x.single = false) (v : x.vr = o.H DomainTagNumber.vr [vf, mk0]) (s1 : (DomainTagNumber.vr, [vf, mk0]) ∈ D)
    (s2 : (F.N 0).nfC mk0 e ⊆ D) (qc : climbC o DomainTagNumber.nd (Hs.Nf (val o) mk0 e) q ⊆ D) (ql : q.length = P.dI + P.dH)
    (qe : AppendTrees.climb (nd o DomainTagNumber.nd) (Hs.Nf (val o) mk0 e) q = AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take n)) :
    ∃ J en, join o P KL r d sd J = some (x, en) ∧ let R := J.fill o P KL sd
      (R.fits d = true ∧ jnC o P d R ⊆ D) ∧ ∃ y, y.t = AppendTrees.idx (q.drop P.dI) ∧ y.t < n ∧ End F D d m KL Z iss bad Lf R y := by
  have c := w.c
  obtain ⟨u, _⟩ | ⟨J, en, jj, jc⟩ := (w.is sd x mi).2.2
  · cases s.symm.trans u
  refine ⟨J, en, jj, ?_⟩
  obtain ⟨rfl, _, jf, _, _, jl, nd⟩ := join_ok c.ok jj
  obtain rfl : (J.fill o P KL sd).mk0 o P d = mk0 := (c.two ((jn_op jc).1 (.head _)) s1 v).2
  have nz : Hs.Nf (val o) ((J.fill o P KL sd).mk0 o P d) e ≠ zero o := let ⟨_, _, t⟩ := nf_tag (F.N 0) s2; c.nz t
  obtain ⟨l, el, ml⟩ := c.nc.climb2 qc (w.H.tree n) ql nz qe
  rw [getElem?_take] at el
  split at el
  case isFalse => cases el
  rw [mk_on c.ok] at ml s2
  obtain ⟨y, my, yt, a, sa, ea⟩ := nf_leaf c w.H el ml (jc (.tail _ (.head _))) s2
  have ff : (J.fill o P KL sd).fits d = true := (fill_fits c.ok ..).trans jf
  have pl := places c w.is w.lg w.lf jc ff (by have := w.rl; simp [fill_on c.ok]; omega) (w.H.body y my).1 sa ea
  refine ⟨⟨ff, jc⟩, y, yt, by omega, my, ⟨a, sa, ?_⟩, fun i s l kc nb n3 => (pl i (List.getElem?_eq_some_iff.1 l).1).member c nd l kc nb w.n1 w.n2 n3⟩
  rw [AP.mkk, (sp_eq c.ok.on (mem_filter.1 sa).2 a.rho).2.2.2, ea.1, ea.2.1, ea.2.2.1, ea.2.2.2, mk_on c.ok]
variable (F D r d m KL Z iss) in
omit w in
/-- paid on pk at slot k in body z: the card was joined, F lies below the slot, the slot below z, and pk is on every host's watch list -/
def Paid (g : Nat) (bad : W → Prop) (Lf : List (Fp W × List (W × W))) (sd : W) (x : Card W) (pk : W) (k : U) (z : WB W) : Prop :=
  ∃ J en, join o P KL r d sd J = some (x, en) ∧ let R := J.fill o P KL sd
    (R.fits d = true ∧ jnC o P d R ⊆ D) ∧ ∃ y, End F D d m KL Z iss bad Lf R y ∧ y.t < k.toNat * 2 ^ g ∧ k.toNat * 2 ^ g < z.t ∧
      ∃ j ∈ watch g R.lv.length y.t z.t, pk = (pakV o ((R.op o P d []).avk o d) ((R.op o P d []).vr o) j).pk o P
/-- HOST ISSUE. A host that holds a card of its device (however old its disk, whatever servers say) issues fp*; the payer's page shows the same word
    for (pk', k', X'), and a mined cell's root passed the payer's host. -/
theorem host_issue {sd x k p ct vf mk0 e pt pk fp pk' k' X' i L g} (mi : x ∈ iss sd) (h : issue o P Hs d tf x k p ct vf mk0 e pt = some (pk, fp))
    (sc : shwC F d sd x vf mk0 e pt ⊆ D) (pg : fp = fpS o P tf pk' k' X') (f1 : (tf, [pk, (val o).n k, (val o).climb DomainTagNumber.nd (Hs.Nf (val o) mk0 e) pt]) ∈ D)
    (f2 : (tf, [pk', (val o).n k', X']) ∈ D) (mz : z ∈ Z) (lt : i < z.c) (ho : hostOkPast o P X' (z.vw i).rt L k'.toNat g = true) (hc : hostC o P L k'.toNat g ⊆ D) :
    Paid F D r d m KL Z iss g bad Lf sd x pk' k' z := by
  have c := w.c
  simp only [issue, c.ok.on, Option.ite_none_right_eq_some, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨s, v⟩, pl⟩, pn, cn⟩, rfl, rfl⟩ := h
  simp only [fpS, u_on c.ok.on] at pg
  have t := (c.nc.args f1 f2 pg).2
  simp only [cons.injEq, and_true] at t
  obtain ⟨rfl, t, rfl⟩ := t
  obtain rfl : k = k' := c.num.n t
  simp only [shwC, cons_subset, append_subset] at sc
  obtain ⟨s1, ⟨_, s3⟩, s4⟩ := sc
  have nz : Hs.Nf (val o) mk0 e ≠ zero o := let ⟨_, _, t⟩ := nf_tag (F.N 0) s3; c.nz t
  obtain ⟨n, nl, _, _, rt, _⟩ := (w.H.body z mz).2 i lt
  have up := c.past (rt ▸ ho) hc (append_subset.1 (w.H.tree n)).2
  simp only [hostOkPast, Bool.and_eq_true] at ho
  obtain ⟨q, ql, qc, qe, qi⟩ := c.prefixRoot ho.1.1 nz pl s4 hc
  obtain ⟨J, en, jj, g1, y, yt, _, ye⟩ := ready w mi s v s1 s3 qc ql (qe.trans rt)
  simp only [length_map, length_take] at up
  refine ⟨J, en, jj, g1, y, ye, by omega, by omega, _, mem_watch (k := k.toNat) (p := p) (by omega) (by omega) ?_ cn, ?_⟩
  · rw [(join_ok c.ok jj).1] at pn; exact pn
  · rw [(join_ok c.ok jj).1]; rfl
/-- SLOTS. The same from the device's screen beside ANY host. -/
theorem slots {sd x en k p ct vf mk0 e pt pk fp pk' k' X' i L g} (h : shwDevice o P Hs d tf sd x en k p ct vf mk0 e pt = some (pk, fp)) (n0 : ¬ TagForged o d iss sd x)
    (sc : shwC F d sd x vf mk0 e pt ⊆ D ∧ Small x) (pg : fp = fpS o P tf pk' k' X') (f1 : (tf, [pk, (val o).n k, (val o).climb DomainTagNumber.nd (Hs.Nf (val o) mk0 e) pt]) ∈ D)
    (f2 : (tf, [pk', (val o).n k', X']) ∈ D) (mz : z ∈ Z) (lt : i < z.c) (ho : hostOkPast o P X' (z.vw i).rt L k'.toNat g = true) (hc : hostC o P L k'.toNat g ⊆ D) :
    en = x.tag o d sd ∧ Paid F D r d m KL Z iss g bad Lf sd x pk' k' z := by
  simp only [shwDevice, w.c.ok.on, Option.ite_none_right_eq_some, Bool.false_or, beq_iff_eq] at h
  have s : x.single = false := by
    have := h.2; simp only [issue, Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1.1.1.1
  have k1 : cardC o d sd x ⊆ D := by have := sc.1; simp only [shwC, cons_subset, append_subset] at this; exact this.2.1.1
  exact ⟨h.1, host_issue w ((joined w.c w.is ⟨k1, sc.2⟩ s).resolve_left n0).1 h.2 sc.1 pg f1 f2 mz lt ho hc⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.ready
#print axioms LedgerRules.Safe.host_issue
#print axioms LedgerRules.Safe.slots
