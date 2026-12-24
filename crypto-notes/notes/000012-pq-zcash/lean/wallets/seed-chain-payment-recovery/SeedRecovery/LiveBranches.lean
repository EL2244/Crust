import SeedRecovery.MainTheorems
import SeedRecovery.LedgerCompleteness
/-! Blocks may lack the extra leaf; the floor rule or the pin rule holds only on branches that the device takes as live. Also thin_live on both ledgers, with 'spendable' joined to the nodes. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop}
def _root_.LedgerRules.ChainCircuits.SeedWallet.Bs.live {β γ} (B : Bs W β γ) (lb : U → Bool) : Bs W β γ := ⟨fun e q R => lb q.hd.branch && B.opn e q R, B.shows⟩
variable (F Sg D) in
structure IXW (lv : List (List W)) (vs : List (View W)) (ZB : List (List (WB W))) (M : List (Nat × Mk W)) (u : Nat) (ix ln : Nat → W) (bk : List (Bk W))
    (ex : Nat → List W) : Prop where
  ok : F.OkY Sg D lv vs ZB.flatten M ex
  sub : ∀ h, ex h ⊆ exX o F.at' u ix ln bk h
  lay : Lay ZB
  bs : bk.map (·.bs.map (·.1)) = chOf ZB
  len : lv.length = bk.length
  size : ∀ B ∈ bk, B.bs.length < 2 ^ 64 ∧ B.ms.length < 2 ^ 64 ∧ B.nl < 2 ^ 64
  calls : ixC o F.at' u ix ln bk ⊆ D
section
variable {lv vs ZB M u ix ln bk ex} (I : IXW D F Sg lv vs ZB M u ix ln bk ex)
include I
theorem IXW.blk {t B} (e : bk[t]? = some B) : headC o (F.at' t) B ⊆ D ∧ ((t + 1) % u = 0 → (tlx, ix t :: ln t :: unitHs o F.at' u bk t) ∈ D) ∧
    (chOf ZB)[t]? = some (B.bs.map (·.1)) :=
  have m := mem_zipIdx_iff_getElem?.2 (show bk[(B, t).2]? = some (B, t).1 from e)
  ⟨fun _ a => I.calls (mem_flatMap.2 ⟨_, m, mem_append_left _ a⟩), fun g => I.calls (mem_flatMap.2 ⟨_, m, mem_append_right _ (by simp [g])⟩),
    by rw [← I.bs, getElem?_map, e]; rfl⟩
variable (c : Cx o P D)
include c
/-- a leaf of tag tlx is the chain's lx -/
theorem IXW.leaf {i l a b hs} (e : lv[i]? = some l) (k : (tlx, a :: b :: hs) ∈ D) (m : lxOf o a b hs ∈ l) :
    i < bk.length ∧ (i + 1) % u = 0 ∧ a = ix i ∧ b = ln i ∧ hs = unitHs o F.at' u bk i := by
  have lt : i < bk.length := I.len ▸ (List.getElem?_eq_some_iff.1 e).1
  rcases I.ok.leaf i l e _ m with ⟨z, mz, _, g⟩ | ⟨n, mn, g⟩ | g
  · exact (not_lx (cx c _) (I.ok.body z mz).1 g ⟨_, k, rfl⟩).elim
  · cases (c.nc.args (I.ok.mint _ mn).1 k g).1
  · replace g := I.sub _ g; unfold exX at g; split at g; swap; cases g
    next w => exact ⟨lt, w, by simpa only [cons.injEq] using (c.nc.args k ((I.blk (getElem?_eq_getElem lt)).2.1 w) (mem_singleton.1 g)).2⟩
/-- an lx that climbs to rt_h is the chain's, in the block below h that the path names -/
theorem IXW.lx {h a b hs} {q : Path W Bool} (k : (tlx, a :: b :: hs) ∈ D) (k2 : climbC o DomainTagNumber.nd (lxOf o a b hs) q ⊆ D) (l : q.length = P.dI + P.dH)
    (e : (val o).climb DomainTagNumber.nd (lxOf o a b hs) q = rtOf o P lv h) : let i := AppendTrees.idx (q.drop P.dI)
    i < h ∧ i < bk.length ∧ (i + 1) % u = 0 ∧ a = ix i ∧ b = ln i ∧ hs = unitHs o F.at' u bk i := by
  obtain ⟨ls, g, m⟩ := c.nc.climb2 k2 (I.ok.tree h) l (c.nc.ne k) (climb_val DomainTagNumber.nd _ q ▸ e)
  rw [getElem?_take, Option.ite_none_right_eq_some] at g
  exact ⟨g.1, I.leaf c g.2 k m⟩
theorem IXW.climb {off} (on : ∀ i, off i = false) {g h x y t} (e : showsX o P off u g (rtOf o P lv h) x y = some t) (k : clC o g ⊆ D) :
    t < h ∧ ∃ i b, At (chOf ZB) t i b ∧ x ∈ fsts b ∧ y ∈ fsts b := by
  simp only [showsX, on, Bool.false_or, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, contains_iff_mem, Option.any_eq_true, ofBits_idx, Option.some.injEq] at e
  obtain ⟨⟨⟨⟨⟨m1, m2⟩, r⟩, hd, eh, bh⟩, l, cl⟩, rfl⟩ := e
  simp only [clC, flatMap_cons, flatMap_nil, append_subset, cons_subset] at k
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, ⟨k3, k4⟩, _⟩, k5, k6, k7, _⟩, k8⟩, k9⟩ := k
  obtain ⟨lt, _, w, _, _, e⟩ := I.lx c k7 k9 l cl
  have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero w)
  obtain ⟨le, B, eB, rfl⟩ := unit_get (e ▸ eh)
  rw [show AppendTrees.idx (g.q.drop P.dI) + 1 + g.k - u = AppendTrees.idx (g.q.drop P.dI) + 1 - u + g.k by omega]
  obtain ⟨hc, _, ch⟩ := I.blk eB; have sz := I.size B (mem_of_getElem? eB)
  obtain ⟨_, b, eb, wx, kb⟩ := head_has c hc ⟨sz.1, sz.2.1⟩ ⟨g.nw.toNat_lt, g.nm.toNat_lt⟩ k6 k8 bh
  have r1 : Cl.rt o g.c1 = _ := Option.some.inj (getLast?_concat.symm.trans (congrArg getLast? (c.nc.args k5 (kb (.head _)) wx).2))
  exact ⟨by omega, _, b.1, ⟨_, ch, by rw [getElem?_map, eb]; rfl⟩, map_subset _ (chunk_sub (mem_of_getElem? (cell_has c kb k1 k2 r1))) m1,
    map_subset _ (chunk_sub (mem_of_getElem? (cell_has c kb k3 k4 (r.trans r1)))) m2⟩
theorem IXW.baseF {off g lb} (on : ∀ i, off i = false) (f : ∀ z ∈ ZB.flatten, lb z.b.branch = true → Flr o (F.at' z.t) D g z) :
    Base o ((bsF o P off u).live lb) D (bcF o) (chOf ZB) (rtOf o P lv) := by
  refine ⟨fun {_ _ _ _ q e _} a r hd _ n p k => ?_, fun e k => I.climb c on e k⟩
  replace a := I.lay.at a; obtain ⟨z, a, rfl, rfl⟩ := a; obtain ⟨h, an⟩ := I.ok.body z a.mem
  simp only [Bs.live, bsF, opnF, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, all_eq_true] at p
  obtain ⟨lb, p⟩ := p; rw [hd] at lb
  have pos : 0 < q.cells.length := n ▸ (h.cells (cx c _)).1
  obtain ⟨_, d, _, dl⟩ := r.dev (cx (F := F) c z.t)
  obtain ⟨l, la, lc, lr⟩ := dl 0 _ (getElem?_eq_getElem pos)
  obtain ⟨lt, b⟩ := rho_plan (cx c _) h d.hd (congrArg _ hd) la lc
  have m := getElem_mem (show 0 < (q.cells.zip e).length by simp; omega)
  have k := fun x y => k (mem_flatMap.2 ⟨_, (of_mem_zip m).2, (y : x ∈ _)⟩)
  exact floor_lit (cx c _) h (fun k l => let ⟨n, u, _, _, v, _⟩ := an k l; ⟨n, u, v⟩) I.ok.tree (f z a.mem lb) lt p.1.1 (k _ (.head _)) (k _ (.tail _ (.head _)))
    (b.trans (lr.trans (Eq.trans (by simp) (p.2 _ m))))
theorem IXW.baseP {off back lb} (on : ∀ i, off i = false) (f : ∀ z ∈ ZB.flatten, lb z.b.branch = true → Pin o P D back lv z) :
    Base o ((bsP o P off u).live lb) D (bcP o P) (chOf ZB) (rtOf o P lv) := by
  refine ⟨fun a _ hd _ _ p k => ?_, fun e k => I.climb c on e k⟩
  replace a := I.lay.at a; obtain ⟨z, a, rfl, rfl⟩ := a
  simp only [Bs.live, bsP, opnP, hd, Bool.and_eq_true, beq_iff_eq] at p
  obtain ⟨lb, p⟩ := p
  have k1 := k (.head _)
  rcases f z a.mem lb with g | ⟨t, ne, g⟩ | ⟨e', j, _, _, le, g, k'⟩
  · exact (c.nc.ne k1 (p.2.symm.trans g)).elim
  · exact (ne (c.tag g ⟨_, k1, p.2⟩)).elim
  · have := (c.nc.args k1 (k' (.head _)) (p.2.symm.trans g)).2
    simp only [cons.injEq, and_true] at this
    exact ⟨_, le, (c.anc (k (.tail _ (.head _))) (k' (.tail _ (.head _))) this.2.2).2.1⟩
theorem IXW.funds {X : Ver W} (L : Law o P X) {lb} : (∀ g, (∀ z ∈ ZB.flatten, lb z.b.branch = true → Flr o (F.at' z.t) D g z) →
      Funds o P Hs X ((bsF o P X.off u).live lb) D (bcF o) (F.N 0).nfC Sg (chOf ZB) (insOfZ F ZB)) ∧ ∀ back, (∀ z ∈ ZB.flatten, lb z.b.branch = true → Pin o P D back lv z) →
      Funds o P Hs X ((bsP o P X.off u).live lb) D (bcP o P) (F.N 0).nfC Sg (chOf ZB) (insOfZ F ZB) :=
  ⟨fun _ f => Safe.SeedWalletLaws.funds c L (facts c I.ok I.lay) (I.baseF c L.on f), fun _ f => Safe.SeedWalletLaws.funds c L (facts c I.ok I.lay) (I.baseP c L.on f)⟩
end
/-- from the node, with any part of the extra leaves -/
theorem linkW {u ix ln bk ch lk s ex} (sub : ∀ h, ex h ⊆ exX o F.at' u ix ln bk h) (c : Cx o P D) :
    ChainS o P Hs F.sch (mbX o ex ch) s → clearX F ex ch ++ ixC o F.at' u ix ln bk ⊆ D → bk.map (·.bs.map (·.1)) = blocks ch →
    (∀ B ∈ bk, B.bs.length < 2 ^ 64 ∧ B.ms.length < 2 ^ 64 ∧ B.nl < 2 ^ 64) → Fresh ch → (∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) →
    (∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Wd (F.Au r.length) (F.N r.length) Sg D (lk r.length) f) →
    IXW D F Sg (leavesM (mbX o ex ch)) (viewsM o P (mbX o ex ch)) (mkZB F lk ch) (mkM o P ch) u ix ln bk ex := by
  intro h k bs sz fr mi w
  obtain ⟨e, b, _, d⟩ := mkZB_eq (F := F) (lk := lk) (ch := ch); obtain ⟨k1, k2⟩ := append_subset.1 k
  have l : bk.length = ch.length := by simpa [blocks] using congrArg length bs
  refine ⟨e ▸ (linkX c h k1 (fun i lt y m => ?_) w fr.1 ⟨fr.2, mi⟩).toOkY, sub, d, b ▸ bs, by simp [leavesM, l], sz, k2⟩
  replace m := sub _ m; unfold exX at m; split at m; swap; cases m
  next g => exact ⟨_, k2 (mem_flatMap.2 ⟨(bk[i], i), mem_zipIdx_iff_getElem?.2 (getElem?_eq_getElem _), mem_append_right _ (by simp [g])⟩), mem_singleton.1 m⟩
variable {X : Ver W} (c : Cx o P D) (L : Law o P X) {au vr : W}
include c L
/-- thin_live on the ledger with extra leaves (IX) -/
theorem IX.thin {β lv vs ZB M u ix ln bk h z} {opn : β → SReq W → W → Bool} (I : IX F Sg D lv vs ZB M u ix ln bk) (g : h % u = 0) (l : h ≤ lv.length)
    (m : z ∈ Ver.parents (X.Rec o P Hs au vr ((chOf ZB).take h))) : ∃ y, ∀ q, Ver.ends P q (z.t + X.Lam) = true →
      X.parent o P Hs ⟨opn, showsX o P X.off u⟩ au vr q (rtOf o P lv h) z.nt.pk (X.fp o z.nt.pk z.hr) z.ch y = true := thin_live L (I.facts c) (I.full c _ g l) m
/-- thin_live on the ledger TX -/
theorem TX.thin {dB vs ZB M j2 ch as s h z} (I : TX F Sg D dB (bsOf o ch) vs ZB M) (e : chOf ZB = blocks ch) (n : ChainF F dB j2 ch as s)
    (m : z ∈ Ver.parents (X.Rec o P Hs au vr ((blocks ch).take h))) : ∃ y, ∀ q, Ver.ends P q (z.t + X.Lam) = true →
      X.parent o P Hs (bsT o P dB) au vr q (rtT o P dB (bsOf o ch) h) z.nt.pk (X.fp o z.nt.pk z.hr) z.ch y = true := thin_live L (e ▸ I.facts c) (I.full e c n h) m
/-- the balance passes the ledger's accept on the node's archive -/
theorem node_accept {β γ} {B : Bs W β γ} {bc ex ch s ins nfC x} (h : ChainS o P Hs F.sch (mbX o ex ch) s) (f : Facts o P Hs D Sg nfC (blocks ch) ins)
    (G : H1 o P Hs X B D bc nfC Sg au vr) (k : Kept o P Hs X D nfC (blocks ch) au vr) (m : x ∈ bal (X.Rec o P Hs au vr (blocks ch))) :
    accept o P Hs (archS o P Hs F.sch (mbX o ex ch)) (pakV o au vr x.j) x.nt = true := bal_accept c L f G k (arch_X h).1 (arch_X h).2.1 m
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.IXW.funds
#print axioms LedgerRules.Safe.SeedWalletLaws.linkW
#print axioms LedgerRules.Safe.SeedWalletLaws.TX.thin
#print axioms LedgerRules.Safe.SeedWalletLaws.node_accept
