import SeedRecovery.ReaderCuts
import SeedRecovery.LiveBranches
/-! The leaf Index: feeds tested on lx and a prefix path, rows opened by pieces. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List Ver LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (X : Ver W) (Z : Bits W)
abbrev tix := 45
def ixOf (l : List (Cut W)) : W := o.H tix (l.flatMap (Cut.ws o))
/-- the feed of a unit: new root, list, lx's other words, its path; a path whose left siblings are the frontier held -/
structure Fd (W : Type) where
  R : W
  list : List (Cut W)
  ln : W
  hs : List W
  q : Path W Bool
  y : W
  p : Path W Bool
/-- a row in pieces -/
structure Ans (W : Type) where
  kb : Nat                      -- block in the unit
  (nw nm nl : U)
  p : Path W Bool               -- wtxid to H_head
  (x fee n vbal branch till : U)
  (cmF sd lane mr A : W)
  (c ml coin : Nat)
  pa : Path W Bool              -- A_r to txid's tree of cells
  cell : List (W × W) × Path W Bool
  cs : List (List W × Path W Bool)   -- chunks of the memo
abbrev pix (p : Path W Bool) : Nat := ofBits (p.map (·.1))
def Fd.lx (f : Fd W) : W := lxOf o (ixOf o f.list) f.ln f.hs
def Fd.test (off : Nat → Bool) (u k : Nat) (R : W) (f : Fd W) : Bool := f.q.length == P.dI + P.dH && (off 43 || pix (f.q.drop P.dI) + 1 == (k + 1) * u) &&
  (val o).climb DomainTagNumber.nd (f.lx o) f.q == f.R && (off 44 || R == zero o || f.p.length == P.dH && (val o).climb DomainTagNumber.nd f.y f.p == f.R && (val o).climb DomainTagNumber.nd f.y (lft o f.p) == R)
def Ans.mIn (a : Ans W) : List W := [(val o).pk a.n a.vbal a.branch a.till, (val o).n2 (.ofNat a.c) (.ofNat a.ml), o.num a.coin, a.lane, a.mr, (val o).climb DomainTagNumber.ta a.A a.pa]
def Ans.wIn (a : Ans W) : List W := [(val o).n2 a.x a.fee, a.cmF, a.sd, o.H DomainTagNumber.m (a.mIn o), Cl.rt o a.cell]
def Ans.known (a : Ans W) (i : Nat) : Option W := (a.cs.find? (pix ·.2 == i / 8)).bind (·.1[i % 8]?)
def Ans.memo (a : Ans W) : List W := (range a.ml).map fun i => (a.known i).getD (zero o)
def Ans.tst (a : Ans W) : Bool := let r := pix a.pa; let m := a.memo o
  a.c < 65536 && a.ml < 65536 && a.coin < 2 ^ 256 && a.pa.length == (2 * a.c - 1).log2 && r < a.c && pix a.cell.2 == r && a.cs.all (fun y => (val o).climb DomainTagNumber.tm (o.H DomainTagNumber.mm y.1) y.2 == a.mr) &&
    a.n.toNat == X.C * a.c && X.fit a.branch a.till && X.shape o a.c m && (rngs o X a.c m r).all fun y => (range y.2).all fun i => a.ml ≤ y.1 + i || (a.known (y.1 + i)).isSome
def Ans.rw (t i : Nat) (a : Ans W) : Rw W := ⟨t, i, pix a.pa, a.c, a.branch, a.till, a.x, a.fee, a.coin, a.lane, a.A, a.cmF, a.cell.1, X.ent o a.c (a.memo o) (pix a.pa), X.seg o a.c (a.memo o) 4⟩
def Ans.opn (u k : Nat) (f : Fd W) (a : Ans W) : Option (Rw W) :=
  if f.hs[a.kb]?.any (fun h => blkHas o h a.nw.toNat a.nm.toNat a.nl.toNat (o.H DomainTagNumber.wtx (a.wIn o)) a.p) && a.tst o X then some (a.rw o X (k * u + a.kb) (pix a.p)) else none
def Fd.fats (f : Fd W) : List Bool := f.list.map (·.fat)
def leaf (vr : W) (u : Nat) (off : Nat → Bool := fun _ => false) : Rdr W (Cut W) (Fd W) (Ans W) where
  u
  root := (·.R)
  test := Fd.test o P off u
  list f := mine X f.list
  opn := Ans.opn o X u
  mt f ρ c := cutAt o X Z f.fats c.lg.isSome ρ == c
  pd f := Cut.pd o X Z vr f.fats
  po f := Cut.po o X Z vr f.fats
  pn f := Cut.pn o X Z f.fats
  off
def fdC (f : Fd W) : List (Call W) := (tix, f.list.flatMap (Cut.ws o)) :: (tlx, ixOf o f.list :: f.ln :: f.hs) :: (climbC o DomainTagNumber.nd (f.lx o) f.q ++ climbC o DomainTagNumber.nd f.y f.p)
def ansC (a : Ans W) : List (Call W) := let w := o.H DomainTagNumber.wtx (a.wIn o)
  [(DomainTagNumber.m, a.mIn o), (DomainTagNumber.wtx, a.wIn o), (DomainTagNumber.wh, [(val o).pk (.ofNat a.nw.toNat) (.ofNat a.nm.toNat) (.ofNat a.nl.toNat) 0, (val o).climb DomainTagNumber.wb w a.p]),
   (DomainTagNumber.wc, a.cell.1.flatMap fun g => [g.1, g.2])] ++ climbC o DomainTagNumber.wb w a.p ++ climbC o DomainTagNumber.wt (cellW o a.cell.1) a.cell.2 ++ climbC o DomainTagNumber.ta a.A a.pa ++
  a.cs.flatMap fun y => (DomainTagNumber.mm, y.1) :: climbC o DomainTagNumber.tm (o.H DomainTagNumber.mm y.1) y.2
def hdrC (a : Ans W) : List (Call W) := (DomainTagNumber.m, a.mIn o) :: (climbC o DomainTagNumber.ta a.A a.pa ++ a.cs.flatMap fun y => (DomainTagNumber.mm, y.1) :: climbC o DomainTagNumber.tm (o.H DomainTagNumber.mm y.1) y.2)
/-- the digest: ix of a unit hashes its cuts in some order (the node sorts) -/
def Lists (D : List (Call W)) (ch : List (List (Body W))) (u : Nat) (ix : Nat → W) (fl : Nat → List Bool) (lg : Nat → Rw W → Bool) : Prop :=
  Long o X ch u lg ∧ ∀ k h, h < ch.length → h + 1 = (k + 1) * u → ∃ l, TrueL o X Z ch u fl lg k l ∧ ix h = ixOf o l ∧ (tix, l.flatMap (Cut.ws o)) ∈ D
variable {o P X Z} {D : List (Call W)} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop}
variable (F Sg D) in
/-- a valid leaf chain that holds the leaf of every unit -/
structure IXAll (lv : List (List W)) (vs : List (View W)) (ZB : List (List (WB W))) (M : List (Nat × Mk W)) (u : Nat) (ix ln : Nat → W) (bk : List (Bk W)) : Prop
    extends IXW D F Sg lv vs ZB M u ix ln bk (exX o F.at' u ix ln bk) where
  has : ∀ h l, lv[h]? = some l → exX o F.at' u ix ln bk h ⊆ l
  room : lv.length < 2 ^ P.dH ∧ ∀ l ∈ lv, l.length ≤ 2 ^ P.dI
  u0 : 0 < u
variable {lv vs ZB M u ix ln bk fl lg}
theorem _root_.LedgerRules.Safe.SeedWalletLaws.IX.toAll (I : IX F Sg D lv vs ZB M u ix ln bk) : IXAll D F Sg lv vs ZB M u ix ln bk :=
  ⟨⟨I.ok.toOkY, fun _ => Subset.refl _, I.lay, I.bs, I.len, I.size, I.calls⟩, I.ok.hasX, I.ok.room, I.u0⟩
variable (c : Cx o P D)
include c
theorem linkAll {ch lk s} (u0 : 0 < u) : let ex := exX o F.at' u ix ln bk
    ChainS o P Hs F.sch (mbX o ex ch) s → clearX F ex ch ++ ixC o F.at' u ix ln bk ⊆ D → bk.map (·.bs.map (·.1)) = blocks ch →
    (∀ B ∈ bk, B.bs.length < 2 ^ 64 ∧ B.ms.length < 2 ^ 64 ∧ B.nl < 2 ^ 64) → Safe.Fresh ch → (∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) →
    (∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Wd (F.Au r.length) (F.N r.length) Sg D (lk r.length) f) →
    IXAll D F Sg (leavesM (mbX o ex ch)) (viewsM o P (mbX o ex ch)) (mkZB F lk ch) (mkM o P ch) u ix ln bk := fun h k bs sz fr mi w =>
  have I := linkW (fun _ => Subset.refl _) c h k bs sz fr mi w
  have H := linkX c h (append_subset.1 k).1 (fun i l => I.ok.extra i (by simpa [leavesM] using l)) w fr.1 ⟨fr.2, mi⟩
  ⟨I, H.hasX, H.room, u0⟩
/-- pieces under the txid of a body, with its index, fee, fee note and cell, give its row -/
theorem pieces {y : Body W × W} (hd : mC o y.1.toHd ⊆ D) (s : y.1.short = true) (n : y.1.pairs.length = y.1.n.toNat) {a : Ans W} {t i} (ca : hdrC o a ⊆ D)
    (e1 : (val o).n2 a.x a.fee = (val o).n2 y.1.x y.1.fee) (e2 : a.cmF = y.1.cmF) (e3 : o.H DomainTagNumber.m (a.mIn o) = y.1.m o P)
    (ce : y.1.pairs.length = X.C * a.c → a.cell.1 = (y.1.pairs.drop (AppendTrees.idx a.cell.2 * X.C)).take X.C) (h : a.tst o X = true) : a.rw o X t i ∈ X.rowsB o t i y.1 := by
  simp only [Ans.tst, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, all_eq_true, pix, ofBits_idx, mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, b9⟩, sh⟩, kn⟩ := h
  simp only [hdrC, append_subset, cons_subset] at ca
  obtain ⟨k1, k7, k8⟩ := ca
  simp only [Hd.m, uN_on c.ok.on, u_on c.ok.on] at e3
  simp only [mC, cons_subset, append_subset] at hd
  have e3 := (c.nc.args k1 hd.1 e3).2
  simp only [Ans.mIn, cons.injEq, and_true] at e3
  simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at s
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := e3
  obtain ⟨x1, x2⟩ := c.num.n2 e1; obtain ⟨g1, _, g3, g4⟩ := c.num.pk f1; have f3 := c.num _ _ b3 s.2 f3
  obtain ⟨l1, l2⟩ := c.num.n2 f2
  have l1 := congrArg UInt64.toNat l1; have l2 := congrArg UInt64.toNat l2
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at l1 l2
  rw [climb_val, ChainCircuits.tree, root_eq] at f6
  have A := c.nc.climb k7 hd.2.1.1 (l1 ▸ b4) f6
  have ce := ce (by rw [n, ← g1, b8])
  have kw : ∀ i x, a.known i = some x → y.1.memo[i]? = some x := fun i x h => by
    obtain ⟨v, a1, a2⟩ := Option.bind_eq_some_iff.1 h
    have mv := mem_of_find?_eq_some a1; have iv := find?_some a1; simp only [pix, ofBits_idx, beq_iff_eq] at iv
    have kv : _ ⊆ D := fun _ m => k8 (mem_flatMap.2 ⟨v, mv, m⟩)
    have cl := (b7 v mv).trans f5; rw [climb_val, memoRoot, ChainCircuits.tree, root_eq] at cl
    have := (Cx.any c (s := DomainTagNumber.mm) (by decide) (cons_subset.1 kv).2 hd.2.1.2 ⟨_, kv (.head _), rfl⟩ (forall_mem_map.2 fun l m => ⟨_, hd.2.2 (mem_map_of_mem m), rfl⟩) cl).2
    rw [getElem?_map, Option.map_eq_some_iff] at this
    obtain ⟨l, p, q⟩ := this
    rw [← (c.nc.args (hd.2.2 (mem_map_of_mem (mem_of_getElem? p))) (kv (.head _)) q).2, (chunks_get.1 p).2, iv, getElem?_take_of_lt (by omega), getElem?_drop] at a2
    rwa [show i / 8 * 8 + i % 8 = i by omega] at a2
  obtain ⟨r1, r2, r3⟩ := rngs_eq (m' := y.1.memo) (show (a.memo o).length = _ by simp [Ans.memo, l2]) fun v m i l => by
    rcases kn v m i l with g | g
    · rw [getElem?_eq_none (by simpa [Ans.memo]), getElem?_eq_none (l2 ▸ g)]
    · obtain ⟨x, g⟩ := Option.isSome_iff_exists.1 g; have := kw _ x g
      rw [this]; simp [Ans.memo, l2, (List.getElem?_eq_some_iff.1 this).1, g]
  rw [rowsB, ite_eq_left (by simp only [n, ← g1, ← l1, b8, ← g3, ← g4, b9, ← r1, sh, beq_self_eq_true, Bool.and_self])]
  exact mem_map.2 ⟨_, mem_range.2 (l1 ▸ b5), by simp only [row, Ans.rw, pix, ofBits_idx, ← l1, ← r2, ← r3, ← A, g3, g4, x1, x2, f3, f4, e2, ce, b6]⟩
variable (I : IXAll D F Sg lv vs ZB M u ix ln bk)
include I
theorem IXAll.feed {k R f h} (cf : fdC o f ⊆ D) (t : Fd.test o P (fun _ => false) u k R f = true) (r : f.R = rtOf o P lv h) : ∃ e, e + 1 = (k + 1) * u ∧ e < h ∧ e < bk.length ∧
    ixOf o f.list = ix e ∧ f.hs = unitHs o F.at' u bk e ∧ AppendTrees.idx (f.q.drop P.dI) = e ∧ ∃ h', R = rtOf o P lv h' := by
  simp only [Fd.test, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, pix, ofBits_idx] at t
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
  simp only [fdC, cons_subset, append_subset] at cf
  obtain ⟨lt, lb, _, e1, _, e2⟩ := I.lx c cf.2.1 cf.2.2.1 t1 (t3.trans r)
  refine ⟨_, t2, lt, lb, e1, e2, rfl, t4.elim (fun z => ⟨0, z.trans (AppendTrees.root_nil ..).symm⟩) fun ⟨⟨a, b⟩, d⟩ => ?_⟩
  rw [climb_val] at b d
  obtain ⟨j, g⟩ := c.nc.lftG cf.2.2.2 0 (by rw [Nat.add_zero, a]; exact (append_subset.1 (I.ok.tree h)).2) (by rw [Nat.add_zero, a]; exact b.trans r)
  exact ⟨min j h, by rw [← d, g, Nat.add_zero, a, ← map_take, take_take]; rfl⟩
/-- an answer that opens under true heads names a body of the chain -/
theorem IXAll.body {k e} {f : Fd W} {a ρ} (t : e + 1 = (k + 1) * u) (e2 : f.hs = unitHs o F.at' u bk e) (ca : ansC o a ⊆ D) (q : Ans.opn o X u k f a = some ρ) :
    ρ = a.rw o X (k * u + a.kb) (AppendTrees.idx a.p) ∧ a.tst o X = true ∧ ∃ y, Safe.SeedWalletLaws.At (chOf ZB) ρ.t ρ.i y.1 ∧ a.wIn o = y.1.wtxIn o (F.at' ρ.t) y.2 ∧ wtxC o (F.at' ρ.t) y ⊆ D := by
  simp only [Ans.opn, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.any_eq_true, Option.some.injEq, pix, ofBits_idx] at q
  obtain ⟨⟨⟨hd, eh, bh⟩, ts⟩, rfl⟩ := q
  obtain ⟨_, B, eB, rfl⟩ := unit_get (e2 ▸ eh)
  rw [t, Nat.succ_mul, Nat.add_sub_cancel] at eB bh
  obtain ⟨hc, _, ch⟩ := I.blk eB; have sz := I.size B (mem_of_getElem? eB)
  obtain ⟨_, b, eb, wx, kb⟩ := head_has c hc ⟨sz.1, sz.2.1⟩ ⟨a.nw.toNat_lt, a.nm.toNat_lt⟩ (ca (by simp [ansC])) (fun _ m => ca (by simp [ansC, m])) bh
  exact ⟨rfl, ts, b, ⟨_, ch, by simp only [Ans.rw, getElem?_map, eb]; rfl⟩, (c.nc.args (ca (by simp [ansC])) (kb (.head _)) wx).2, kb⟩
/-- Index, leaf instance -/
theorem leaf_index (L : Z.Law o X) (C : ∀ t, (F.at' t).C = X.C) (ls : Lists o X Z D (chOf ZB) u ix fl lg) {vr} :
    (leaf o P X Z vr u).Index o X vr (chOf ZB) (rtOf o P lv) (cutG o X Z fl lg) (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) := by
  refine ⟨fun _ => rfl, fun k R f h cf t r => ?_⟩
  obtain ⟨e, t2, lt, lb, e1, e2, _, pr⟩ := I.feed c cf t r
  obtain ⟨l, p, e, m⟩ := ls.2 k _ (by rw [← I.bs, length_map]; exact lb) t2
  cases ws_inj c.num (c.nc.args (cf (.head _)) m (e1.trans e)).2
  refine ⟨t2 ▸ lt, pr, p.1, fun a ρ ca q => ?_, fun ρ a => (p.tests (vr := vr) L ls.1 ρ a).1, fun ρ a => (p.tests L ls.1 ρ a).2⟩
  obtain ⟨rfl, ts, b, at', w, kb⟩ := I.body c t2 e2 ca q
  obtain ⟨z, az, zb, _⟩ := I.lay.at at'; have H := (I.ok.body z az.mem).1
  simp only [Ans.wIn, Body.wtxIn, cons.injEq, and_true] at w
  simp only [ansC, append_subset, cons_subset] at ca
  exact Ver.mem_rows.2 ⟨_, at', pieces (cx c _) (zb ▸ mC_sub H.hd) (zb ▸ H.short) (zb ▸ H.count.2.2.1) (cons_subset.2 ⟨ca.1.1.1.1.1, append_subset.2 ⟨ca.1.2, ca.2⟩⟩) w.1 w.2.1 w.2.2.2.1
    (fun _ => C (k * u + a.kb) ▸ (chunks_get.1 (cell_has c kb ca.1.1.1.1.2.2.2.1 ca.1.1.2 w.2.2.2.2)).2) ts⟩
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.leaf_index
#print axioms LedgerRules.ChainCircuits.SeedWallet.linkAll
