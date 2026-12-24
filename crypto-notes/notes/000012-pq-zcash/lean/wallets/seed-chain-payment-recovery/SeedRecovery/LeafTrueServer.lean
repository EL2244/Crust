import SeedRecovery.LeafIndex
import SeedRecovery.TrueServerNoAlarm
import SeedRecovery.TrueViews
/-! The true server of the leaf Index, and the ends on the leaf chain. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List Ver LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Fam Rdr
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (X : Ver W) (Z : Bits W) (Pt : Nat → Par)
def tp (t : Nat) (l : List W) (i : Nat) : Path W Bool := pathOf o t (2 * l.length - 1).log2 l i
def mkFd (u : Nat) (ln : Nat → W) (bk : List (Bk W)) (lv : List (List W)) (ls : Nat → List (Cut W)) (k : Nat) : Fd W :=
  let h := (k + 1) * u - 1; let hs := unitHs o Pt u bk h; let L := lv.take ((k + 1) * u); let rs := L.map (AppendTrees.root (Safe.nd o DomainTagNumber.nd) (zero o) P.dI)
  ⟨rtOf o P lv ((k + 1) * u), ls k, ln h, hs, AppendTrees.path2 (Safe.nd o DomainTagNumber.nd) (zero o) P.dH P.dI L h ((L.getD h []).idxOf (lxOf o (ixOf o (ls k)) (ln h) hs)),
    rs.getD (k * u - 1) (zero o), LedgerRules.AppendTrees.path (Safe.nd o DomainTagNumber.nd) (zero o) P.dH rs (k * u - 1)⟩
def used (b : Body W) (r j : Nat) : Bool := (rngs o X b.As.length b.memo r).any fun y => (range y.2).any fun i => (y.1 + i) / 8 == j
/-- the row of cell r: only the chunks that it reads -/
def ansB (Q : Par) (kb : Nat) (B : Bk W) (i : Nat) (y : Body W × W) (r : Nat) : Ans W := let b := y.1; let cs := chunks 8 ((b.memo.length + 7) / 8) b.memo
  ⟨kb, .ofNat B.bs.length, .ofNat B.ms.length, .ofNat B.nl, tp o DomainTagNumber.wb (B.ws o Q ++ B.ms) i, b.x, b.fee, b.n, b.vbal, b.branch, b.till, b.cmF, y.2, b.lane, memoRoot o b.memo,
    b.As.getD r (zero o), b.As.length, b.memo.length, b.coin, tp o DomainTagNumber.ta b.As r, ((b.pairs.drop (r * Q.C)).take Q.C, tp o DomainTagNumber.wt (b.cellW o Q) r),
    (cs.zipIdx.filter (used o X b r ·.2)).map fun v => (v.1, tp o DomainTagNumber.tm (cs.map (o.H DomainTagNumber.mm)) v.2)⟩
def mkAns (u : Nat) (bk : List (Bk W)) (ρ : Rw W) : Ans W := let B := bk.getD ρ.t ⟨[], [], 0⟩
  ansB o X (Pt ρ.t) (ρ.t % u) B ρ.i (B.bs.getD ρ.i (⟨⟨0, [], 0, 0, 0, 0, zero o, []⟩, 0, [], 0, zero o⟩, zero o)) ρ.r
variable {o P X Z Pt} {D : List (Call W)} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {lv vs ZB M u ix ln bk fl lg}
theorem tp_ok {t l i} {x : W} (e : l[i]? = some x) : (tp o t l i).length = (2 * l.length - 1).log2 ∧ pix (tp o t l i) = i ∧ (val o).climb t x (tp o t l i) = tree o t l := by
  have a := (List.getElem?_eq_some_iff.1 e).1; have b : i < 2 ^ (2 * l.length - 1).log2 := by have := @Nat.lt_log2_self (2 * l.length - 1); omega
  exact ⟨pathOf_length .., bits_pathOf _ _ _ _ _ b, by have := climb_pathOf o t _ l i a b; rwa [getD_eq_getElem?_getD, e] at this⟩
theorem opn_ansB {Q : Par} (on : ∀ c, Q.off c = false) (C : Q.C = X.C) {B : Bk W} {i y k kb ρ} {f : Fd W} (eb : B.bs[i]? = some y) (sz : B.bs.length < 2 ^ 64 ∧ B.ms.length < 2 ^ 64 ∧ B.nl < 2 ^ 64)
    (eh : f.hs[kb]? = some (B.head o Q)) (s : y.1.short = true) (n : y.1.pairs.length = y.1.n.toNat) (m : ρ ∈ X.rowsB o (k * u + kb) i y.1) :
    Ans.opn o X u k f (ansB o X Q kb B i y ρ.r) = some ρ := by
  obtain ⟨⟨l, tl⟩, sh, lt, e⟩ := mem_rowsB m
  generalize ρ.r = r at lt e; subst e
  simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at s
  obtain ⟨a1, a2, a3⟩ := tp_ok (o := o) (t := DomainTagNumber.ta) (x := y.1.As.getD r (zero o)) (show y.1.As[r]? = _ by simp [lt])
  obtain ⟨_, c2, c3⟩ := tp_ok (o := o) (t := DomainTagNumber.wt) (show (y.1.cellW o Q)[r]? = some (cellW o ((y.1.pairs.drop (r * Q.C)).take Q.C)) by
    rw [Body.cellW, getElem?_map, chunks_get.2 ⟨lt, rfl⟩]; rfl)
  have li := (List.getElem?_eq_some_iff.1 eb).1; have lw : (B.ws o Q).length = B.bs.length := length_map ..
  obtain ⟨w1, w2, w3⟩ := tp_ok (o := o) (t := DomainTagNumber.wb) (show (B.ws o Q ++ B.ms)[i]? = some (wtxid o Q y.1 y.2) by rw [getElem?_append_left (lw ▸ li), Bk.ws, getElem?_map, eb]; rfl)
  generalize ea : ansB o X Q kb B i y r = a
  have cs : ∀ {v}, v ∈ a.cs ↔ ∃ j, (chunks 8 ((y.1.memo.length + 7) / 8) y.1.memo)[j]? = some v.1 ∧ used o X y.1 r j = true ∧
      v.2 = tp o DomainTagNumber.tm ((chunks 8 ((y.1.memo.length + 7) / 8) y.1.memo).map (o.H DomainTagNumber.mm)) j := by
    subst ea; simp only [ansB, mem_map, mem_filter, mem_zipIdx_iff_getElem?]
    exact ⟨fun ⟨x, a, b⟩ => by subst b; exact ⟨_, a.1, a.2, rfl⟩, fun ⟨j, a, b, c⟩ => ⟨(_, j), ⟨a, b⟩, by rw [← c]⟩⟩
  have tq := fun {j x} (e : (chunks 8 ((y.1.memo.length + 7) / 8) y.1.memo)[j]? = some x) => tp_ok (o := o) (t := DomainTagNumber.tm) (show (map (o.H DomainTagNumber.mm) _)[j]? = some (o.H DomainTagNumber.mm x) by rw [getElem?_map, e]; rfl)
  have kn : ∀ v ∈ rngs o X y.1.As.length y.1.memo r, ∀ i < v.2, v.1 + i < y.1.memo.length → a.known (v.1 + i) = y.1.memo[v.1 + i]? := fun v m i p q => by
    have g := (chunks_get (C := 8) (l := y.1.memo)).2 ⟨show (v.1 + i) / 8 < (y.1.memo.length + 7) / 8 by omega, rfl⟩
    unfold Ans.known; cases e : a.cs.find? (pix ·.2 == (v.1 + i) / 8) with
    | none => exact (find?_eq_none.1 e (_, _) (cs.2 ⟨_, g, by simp only [used, any_eq_true, mem_range, beq_iff_eq]; exact ⟨v, m, i, p, rfl⟩, rfl⟩) (beq_iff_eq.2 (tq g).2.1)).elim
    | some x =>
      obtain ⟨j, b, _, d⟩ := cs.1 (mem_of_find?_eq_some e); have := find?_some e; rw [beq_iff_eq, d, (tq b).2.1] at this
      rw [Option.bind_some, (chunks_get.1 b).2, this, getElem?_take_of_lt (by omega), getElem?_drop]; congr 1; omega
  have ml : a.ml = y.1.memo.length := by subst ea; rfl
  have ag : ∀ v ∈ rngs o X y.1.As.length y.1.memo r, ∀ i < v.2, y.1.memo[v.1 + i]? = (a.memo o)[v.1 + i]? := fun v m i p => by
    by_cases q : v.1 + i < y.1.memo.length <;> simp [Ans.memo, ml, q, kn v m i p]
  obtain ⟨r1, r2, r3⟩ := rngs_eq (show _ = (a.memo o).length by simp [Ans.memo, ml]) ag
  have rg : rngs o X y.1.As.length (a.memo o) r = rngs o X y.1.As.length y.1.memo r := by simp only [rngs, sizes, ← tys_eq (o := o) (ag _ (.head _))]
  have c1 : ∀ v ∈ a.cs, (val o).climb DomainTagNumber.tm (o.H DomainTagNumber.mm v.1) v.2 = memoRoot o y.1.memo := fun v m => let ⟨j, b, _, d⟩ := cs.1 m; d ▸ (tq b).2.2
  have k1 : ∀ v ∈ rngs o X y.1.As.length y.1.memo r, ∀ i < v.2, y.1.memo.length ≤ v.1 + i ∨ (a.known (v.1 + i)).isSome = true :=
    fun v m i p => (Nat.lt_or_ge ..).symm.imp_right fun q => by simp [kn v m i p q, q]
  have wx : o.H DomainTagNumber.wtx (a.wIn o) = wtxid o Q y.1 y.2 := by subst ea; simp only [Ans.wIn, Ans.mIn, ansB, a3, Cl.rt, c3, wtxid, Body.wtxIn, Hd.m, uN_on on, u_on on]
  unfold Ans.opn Ans.tst Ans.rw; rw [wx]; generalize a.memo o = m' at *; generalize a.known = kk at *; generalize a.cs = cc at *; subst ea
  simp only [ansB, a1, a2, c2, w2, eh, rg, ← r1, ← r2, ← r3, sh, Option.any_some, blkHas, w1, w3, UInt64.toNat_ofNat', Nat.mod_eq_of_lt sz.1, Nat.mod_eq_of_lt sz.2.1, Nat.mod_eq_of_lt sz.2.2]
  rw [ite_eq_left, row, C]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, all_eq_true, mem_range, Bool.or_eq_true, bne_iff_ne, length_append, lw, Bk.head, blkRoot, true_and, and_true]
  exact ⟨li, ⟨⟨⟨⟨⟨⟨decide_eq_true s.1.1, decide_eq_true s.1.2⟩, decide_eq_true s.2⟩, lt⟩, c1⟩, n ▸ l⟩, tl⟩, fun v m i p => (k1 v m i p).imp_left decide_eq_true⟩
variable (c : Cx o P D) (I : IXAll D F Sg lv vs ZB M u ix ln bk)
include I
theorem test_mk {ls k off} (le : (k + 1) * u ≤ bk.length) (e : ix ((k + 1) * u - 1) = ixOf o (ls k)) : Fd.test o P off u k (rtOf o P lv (k * u)) (mkFd o P F.at' u ln bk lv ls k) = true := by
  have u0 := I.u0; have ln' := I.len; have rm := I.room; have s := Nat.succ_mul k u; rw [Nat.succ_eq_add_one] at s
  have lt : (k + 1) * u - 1 < lv.length := by omega
  have g : (lv.take ((k + 1) * u)).getD ((k + 1) * u - 1) [] = lv[(k + 1) * u - 1] := by rw [getD_eq_getElem?_getD, getElem?_take_of_lt (by omega), getElem?_eq_getElem lt]; rfl
  have m := I.has _ _ (getElem?_eq_getElem lt) (show lxOf o (ixOf o (ls k)) (ln ((k + 1) * u - 1)) (unitHs o F.at' u bk ((k + 1) * u - 1)) ∈ _ by simp [exX, e, show (k + 1) * u - 1 + 1 = (k + 1) * u by omega])
  have i := idxOf_lt_length_of_mem m; have := rm.2 _ (getElem_mem lt)
  have cl := AppendTrees.climb_path2 (Safe.nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take ((k + 1) * u)) _ _ (by simp; omega) (g ▸ i) (by omega) (by rw [g]; omega)
  rw [g, getD_eq_getElem?_getD, getElem?_eq_getElem i, getElem_idxOf, Option.getD_some] at cl
  simp only [Fd.test, mkFd, Fd.lx, g, climb_val, cl, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, pix, ofBits_idx, AppendTrees.path_length, true_and]
  refine ⟨⟨⟨by simp [AppendTrees.path2], .inr ?_⟩, rfl⟩, ?_⟩
  · rw [AppendTrees.path2, drop_left' (AppendTrees.path_length ..), AppendTrees.idx_path _ _ _ _ _ (by omega)]; omega
  · by_cases z : k * u = 0
    · exact .inl (.inr (by rw [z]; exact AppendTrees.root_nil ..))
    generalize er : (lv.take ((k + 1) * u)).map (AppendTrees.root (Safe.nd o DomainTagNumber.nd) (zero o) P.dI) = rs
    have lr : rs.length = (k + 1) * u := by rw [← er]; simp; omega
    have q : ∀ j < k * u, (rs.take (k * u)).getD j (zero o) = rs.getD j (zero o) := fun j l => by simp [l]
    refine .inr ⟨by rw [AppendTrees.climb_path _ _ _ _ _ (by omega) (by omega), ← er]; rfl, ?_⟩
    rw [lft_path _ rs (rs.take (k * u)) _ (by omega) (by simp; omega) fun j l => q j (by omega), ← q _ (by omega), AppendTrees.climb_path _ _ _ _ _ (by simp; omega) (by omega),
      ← er, ← map_take, take_take, Nat.min_eq_left (by omega)]; rfl
include c
/-- with no virtual action: an A_r serves one row -/
theorem A_one (nv : ∀ t, (F.at' t).vt.on = false) : ∀ a ∈ X.rows o (chOf ZB), ∀ b ∈ X.rows o (chOf ZB), a.A = b.A → a = b := fun a ma b mb e => by
  obtain ⟨_, x, p⟩ := Ver.mem_rows.1 ma; obtain ⟨_, y, q⟩ := Ver.mem_rows.1 mb
  obtain ⟨z, az, rfl, t⟩ := I.lay.at x; obtain ⟨z', bz, rfl, t'⟩ := I.lay.at y
  obtain ⟨⟨n, _⟩, _, l, p⟩ := mem_rowsB p; obtain ⟨_, _, l', q⟩ := mem_rowsB q
  have h := (I.ok.body z az.mem).1
  have e : z.A o a.r = z'.A o b.r := (congrArg Rw.A p).symm.trans (e.trans (congrArg Rw.A q))
  obtain ⟨_, r1, r2⟩ := A_share c h (I.ok.body z' bz.mem).1 l l' e
  obtain ⟨e1, e2⟩ := root_same c I.ok az bz r1 r2
  obtain rfl : z = z' := by obtain ⟨_, a1, a2⟩ := az; obtain ⟨_, b1, b2⟩ := bz; rw [e1, b1] at a1; cases a1; rw [e2, b2] at a2; cases a2; rfl
  refine pl_inj ma mb (Prod.ext (t.symm.trans t') (Prod.ext e2 (Classical.byContradiction fun ne => ?_)))
  have cz := cx (F := F) c z.t
  have ks := (cz.cell_inj cz h h l l' e).2.1
  have nd : ((z.aps o (F.at' z.t)).map (·.g.1)).Nodup := by
    have := (nodup_cons.1 h.nodup).2.sublist (fst_sub z.b.pairs).1; rwa [← h.aps_pairs cz, map_map] at this
  rw [WB.aps, map_flatMap] at nd
  have ce : (z.cell o (F.at' z.t) a.r).map (·.key o (F.at' z.t)) = (z.cell o (F.at' z.t) b.r).map (·.key o (F.at' z.t)) := by
    have f := fun k => fm_ks o (F.at' z.t) (fun | .off => none | y => some y) rfl z [k]
    have g : ∀ x : AP W, (match x.key o (F.at' z.t) with | .off => none | y => some y) = some (x.key o (F.at' z.t)) := fun x => by unfold AP.key; cases x.p.sp <;> cases x.isV o (F.at' z.t) <;> rfl
    simp only [flatMap_singleton, g, filterMap_eq_map'] at f; rw [← f, ← f, ks]
  obtain ⟨v, mv⟩ := exists_mem_of_length_pos (l := z.cell o (F.at' z.t) a.r) (by
    have a1 := congrArg length (h.cell_g l); have a2 := cz.ok.C.1; have a3 := (Nat.le_div_iff_mul_le a2).1 (show a.r + 1 ≤ (F.at' z.t).cells _ from Nat.lt_of_lt_of_eq l h.count.2.2.2)
    rw [length_map] at a1; rw [a1]; simp only [length_take, length_drop, h.count.2.2.1, Nat.add_mul, Fam.at'] at a2 a3 ⊢; omega)
  obtain ⟨w, mw, k⟩ := mem_map.1 (ce ▸ mem_map_of_mem mv)
  have pv := h.cell l mv; have pw := h.cell l' mw
  have g : w.g.1 = v.g.1 := by
    have iv : ∀ x : AP W, x.isV o (F.at' z.t) = false := fun x => by simp [AP.isV, Pos.isV, nv]
    cases s : v.p.sp <;> cases s' : w.p.sp <;> simp only [AP.key, s, s', iv, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq, Key.out.injEq, Key.spend.injEq] at k
    · rw [(pv.out cz (by simp [AP.out, s, iv])).1, (pw.out cz (by simp [AP.out, s', iv])).1, k.1]
    · obtain ⟨e1, e2, e3, e4, _⟩ := cz.scm pw.pos pv.pos s' s ((note_cm s').symm.trans (k ▸ note_cm s))
      have a1 := (pv.shows cz s).1; have a2 := (pw.shows cz s').1
      simp only [AP.mkk, Pos.mkk, e1, e2, e3, e4] at a1 a2; exact a2.trans a1.symm
  rcases tri (nodup_flatMap.1 nd).2 _ (mem_range.2 l) _ (mem_range.2 l') with d | d | d
  · exact ne d
  · exact d (mem_map_of_mem mv) (g ▸ mem_map_of_mem mw)
  · exact d (mem_map_of_mem mw) (g ▸ mem_map_of_mem mv)
/-- the true server above a root of the chain: n whole units, lists ls as the node hashed them -/
theorem leaf_srv (C : ∀ t, (F.at' t).C = X.C) (nv : ∀ t, (F.at' t).vt.on = false) {ls k n vr} (le : (k + n) * u ≤ bk.length) (e : ∀ j < k + n, k ≤ j → ix ((j + 1) * u - 1) = ixOf o (ls j))
    (cf : ∀ j < k + n, k ≤ j → fdC o (mkFd o P F.at' u ln bk lv ls j) ⊆ D) (ca : ∀ ρ ∈ X.rows o (chOf ZB), ansC o (mkAns o X F.at' u bk ρ) ⊆ D) :
    (leaf o P X Z vr u).Srv o X (chOf ZB) (rtOf o P lv) (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) k (rtOf o P lv (k * u)) ((range' k n).map (mkFd o P F.at' u ln bk lv ls)) (mkAns o X F.at' u bk) := by
  refine ⟨?_, forall_mem_map.2 fun j m => ⟨cf j (mem_range'_1.1 m).2 (mem_range'_1.1 m).1, ⟨_, rfl⟩, ca⟩, A_one c I nv, fun j f ef ρ m => ?_⟩
  · clear cf; induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [range'_succ, map_cons, chain, Bool.and_eq_true]
      exact ⟨test_mk (off := fun _ => false) I (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) le) (e k (by omega) (Nat.le_refl _)),
        ih (by rwa [Nat.add_right_comm]) fun j l _ => e j (by omega) (by omega)⟩
  · obtain ⟨mr, l1, l2⟩ := mem_unit.1 m; obtain ⟨b, ab, p⟩ := Ver.mem_rows.1 mr
    obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map ▸ ef)
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 a
    obtain ⟨z, az, zb, _⟩ := I.lay.at ab; have H := (I.ok.body z az.mem).1
    obtain ⟨_, a1, a2⟩ := ab; rw [← I.bs, getElem?_map, Option.map_eq_some_iff] at a1; obtain ⟨B, eB, rfl⟩ := a1
    rw [getElem?_map, Option.map_eq_some_iff] at a2; obtain ⟨y, ey, rfl⟩ := a2
    simp only [leaf, Nat.succ_mul] at l1 l2
    have t : (k + j) * u + ρ.t % u = ρ.t := by
      obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le l1; rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [leaf, mkAns, getD_eq_getElem?_getD, eB, ey, Option.getD_some, getElem_range', Nat.one_mul]
    refine opn_ansB (F.ok _).on (C _) ey (I.size B (mem_of_getElem? eB)) ?_ (zb ▸ H.short) (zb ▸ H.count.2.2.1) (t.symm ▸ p)
    simp only [mkFd, unitHs, heads, getElem?_drop, Nat.succ_mul, show (k + j) * u + u - 1 + 1 - u + ρ.t % u = ρ.t by omega]
    rw [getElem?_take_of_lt (by omega), getElem?_map, getElem?_zipIdx, eB]; simp
variable (L : Z.Law o X) (C : ∀ t, (F.at' t).C = X.C) (ls : Lists o X Z D (chOf ZB) u ix fl lg) {au vr : W} {k0 R0 s}
  (b0 : (leaf o P X Z vr u).Born (fdC o · ⊆ D) k0 R0) (q : X.Rec o P Hs au vr ((chOf ZB).take (k0 * u)) = [])
  (r : (leaf o P X Z vr u).Reach o P Hs X au vr (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) k0 R0 s)
include L C ls b0 q r
/-- the cache is true, on the leaf chain -/
theorem cache_true {k R h b} (m : (k, R) ∈ (s.k, s.R) :: s.old) (e : R = rtOf o P lv h) (l : b ≤ k * u) : k * u ≤ h ∧ cutTo b s.log = X.Rec o P Hs au vr ((chOf ZB).take b) :=
  true_or_stays (leaf_index c I L C ls) (b0.on (leaf_index c I L C ls)) q r m e l
omit b0 q r in
/-- from any birthday root, tested or not -/
theorem cache_true_any {k0 R0 s k R h b} (q : X.Rec o P Hs au vr ((chOf ZB).take (k0 * u)) = []) (r : (leaf o P X Z vr u).Reach o P Hs X au vr (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) k0 R0 s)
    (m : (k, R) ∈ (s.k, s.R) :: s.old) (e : R = rtOf o P lv h) (l : b ≤ k * u) : ((k, R) = (k0, R0) ∨ k * u ≤ h) ∧ cutTo b s.log = X.Rec o P Hs au vr ((chOf ZB).take b) :=
  true_any (leaf_index c I L C ls) q r m e l
omit b0 in
/-- On the leaf chain: from a snapshot on the chain, one pass on true data reaches any unit end of the chain, with Rec -/
theorem sync_reaches (nv : ∀ t, (F.at' t).vt.on = false) {lst n} (on : s.R = rtOf o P lv (s.k * u)) (le : (s.k + n) * u ≤ bk.length) (e : ∀ j < s.k + n, s.k ≤ j → ix ((j + 1) * u - 1) = ixOf o (lst j))
    (cf : ∀ j < s.k + n, s.k ≤ j → fdC o (mkFd o P F.at' u ln bk lv lst j) ⊆ D) (ca : ∀ ρ ∈ X.rows o (chOf ZB), ansC o (mkAns o X F.at' u bk ρ) ⊆ D) :
    ∃ s', (leaf o P X Z vr u).sync o P Hs X au vr s ((range' s.k n).map (mkFd o P F.at' u ln bk lv lst))
      (fun y => ((leaf o P X Z vr u).cls o X (chOf ZB) (cutG o X Z fl lg) s.k y).map (mkAns o X F.at' u bk)) = some s' ∧ s'.k = s.k + n ∧
      s'.log = X.Rec o P Hs au vr ((chOf ZB).take ((s.k + n) * u)) := by
  have J := leaf_index c I L C ls (vr := vr)
  obtain ⟨s', a, b, d⟩ := Srv.sync J (r.inv' J q) (on ▸ leaf_srv c I C nv le e cf ca)
  rw [length_map, length_range'] at b; exact ⟨s', a, b, b ▸ d ⟨_, on⟩⟩
omit b0 q r
/-- X bound by the pin rule -/
theorem view_true_pin (LX : Safe.SeedWalletLaws.Law o P X) {off : Nat → Bool} {back lb} (on : ∀ i, off i = false) (f : ∀ z ∈ ZB.flatten, lb z.b.branch = true → Pin o P D back lv z) {q b view t i y}
    (p : Rdr.Plan o P Hs X au vr (leaf o P X Z vr u) (chOf ZB) (rtOf o P lv) (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) ((bsP o P off u).live lb) D (bcP o P) (F.N 0).nfC q b view)
    (a : Safe.SeedWalletLaws.At (chOf ZB) t i y) (e : q.hd.m o P = y.m o P) : view = X.Rec o P Hs au vr ((chOf ZB).take b) ∧ b ≤ t ∧ t ≤ q.hd.till.toNat ∧ q.acts true = insOfZ F ZB t i :=
  true_view LX c.num (leaf_index c I L C ls) (facts c I.ok I.lay) (I.baseP c on f) p a e
/-- the same, X bound by the floor rule -/
theorem view_true_floor (LX : Safe.SeedWalletLaws.Law o P X) {off : Nat → Bool} {g lb} (on : ∀ i, off i = false) (f : ∀ z ∈ ZB.flatten, lb z.b.branch = true → Flr o (F.at' z.t) D g z) {q b view t i y}
    (p : Rdr.Plan o P Hs X au vr (leaf o P X Z vr u) (chOf ZB) (rtOf o P lv) (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) ((bsF o P off u).live lb) D (bcF o) (F.N 0).nfC q b view)
    (a : Safe.SeedWalletLaws.At (chOf ZB) t i y) (e : q.hd.m o P = y.m o P) : view = X.Rec o P Hs au vr ((chOf ZB).take b) ∧ b ≤ t ∧ t ≤ q.hd.till.toNat ∧ q.acts true = insOfZ F ZB t i :=
  true_view LX c.num (leaf_index c I L C ls) (facts c I.ok I.lay) (I.baseF c on f) p a e
/-- two mined plans share no input, and are ordered or concurrent -/
theorem ordered_pin (LX : Safe.SeedWalletLaws.Law o P X) {off : Nat → Bool} {back lb} (on : ∀ i, off i = false) (f : ∀ z ∈ ZB.flatten, lb z.b.branch = true → Pin o P D back lv z) {q b view t i y q' b' view' t' i' y'}
    (p : Rdr.Plan o P Hs X au vr (leaf o P X Z vr u) (chOf ZB) (rtOf o P lv) (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) ((bsP o P off u).live lb) D (bcP o P) (F.N 0).nfC q b view)
    (a : Safe.SeedWalletLaws.At (chOf ZB) t i y) (e : q.hd.m o P = y.m o P)
    (p' : Rdr.Plan o P Hs X au vr (leaf o P X Z vr u) (chOf ZB) (rtOf o P lv) (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) ((bsP o P off u).live lb) D (bcP o P) (F.N 0).nfC q' b' view')
    (a' : Safe.SeedWalletLaws.At (chOf ZB) t' i' y') (e' : q'.hd.m o P = y'.m o P) (ne : ¬ (t = t' ∧ i = i')) :
    (∀ n ∈ q.acts true, n ∉ q'.acts true) ∧ (X.Rec o P Hs au vr ((chOf ZB).take (t + 1)) <+: view' ∨ X.Rec o P Hs au vr ((chOf ZB).take (t' + 1)) <+: view ∨
      (b' ≤ t ∧ t ≤ q.hd.till.toNat) ∧ b ≤ t' ∧ t' ≤ q'.hd.till.toNat) :=
  ordered LX c.num (leaf_index c I L C ls) (facts c I.ok I.lay) (I.baseP c on f) p a e p' a' e' ne
theorem ordered_floor (LX : Safe.SeedWalletLaws.Law o P X) {off : Nat → Bool} {g lb} (on : ∀ i, off i = false) (f : ∀ z ∈ ZB.flatten, lb z.b.branch = true → Flr o (F.at' z.t) D g z) {q b view t i y q' b' view' t' i' y'}
    (p : Rdr.Plan o P Hs X au vr (leaf o P X Z vr u) (chOf ZB) (rtOf o P lv) (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) ((bsF o P off u).live lb) D (bcF o) (F.N 0).nfC q b view)
    (a : Safe.SeedWalletLaws.At (chOf ZB) t i y) (e : q.hd.m o P = y.m o P)
    (p' : Rdr.Plan o P Hs X au vr (leaf o P X Z vr u) (chOf ZB) (rtOf o P lv) (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) ((bsF o P off u).live lb) D (bcF o) (F.N 0).nfC q' b' view')
    (a' : Safe.SeedWalletLaws.At (chOf ZB) t' i' y') (e' : q'.hd.m o P = y'.m o P) (ne : ¬ (t = t' ∧ i = i')) :
    (∀ n ∈ q.acts true, n ∉ q'.acts true) ∧ (X.Rec o P Hs au vr ((chOf ZB).take (t + 1)) <+: view' ∨ X.Rec o P Hs au vr ((chOf ZB).take (t' + 1)) <+: view ∨
      (b' ≤ t ∧ t ≤ q.hd.till.toNat) ∧ b ≤ t' ∧ t' ≤ q'.hd.till.toNat) :=
  ordered LX c.num (leaf_index c I L C ls) (facts c I.ok I.lay) (I.baseF c on f) p a e p' a' e' ne
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.cache_true
#print axioms LedgerRules.ChainCircuits.SeedWallet.sync_reaches
#print axioms LedgerRules.ChainCircuits.SeedWallet.view_true_pin
#print axioms LedgerRules.ChainCircuits.SeedWallet.view_true_floor
#print axioms LedgerRules.ChainCircuits.SeedWallet.ordered_pin
#print axioms LedgerRules.ChainCircuits.SeedWallet.ordered_floor
