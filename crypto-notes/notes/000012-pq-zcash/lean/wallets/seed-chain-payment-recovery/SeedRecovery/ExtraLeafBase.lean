import SeedRecovery.LedgerFacts
/-! The base property on the climb of the ledger with extra leaves (IX), bound by the floor rule or by the pin rule. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {t : Nat}
local notation "UP" => AppendTrees.up (nd o t) (zero o)
local notation "RT" => AppendTrees.root (nd o t) (zero o)
local notation "CL" => AppendTrees.climb (nd o t)
section
variable (nc : NC o.H (zero o) D)
include nc
theorem NC.lft0 (p : List (Bool × W)) : ∀ {x xs}, climbC o t x p ⊆ D → treeC o (zero o) t p.length xs ⊆ D → CL x p = RT p.length xs →
    (p ≠ [] → 2 * (AppendTrees.idx p / 2) < xs.length) ∧ ∀ ys, (p ≠ [] → 2 * (AppendTrees.idx p / 2) < ys.length) → ys.length ≤ AppendTrees.idx p + 1 →
      (∀ j < AppendTrees.idx p, ys.getD j (zero o) = xs.getD j (zero o)) → CL (ys.getD (AppendTrees.idx p) (zero o)) (lft o p) = RT p.length ys := by
  induction p with
  | nil => exact fun _ _ _ => ⟨nofun, fun ys _ _ _ => (AppendTrees.root_zero ..).symm⟩
  | cons s p ih =>
    intro x xs c1 t1 a; obtain ⟨f, s⟩ := s
    simp only [climbC, treeC, ndC, length_cons, AppendTrees.tcalls, AppendTrees.calls, map_cons, map_append, cons_subset, append_subset, AppendTrees.root_up] at c1 t1 a ⊢
    have u := nc.climb c1.2 t1.2 rfl a
    have g := fun (ys : List W) (l : 2 * AppendTrees.idx p < ys.length) (m : ys.length ≤ 2 * AppendTrees.idx p + 2) (x0 : 2 * AppendTrees.idx p < xs.length) (e : ∀ j < 2 * AppendTrees.idx p, ys.getD j (zero o) = xs.getD j (zero o)) =>
      AppendTrees.up_getD _ _ _ _ l ▸ (ih c1.2 t1.2 a).2 (UP ys) (fun _ => by simp; omega) (by simp; omega) fun j h => by
        rw [AppendTrees.up_getD _ _ _ _ (by omega), AppendTrees.up_getD _ _ _ _ (by omega), e _ (by omega), e _ (by omega)]
    cases f <;> obtain ⟨u0, u1, u2⟩ := nc.opn t1.1 c1.1 u <;>
      simp only [AppendTrees.idx, Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_comm 1] <;> refine ⟨fun _ => by omega, fun ys l m e => ?_⟩ <;>
      have l := l nofun <;> rw [← g ys (by omega) (by omega) u0 fun j h => e j (by omega)]
    · rw [getD_out (i := 2 * AppendTrees.idx p + 1) (by omega)]; rfl
    · rw [e (2 * AppendTrees.idx p) (by omega), ← u1]; rfl
/-- the floor word is the root of a prefix, literally -/
theorem NC.lftG {p : List (Bool × W)} {x} (c1 : climbC o t x p ⊆ D) (g) : ∀ {xs}, treeC o (zero o) t (p.length + g) xs ⊆ D → CL x p = RT (p.length + g) xs →
    ∃ k, CL x (lft o p) = RT (p.length + g) (xs.take k) := by
  induction g with
  | zero =>
    intro xs t1 a; obtain ⟨u, v⟩ := nc.lft0 p c1 t1 a
    have e : ∀ j ≤ AppendTrees.idx p, (xs.take (AppendTrees.idx p + 1)).getD j (zero o) = xs.getD j (zero o) := fun j l => by simp [Nat.lt_succ_of_le l]
    exact ⟨_, nc.climb c1 t1 rfl a ▸ e _ (Nat.le_refl _) ▸ v _ (fun n => by have := u n; simp; omega) (by simp; omega) fun j l => e j (by omega)⟩
  | succ g ih =>
    intro xs t1 a
    simp only [← Nat.add_assoc, treeC, ndC, AppendTrees.tcalls, map_append, append_subset, AppendTrees.root_up] at t1 a ⊢
    obtain ⟨k, e⟩ := ih t1.2 a; exact ⟨2 * k, by rw [AppendTrees.up_take]; exact e⟩
theorem NC.short {p : List (Bool × W)} {x} (c1 : climbC o t x p ⊆ D) (k) : ∀ {xs}, treeC o (zero o) t (p.length + k + 1) xs ⊆ D → CL x p = RT (p.length + k + 1) xs →
    x = zero o ∨ Tag o D t x := by
  induction k with
  | zero =>
    intro xs t1 a
    simp only [treeC, ndC, AppendTrees.tcalls, map_append, append_subset, AppendTrees.root_up] at t1 a
    rw [nc.climb c1 t1.2 rfl a]
    by_cases l : 2 * AppendTrees.idx p < xs.length
    · exact .inr ⟨_, t1.1 (mem_map_of_mem (AppendTrees.pairs_mem _ xs _ l)), AppendTrees.up_getD _ _ _ _ l⟩
    · exact .inl (getD_out (by simp; omega))
  | succ k ih =>
    intro xs t1 a; rw [AppendTrees.root_up] at a
    rw [treeC, AppendTrees.tcalls, ndC, map_append, append_subset] at t1; exact ih t1.2 a
end
theorem getD_some {l : List W} {i x} (e : x = l.getD i (zero o)) (n : x ≠ zero o) : l[i]? = some x := by
  rw [getD_eq_getElem?_getD] at e; cases q : l[i]? <;> simp_all
/-- by tags, a climb of any length from a word of tag s to a tree over words of tag s has the tree's depth and names the place -/
theorem Cx.any (c : Cx o P D) {s d x xs} {p : List (Bool × W)} (ne : s ≠ t) (c1 : climbC o t x p ⊆ D) (t1 : treeC o (zero o) t d xs ⊆ D) (tx : Tag o D s x)
    (ts : ∀ y ∈ xs, Tag o D s y) (a : CL x p = RT d xs) : p.length = d ∧ xs[AppendTrees.idx p]? = some x := by
  rcases Nat.lt_trichotomy p.length d with l | l | l
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    exact ((c.nc.short c1 k t1 a).elim (c.nz tx) fun g => ne (c.tag tx g)).elim
  · exact ⟨l, getD_some (c.nc.climb c1 t1 l a) (c.nz tx)⟩
  · obtain ⟨u, y, v, rfl, lv⟩ : ∃ u y v, p = u ++ y :: v ∧ v.length = d :=
      ⟨p.take (p.length - d - 1), p[p.length - d - 1], p.drop (p.length - d - 1 + 1), by rw [← drop_eq_getElem_cons, take_append_drop], by simp; omega⟩
    simp only [climbC, calls_append, ndC, map_append, append_subset, AppendTrees.calls, map_cons, cons_subset, AppendTrees.climb_append] at c1 a
    have g : Tag o D t (AppendTrees.step (nd o t) (CL x u) y) := by obtain ⟨_ | _, _⟩ := y <;> exact ⟨_, c1.2.1, rfl⟩
    exact (ne (c.tag (ts _ (mem_of_getElem? (getD_some (c.nc.climb c1.2.2 t1 lv a) (c.nz g)))) g)).elim
namespace SeedWalletLaws
theorem flat_inj : ∀ {l m : List (W × W)}, (l.flatMap fun g => [g.1, g.2]) = (m.flatMap fun g => [g.1, g.2]) → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, e => by
    simp only [flatMap_cons, cons_append, nil_append, cons.injEq] at e; rw [Prod.ext e.1 e.2.1, flat_inj e.2.2]
section
variable (c : Cx o P D) {Q : Par}
include c
/-- a word under H_head is the wtxid of the body at the place that the path names -/
theorem head_has {B : Bk W} (k : headC o Q B ⊆ D) (s : B.bs.length < 2 ^ 64 ∧ B.ms.length < 2 ^ 64) {nw nm nl : Nat} {x p} (s' : nw < 2 ^ 64 ∧ nm < 2 ^ 64)
    (k1 : (DomainTagNumber.wh, [(val o).pk (.ofNat nw) (.ofNat nm) (.ofNat nl) 0, (val o).climb DomainTagNumber.wb x p]) ∈ D) (k2 : climbC o DomainTagNumber.wb x p ⊆ D)
    (h : blkHas o (B.head o Q) nw nm nl x p = true) : nw = B.bs.length ∧ ∃ y, B.bs[AppendTrees.idx p]? = some y ∧ x = wtxid o Q y.1 y.2 ∧ wtxC o Q y ⊆ D := by
  simp only [blkHas, Bk.head, blkRoot, blkTop, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ofBits_idx] at h
  simp only [headC, cons_subset, append_subset] at k
  obtain ⟨e1, e2⟩ := c.two k1 k.1 h.2
  obtain ⟨a, b, _⟩ := c.num.pk e1
  have a := congrArg UInt64.toNat a; have b := congrArg UInt64.toNat b
  have lw : (B.ws o Q).length = B.bs.length := length_map ..
  simp only [UInt64.toNat_ofNat', lw] at a b
  rw [Nat.mod_eq_of_lt s'.1, Nat.mod_eq_of_lt s.1] at a; rw [Nat.mod_eq_of_lt s'.2, Nat.mod_eq_of_lt s.2] at b
  rw [climb_val, ChainCircuits.tree, root_eq] at e2
  have := c.nc.climb k2 k.2.1 (by rw [h.1.1, length_append, lw, a, b]) e2
  have lt : AppendTrees.idx p < B.bs.length := a ▸ h.1.2
  refine ⟨a, _, getElem?_eq_getElem lt, ?_, fun _ m => k.2.2 (mem_flatMap.2 ⟨_, getElem_mem lt, m⟩)⟩
  rw [getD_eq_getElem?_getD, getElem?_append_left (lw ▸ lt), Bk.ws, getElem?_map, getElem?_eq_getElem lt] at this; exact this
/-- a cell that climbs to the pair tree of a body is the cell at the place named -/
theorem cell_has {y : Body W × W} (k : wtxC o Q y ⊆ D) {x : List (W × W) × Path W Bool} (k1 : (DomainTagNumber.wc, x.1.flatMap fun g => [g.1, g.2]) ∈ D)
    (k2 : climbC o DomainTagNumber.wt (cellW o x.1) x.2 ⊆ D) (e : Cl.rt o x = tree o DomainTagNumber.wt (y.1.cellW o Q)) : (chunks Q.C y.1.As.length y.1.pairs)[AppendTrees.idx x.2]? = some x.1 := by
  simp only [wtxC, cons_subset, append_subset] at k
  rw [Cl.rt, climb_val, ChainCircuits.tree, root_eq] at e
  have := (c.any (s := DomainTagNumber.wc) (by decide) k2 k.2.1 ⟨_, k1, rfl⟩ (forall_mem_map.2 fun l m => ⟨_, k.2.2 (mem_map_of_mem m), rfl⟩) e).2
  rw [Body.cellW, getElem?_map, Option.map_eq_some_iff] at this
  obtain ⟨l, a, b⟩ := this
  rw [a, flat_inj (c.nc.args (k.2.2 (mem_map_of_mem (mem_of_getElem? a))) k1 b).2]
end
theorem chunk_sub {C n} {l x : List (W × W)} (m : x ∈ chunks C n l) : x ⊆ l := fun _ a =>
  mem_of_mem_take (chunks_flat C n l ▸ mem_flatten.2 ⟨x, m, a⟩)
theorem unit_get {Pt u bk i k h} (e : (unitHs o Pt u bk i)[k]? = some h) : i + 1 - u + k ≤ i ∧ ∃ B, bk[i + 1 - u + k]? = some B ∧ h = B.head o (Pt (i + 1 - u + k)) := by
  simp only [unitHs, heads, getElem?_drop, getElem?_take, getElem?_map, getElem?_zipIdx, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Nat.zero_add] at e
  obtain ⟨l, _, ⟨B, a, rfl⟩, rfl⟩ := e
  exact ⟨by omega, B, a, rfl⟩
variable {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {lv vs ZB M u ix ln bk} (I : IX F Sg D lv vs ZB M u ix ln bk)
include I
theorem IX.blk {t B} (e : bk[t]? = some B) : headC o (F.at' t) B ⊆ D ∧ ((t + 1) % u = 0 → (tlx, ix t :: ln t :: unitHs o F.at' u bk t) ∈ D) ∧
    (chOf ZB)[t]? = some (B.bs.map (·.1)) :=
  have m := mem_zipIdx_iff_getElem?.2 (show bk[(B, t).2]? = some (B, t).1 from e)
  ⟨fun _ a => I.calls (mem_flatMap.2 ⟨_, m, mem_append_left _ a⟩), fun g => I.calls (mem_flatMap.2 ⟨_, m, mem_append_right _ (by simp [g])⟩),
    by rw [← I.bs, getElem?_map, e]; rfl⟩
variable (c : Cx o P D)
include c
/-- a leaf of tag tlx is the chain's lx -/
theorem IX.leaf {i l a b hs} (e : lv[i]? = some l) (k : (tlx, a :: b :: hs) ∈ D) (m : lxOf o a b hs ∈ l) :
    i < bk.length ∧ (i + 1) % u = 0 ∧ a = ix i ∧ b = ln i ∧ hs = unitHs o F.at' u bk i := by
  have lt : i < bk.length := I.len ▸ (List.getElem?_eq_some_iff.1 e).1
  rcases I.ok.leaf i l e _ m with ⟨z, mz, _, g⟩ | ⟨n, mn, g⟩ | g
  · exact (not_lx (cx c _) (I.ok.body z mz).1 g ⟨_, k, rfl⟩).elim
  · cases (c.nc.args (I.ok.mint _ mn).1 k g).1
  · unfold exX at g; split at g; swap; cases g
    next w => exact ⟨lt, w, by simpa only [cons.injEq] using (c.nc.args k ((I.blk (getElem?_eq_getElem lt)).2.1 w) (mem_singleton.1 g)).2⟩
/-- an lx that climbs to rt_h is the chain's, in the block below h that the path names -/
theorem IX.lx {h a b hs} {q : Path W Bool} (k : (tlx, a :: b :: hs) ∈ D) (k2 : climbC o DomainTagNumber.nd (lxOf o a b hs) q ⊆ D) (l : q.length = P.dI + P.dH)
    (e : (val o).climb DomainTagNumber.nd (lxOf o a b hs) q = rtOf o P lv h) : let i := AppendTrees.idx (q.drop P.dI)
    i < h ∧ i < bk.length ∧ (i + 1) % u = 0 ∧ a = ix i ∧ b = ln i ∧ hs = unitHs o F.at' u bk i := by
  obtain ⟨ls, g, m⟩ := c.nc.climb2 k2 (I.ok.tree h) l (c.nc.ne k) (climb_val DomainTagNumber.nd _ q ▸ e)
  rw [getElem?_take, Option.ite_none_right_eq_some] at g
  exact ⟨g.1, I.leaf c g.2 k m⟩
theorem IX.climb {off} (on : ∀ i, off i = false) {g h x y t} (e : showsX o P off u g (rtOf o P lv h) x y = some t) (k : clC o g ⊆ D) :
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
omit I in
/-- the floor rule, literally: a witnessed form with a rho on X != 0 has X = rt_h, h at most its height -/
theorem floor_lit {Au} {N : Slot o P Hs} {z g} (h : BOk Au N Sg D z) (an : ∀ k < z.c, ∃ n ≤ z.t, (z.vw k).rt = rt2 o P (lv.take n))
    (tr : ∀ n, tree2C o (zero o) DomainTagNumber.nd P.dH P.dI (lv.take n) ⊆ D) (f : Flr o P D g z) {k s y R} (hk : k < z.c) (nz : R ≠ zero o) (c1 : (DomainTagNumber.fl, [s, R]) ∈ D)
    (c2 : (DomainTagNumber.r, [o.H DomainTagNumber.fl [s, R], y]) ∈ D) (e : (z.vw k).rho = o.H DomainTagNumber.r [o.H DomainTagNumber.fl [s, R], y]) : ∃ h ≤ z.t, R = rtOf o P lv h := by
  obtain ⟨j, lj, cl, k1, k2⟩ := h.clears c hk; obtain ⟨r, l, ok, k3⟩ := f j lj; obtain ⟨n, ln, rt⟩ := an j lj
  simp only [Par.ok, flr, c.ok.on, cl, all_cons, all_nil, Chk.ok, vand, Bool.false_or, Bool.not_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, climb_val] at ok
  simp only [flrC, cons_subset, append_subset] at k3
  have X := (c.two k3.1 c1 (ok.1.symm.trans (c.two k1 c2 (k2.symm.trans e)).1)).2
  have t1 := (append_subset.1 (tr n)).2
  simp only [FRow.X, vsel, climb_val, rt2, AppendTrees.root2] at X rt; rw [← l] at rt t1
  have on : r.on = true := (Bool.eq_false_or_eq_true _).resolve_right fun q => nz (by rw [q] at X; exact X.symm)
  obtain ⟨m, G⟩ := c.nc.lftG k3.2.1 g t1 ((ok.2.resolve_left (by simp [on])).symm.trans rt)
  rw [on] at X; rw [← map_take, take_take, l] at G
  exact ⟨min m n, by omega, X.symm.trans G⟩
omit I in
theorem bind_floor {ex g} (H : F.OkY Sg D lv vs ZB.flatten M ex) (L : Lay ZB) (f : ∀ z ∈ ZB.flatten, Flr o (F.at' z.t) D g z) {t i b au q e R} (a : At (chOf ZB) t i b)
    (r : DRun o D au q) (hd : q.hd = b.toHd) (n : q.cells.length = b.As.length) (p : opnF o e q R = true) (k : opnFC o e q R ⊆ D) : ∃ h ≤ t, R = rtOf o P lv h := by
  replace a := L.at a; obtain ⟨z, a, rfl, rfl⟩ := a; obtain ⟨h, an⟩ := H.body z a.mem
  simp only [opnF, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, all_eq_true] at p
  have pos : 0 < q.cells.length := n ▸ (h.cells (cx c _)).1
  obtain ⟨_, d, _, dl⟩ := r.dev (cx (F := F) c z.t)
  obtain ⟨l, la, lc, lr⟩ := dl 0 _ (getElem?_eq_getElem pos)
  obtain ⟨lt, b⟩ := rho_plan (cx c _) h d.hd (congrArg _ hd) la lc
  have m := getElem_mem (show 0 < (q.cells.zip e).length by simp; omega)
  have k := fun x y => k (mem_flatMap.2 ⟨_, (of_mem_zip m).2, (y : x ∈ _)⟩)
  exact floor_lit (cx c _) h (fun k l => let ⟨n, u, _, _, v, _⟩ := an k l; ⟨n, u, v⟩) H.tree (f z a.mem) lt p.1.1 (k _ (.head _)) (k _ (.tail _ (.head _)))
    (b.trans (lr.trans (Eq.trans (by simp) (p.2 _ m))))
/-- the base property from the floor rule and IX -/
theorem IX.baseF {off g} (on : ∀ i, off i = false) (f : ∀ z ∈ ZB.flatten, Flr o (F.at' z.t) D g z) : Base o (bsF o P off u) D (bcF o) (chOf ZB) (rtOf o P lv) :=
  ⟨fun a r hd _ n p k => bind_floor c I.ok.toOkY I.lay f a r hd n p k, fun e k => I.climb c on e k⟩
/-- the base property from the pin rule and IX -/
theorem IX.baseP {off back} (on : ∀ i, off i = false) (f : ∀ z ∈ ZB.flatten, Pin o P D back lv z) : Base o (bsP o P off u) D (bcP o P) (chOf ZB) (rtOf o P lv) := by
  refine ⟨fun a _ hd _ _ p k => ?_, fun e k => I.climb c on e k⟩
  replace a := I.lay.at a; obtain ⟨z, a, rfl, rfl⟩ := a
  simp only [bsP, opnP, hd, Bool.and_eq_true, beq_iff_eq] at p
  have k1 := k (.head _)
  rcases f z a.mem with g | ⟨t, ne, g⟩ | ⟨e', j, _, _, le, g, k'⟩
  · exact (c.nc.ne k1 (p.2.symm.trans g)).elim
  · exact (ne (c.tag g ⟨_, k1, p.2⟩)).elim
  · have := (c.nc.args k1 (k' (.head _)) (p.2.symm.trans g)).2
    simp only [cons.injEq, and_true] at this
    exact ⟨_, le, (c.anc (k (.tail _ (.head _))) (k' (.tail _ (.head _))) this.2.2).2.1⟩
end SeedWalletLaws
end LedgerRules.Safe
#print axioms LedgerRules.Safe.SeedWalletLaws.IX.baseF
#print axioms LedgerRules.Safe.SeedWalletLaws.IX.baseP
