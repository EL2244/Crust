import SeedRecovery.NodeLink
import TxidTree.TypedPathLink
/-! The txid tree with floor rows (Flr). Facts by the shadow; Base with the straight climb. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
/-- a climb on the txid tree: two groups of first words under R_0 of one wtxid, its other fields, the member, rt -/
structure ClT (W : Type) where
  (c1 c2 : List W × Path W Bool)
  (ef chg sd m r1 : W)
  (p2 p3 : Path W Bool)
def ClT.rt (c : List W × Path W Bool) : W := (val o).climb DomainTagNumber.wt (o.H DomainTagNumber.wc c.1) c.2
def ClT.wIn (y : ClT W) : List W := [y.ef, y.chg, y.sd, y.m, ClT.rt o y.c1, y.r1]
def ClT.mem (y : ClT W) : W := (val o).climb DomainTagNumber.wb (o.H DomainTagNumber.wtx (y.wIn o)) y.p2
/-- groups are padded with 0, so 0 is refused -/
def showsT (dB : Nat) (y : ClT W) (R a b : W) : Option Nat :=
  if a != zero o && b != zero o && y.c1.1.contains a && y.c2.1.contains b && ClT.rt o y.c2 == ClT.rt o y.c1 && y.p3.length == dB + P.dH &&
    (val o).climb DomainTagNumber.nd (y.mem o) y.p3 == R then some (ofBits ((y.p3.drop dB).map (·.1))) else none
def clTC (y : ClT W) : List (Call W) := [y.c1, y.c2].flatMap (fun c => (DomainTagNumber.wc, c.1) :: climbCalls o DomainTagNumber.wt (o.H DomainTagNumber.wc c.1) c.2) ++
  (DomainTagNumber.wtx, y.wIn o) :: (climbCalls o DomainTagNumber.wb (o.H DomainTagNumber.wtx (y.wIn o)) y.p2 ++ climbCalls o DomainTagNumber.nd (y.mem o) y.p3)
def bsT (dB : Nat) : Bs W (List (W × W)) (ClT W) := ⟨opnF o, showsT o P dB⟩
def bcT : BC W (List (W × W)) (ClT W) := ⟨opnFC o, clTC o⟩
def rtT (dB : Nat) (bs : List (List (TxidNoteTree.Mem W))) (h : Nat) : W := TxidNoteTree.rtB o P dB P.dH (bs.take h)
variable {o P}
theorem pairs_cut (z : W) : ∀ n (xs : List W), AppendTrees.pairs z xs = AppendTrees.pairs z (xs.take (2 * n)) ++ AppendTrees.pairs z (xs.drop (2 * n))
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => by simp [Nat.mul_add, AppendTrees.pairs]
  | n + 1, _ :: _ :: r => by simp only [Nat.mul_add, take_succ_cons, drop_succ_cons, AppendTrees.pairs, cons_append, ← pairs_cut z n r]
theorem rootIn_up (t) : ∀ d (xs : List W), xs.length ≤ 2 ^ (d + 1) → (∀ p ∈ AppendTrees.pairs (zero o) xs, [p.1, p.2] ∈ rootIn o t (d + 1) xs) ∧
    rootIn o t d (AppendTrees.up (nd o t) (zero o) xs) ⊆ rootIn o t (d + 1) xs
  | d, [], _ => by cases d <;> simp [AppendTrees.pairs, AppendTrees.up, rootIn]
  | 0, [_], _ => by simp [AppendTrees.pairs, rootIn, root]
  | 0, [_, _], _ => by simp [AppendTrees.pairs, rootIn, root]
  | d + 1, x :: l, h => by
    obtain ⟨a1, a2⟩ := rootIn_up t d ((x :: l).take (2 ^ (d + 1))) (by simp; omega)
    obtain ⟨b1, b2⟩ := rootIn_up t d ((x :: l).drop (2 ^ (d + 1))) (by rw [length_drop]; omega)
    have pw : 2 ^ (d + 1) = 2 * 2 ^ d := by omega
    refine ⟨fun p m => ?_, ?_⟩
    · rw [pairs_cut _ (2 ^ d), ← pw] at m
      exact (mem_append.1 m).elim (fun m => mem_append_left _ (.tail _ (a1 p m))) fun m => mem_append_right _ (b1 p m)
    · obtain ⟨y, r, e⟩ : ∃ y r, AppendTrees.up (nd o t) (zero o) (x :: l) = y :: r := by cases l <;> exact ⟨_, _, rfl⟩
      rw [e, rootIn, ← e, ← AppendTrees.up_take, ← AppendTrees.up_drop, ← pw]
      refine append_subset.2 ⟨cons_subset.2 ⟨?_, fun _ m => mem_append_left _ (.tail _ (a2 m))⟩, fun _ m => mem_append_right _ (b2 m)⟩
      rw [rootIn]; simp only [root_eq, AppendTrees.root_up]; exact .head _
theorem treeC_rootIn (t) : ∀ d (xs : List W), xs.length ≤ 2 ^ d → treeC o (zero o) t d xs ⊆ (rootIn o t d xs).map (t, ·)
  | 0, _, _ => nil_subset _
  | d + 1, xs, h => by
    obtain ⟨a, b⟩ := rootIn_up (o := o) t d xs h
    rw [treeC, AppendTrees.tcalls, ndC, map_append]
    exact append_subset.2 ⟨fun _ m => let ⟨p, q, e⟩ := mem_map.1 m; e ▸ mem_map_of_mem (a p q), (treeC_rootIn t d _ (by simp; omega)).trans (map_subset _ b)⟩
variable {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {dB : Nat} {bs vs} {ZB : List (List (WB W))} {M : List (Nat × Mk W)}
variable (F Sg D dB bs vs ZB M) in
/-- a valid chain on the txid tree: OkT without the sparse root, by blocks, with the node's expiry and age tests -/
structure TX : Prop where
  ok : OkT F Sg D false dB bs vs ZB.flatten M
  lay : Lay ZB
  till : ∀ z ∈ ZB.flatten, z.b.till = 0 ∨ z.t ≤ z.b.till.toNat
  age : ∀ z ∈ ZB.flatten, z.t / P.E ≤ z.b.x.toNat + 1
variable (c : Cx o P D) (I : TX F Sg D dB bs vs ZB M)
include c I
theorem TX.facts : Facts o P Hs D Sg (F.N 0).nfC (chOf ZB) (insOfZ F ZB) := by
  obtain ⟨R, G, h⟩ := I.ok.shadow c.nc
  have Y : F.OkY Sg D _ vs _ M fun _ => [] := { h with
    leaf := fun i l e y m => (h.leaf i l e y m).imp_right .inl, extra := nofun, till := forall_mem_map.2 I.till, age := forall_mem_map.2 I.age }
  rw [map_flatten] at Y
  have := LedgerRules.Safe.SeedWalletLaws.facts c Y fun t l e z m => by
    rw [getElem?_map, Option.map_eq_some_iff] at e; obtain ⟨l, e, rfl⟩ := e; obtain ⟨z, m', rfl⟩ := mem_map.1 m; exact I.lay t l e z m'
  have e1 : chOf (ZB.map (map fun z => sh (R z) (G z) z)) = chOf ZB := by simp only [chOf, map_map]; congr 1; funext l; simp only [Function.comp, map_map]; rfl
  have e2 : insOfZ F (ZB.map (map fun z => sh (R z) (G z) z)) = insOfZ F ZB := by
    funext t i; simp only [insOfZ, getD_eq_getElem?_getD, getElem?_map]
    cases ZB[t]? with
    | none => rfl
    | some l => simp only [Option.map_some, Option.getD_some, getElem?_map, Option.map_map, Function.comp_def, Fam.mv, mv_sh]; rfl
  rwa [e1, e2] at this
omit I in
theorem side_has {l : List W} (k : TxidNoteTree.sideCalls o l ⊆ D) {x : List W × Path W Bool} (k1 : (DomainTagNumber.wc, x.1) ∈ D) (k2 : climbCalls o DomainTagNumber.wt (o.H DomainTagNumber.wc x.1) x.2 ⊆ D)
    (e : TxidNoteTree.side o l = ClT.rt o x) {a} (m : a ∈ x.1) (nz : a ≠ zero o) : a ∈ l := by
  obtain ⟨u, mu, eu⟩ := mem_map.1 (TxidNoteTree.typed c.nc ⟨_, _, k1, by decide, rfl⟩ (fun x j => k (mem_append_right _ j)) (TxidNoteTree.side_ty k) (by
    have := TxidNoteTree.climb_Cl .here k2; rwa [← ClT.rt, ← e] at this))
  rw [← (c.nc.args (k (mem_append_left _ (mem_map_of_mem mu))) k1 eu).2] at m
  obtain ⟨v, mv, rfl⟩ := mem_map.1 mu
  exact (mem_append.1 m).elim (TxidNoteTree.chunks_mem mv) fun j => (nz (eq_of_mem_replicate j)).elim
theorem TX.climb {g h x y t} (e : showsT o P dB g (rtT o P dB bs h) x y = some t) (k : clTC o g ⊆ D) :
    t < h ∧ ∃ i b, At (chOf ZB) t i b ∧ x ∈ fsts b ∧ y ∈ fsts b := by
  simp only [showsT, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, contains_iff_mem, Option.some.injEq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, m1⟩, m2⟩, r⟩, l⟩, e⟩, rfl⟩ := e
  simp only [clTC, flatMap_cons, flatMap_nil, append_subset, cons_subset] at k
  obtain ⟨⟨⟨k1, k2⟩, ⟨k3, k4⟩, _⟩, cw, c2, c3⟩ := k
  have N : TxidNoteTree.nodeCalls o P dB P.dH (bs.take h) ⊆ D := I.ok.node h
  have j2 := TxidNoteTree.climb_Cl .here c2
  have nz := j2.nz c.nc (c.nc.ne cw)
  rw [← take_append_drop dB g.p3] at c3 e; rw [climb_app] at e
  simp only [climbCalls, calls_append, tag, map_append, append_subset, ← climb_eq] at c3
  simp only [TxidNoteTree.nodeCalls, append_subset] at N
  obtain ⟨b, q, e⟩ := TxidNoteTree.leaf_at c.nc (k := P.dH) (by simp [l]) c3.2 N.1 e ((TxidNoteTree.climb_Cl .here c3.1).nz c.nc nz)
  have cb : TxidNoteTree.blkCalls o P dB b ⊆ D := fun x k => N.2 (mem_flatMap.2 ⟨b, mem_of_getElem? q, k⟩)
  obtain ⟨w, s, e2⟩ := TxidNoteTree.leaf_at c.nc (k := dB) (by simp [l]) c3.1 (fun x k => cb (mem_append_left _ k)) e nz
  have m := mem_of_getElem? s
  have cy : w.calls o P ⊆ D := fun x k => cb (mem_append_right _ (mem_flatMap.2 ⟨w, m, k⟩))
  have mw := TxidNoteTree.typed c.nc ⟨_, _, cw, by decide, rfl⟩ (fun x k => cy (mem_append_left _ k)) (TxidNoteTree.ids_c cy) (by rwa [← ClT.mem, e2] at j2)
  rw [getElem?_take, Option.ite_none_right_eq_some] at q
  have mm := I.ok.mem _ b q.2 w m
  cases w <;> obtain ⟨u, mu, eu⟩ := mem_map.1 mw
  · obtain ⟨k0, s1, _⟩ := TxidNoteTree.body_c cy mu
    have z := (c.nc.args k0 cw eu).2; simp only [TxidNoteTree.wIn, ClT.wIn, cons.injEq] at z
    obtain ⟨v, mv, t, rfl⟩ := mm u mu; obtain ⟨i, a⟩ := I.lay.atZ mv
    exact ⟨q.1, i, _, t ▸ a.at, side_has c s1 k1 k2 z.2.2.2.2.1 m1 n1, side_has c s1 k3 k4 (z.2.2.2.2.1.trans r.symm) m2 n2⟩
  · exact absurd (c.nc.args (cy (mem_append_right _ (mem_map_of_mem mu))) cw eu).1 (by decide)
/-- Base on the txid tree: the floor rows read the root of that tree -/
theorem TX.base {g} (f : ∀ z ∈ ZB.flatten, Flr o (F.at' z.t) D g z) : Base o (bsT o P dB) D (bcT o) (chOf ZB) (rtT o P dB bs) := by
  refine ⟨fun {_ _ _ _ q e X} a r hd _ n p k => ?_, fun e k => I.climb c e k⟩
  replace a := I.lay.at a; obtain ⟨z, a, rfl, rfl⟩ := a
  obtain ⟨R, G, H⟩ := I.ok.shadow c.nc
  have h := (H.body _ (mem_map_of_mem a.mem)).1; have c' := cx (F := F) c z.t
  simp only [bsT, opnF, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, all_eq_true] at p
  have pos : 0 < q.cells.length := n ▸ (h.cells c').1
  obtain ⟨_, d, _, dl⟩ := r.dev c'
  obtain ⟨l, la, lc, lr⟩ := dl 0 _ (getElem?_eq_getElem pos)
  obtain ⟨lt, b⟩ := rho_plan c' h d.hd (congrArg _ hd) la lc
  have m := getElem_mem (show 0 < (q.cells.zip e).length by simp; omega)
  have k := fun x y => k (mem_flatMap.2 ⟨_, (of_mem_zip m).2, (y : x ∈ _)⟩)
  have e0 := b.trans (lr.trans (Eq.trans (by simp) (p.2 _ m)))
  obtain ⟨j, lj, cl, k1, k2⟩ := h.clears c' lt; obtain ⟨r, l, ok, k3⟩ := f z a.mem j lj
  obtain ⟨n, ln, _, _, rt, _⟩ := (I.ok.body z a.mem).2 j lj
  have cl : (z.vw j).clr (val o) (z.x o (F.at' z.t) j) = true := clr_rp.symm.trans cl
  simp only [Par.ok, flr, c'.ok.on, cl, all_cons, all_nil, Chk.ok, vand, Bool.false_or, Bool.not_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, climb_val] at ok
  simp only [flrC, cons_subset, append_subset] at k3
  have Y := (c.two k3.1 (k _ (.head _)) (ok.1.symm.trans (c.two k1 (k _ (.tail _ (.head _))) (k2.symm.trans e0)).1)).2
  have t1 := (treeC_rootIn DomainTagNumber.nd P.dH _ (by have := I.ok.len; simp; omega)).trans (append_subset.1 (show TxidNoteTree.nodeCalls o P dB P.dH (bs.take n) ⊆ D from I.ok.node n)).1
  have rt : (z.vw j).rt = AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dH _ := rt.trans (root_eq ..)
  have l : r.p.length + g = P.dH := l
  simp only [FRow.X, vsel, climb_val] at Y; rw [← l] at rt t1
  have on : r.on = true := (Bool.eq_false_or_eq_true _).resolve_right fun q => p.1.1 (by rw [q] at Y; exact Y.symm)
  obtain ⟨m, G⟩ := c.nc.lftG k3.2.1 g t1 ((ok.2.resolve_left (by simp [on])).symm.trans rt)
  rw [on] at Y; rw [← map_take, take_take, l] at G
  exact ⟨min m n, by omega, Y.symm.trans (G.trans (root_eq ..).symm)⟩
omit c I
def mkTB (o : Ops W) (P : Par) (dB : Nat) (wt : WT W) : List (TB W) → List (List (WB W)) | [] => [] | l :: r => mkTB o P dB wt r ++ [blkT o P dB wt l r.length]
theorem mkTB_eq {wt} {ch : List (TB W)} : (mkTB o P dB wt ch).flatten = mkT o P dB wt ch ∧ chOf (mkTB o P dB wt ch) = blocks ch ∧ (mkTB o P dB wt ch).length = ch.length ∧ Lay (mkTB o P dB wt ch) := by
  induction ch with
  | nil => exact ⟨rfl, rfl, rfl, nofun⟩
  | cons l r ih =>
    obtain ⟨a, b, c, d⟩ := ih
    refine ⟨by simp [mkTB, mkT, a], ?_, by simp [mkTB, c], fun t x e z m => ?_⟩
    · simp only [chOf, blocks] at b; simp only [chOf, blocks, mkTB, map_append, b, reverse_cons, map_cons, map_nil, blkT, map_map]; rfl
    · rw [mkTB, getElem?_append] at e; split at e
      · exact d t x e z m
      · have := (List.getElem?_eq_some_iff.1 e).1; cases mem_singleton.1 (mem_of_getElem? e); rw [blkT_t m]; simp at this; omega
/-- the end on the txid tree: from the node under any schedule, cell witnesses under that tree with floor rows -/
theorem endT (c : Cx o P D) {j1 j2 : Nat → Nat} {ch as s g} {wt : WT W} (h : ChainF F dB j2 ch as s) (cD : clearF F dB ch as ⊆ D)
    (w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let x := wt r.length y k; let t := r.length
      (cellOk o (F.at' t) (upH Hs (F.h t)) (F.Au t) dB (j1 t) (j2 t) y k x = true ∧ cellCT dB (F.N t).sc (lvOf o (bsOf o ch)) y k x ⊆ D ∧
        Sg (x.s.au, x.s.msg (val o) (F.at' t) (y.1.spub o (F.at' t) k))) ∧ FlrW o D (F.at' t) g (.v (y.1.vpub o (F.at' t) y.2.2 k)) (.v x.ls (x.v o P dB)))
    (fr : Fresh ch) (mi : ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) (nl : ∀ t h e r, ((F.at' t).vt.leaf (val o) h e r).1 = false) :
    ∃ ins, Facts o P Hs D Sg (F.N 0).nfC (blocks ch) ins ∧ Base o (bsT o P dB) D (bcT o) (blocks ch) (rtT o P dB (bsOf o ch)) := by
  obtain ⟨a, b, _, d⟩ := mkTB_eq (o := o) (P := P) (dB := dB) (wt := wt) (ch := ch)
  have key : ∀ z ∈ (mkTB o P dB wt ch).flatten, (z.b.till = 0 ∨ z.t ≤ z.b.till.toNat) ∧ z.t / P.E ≤ z.b.x.toNat + 1 ∧ Flr o (F.at' z.t) D g z := fun z m => by
    obtain ⟨l, r, e, q⟩ := mem_mkT (a ▸ m); obtain ⟨y, my, rfl⟩ := mem_map.1 q
    have b := ((h.blk e).2 y my).1
    have a1 : Hs.exp y.1.x.toNat + _ + 1 = (y.1.x.toNat + 2) * P.E := (F.N r.length).exp.2 y.1.x.toNat
    have a2 : r.length ≤ Hs.exp y.1.x.toNat := b.age
    exact ⟨b.expiry, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul P.E_pos).2 (by show r.length < (y.1.x.toNat + 2) * P.E; omega)), fun k lt => (w l r e y my k lt).2⟩
  have I : TX F Sg D dB _ _ _ _ := ⟨a ▸ linkF c h cD (fun l r e y m k lt => (w l r e y m k lt).1) fr.1 ⟨fr.2, mi⟩ nl, d, fun z m => (key z m).1, fun z m => (key z m).2.1⟩
  exact ⟨_, b ▸ I.facts c, b ▸ I.base c fun z m => (key z m).2.2⟩
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.endT
