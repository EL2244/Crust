import SeedRecovery.LeafTrueServer
/-! On the txid tree: an Index from any true-list test (proof or two servers: hypothesis Told), rows opened on the txid tree, an empty last block allowed; true views. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List Ver LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Fam Rdr
variable {W π : Type} [DecidableEq W] (o : Ops W) (P : Par) (X : Ver W) (Z : Bits W) (dB u : Nat)
/-- root, list, counts (bodies a member, by block), evidence; paths of the blocks that end the last unit and this one -/
structure FdT (W π : Type) where
  R : W
  list : List (Cut W)
  sz : List (List Nat)
  w : π
  (a b : W × Path W Bool)
def endsAt (n : Nat) (R R' : W) (a : W × Path W Bool) : Bool :=
  a.2.length == P.dH && pix a.2 + 1 == n && (val o).climb DomainTagNumber.nd a.1 a.2 == R && (val o).climb DomainTagNumber.nd a.1 (lft o a.2) == R'
/-- a.cell: the pairs, path of their first words; s: of their second words; a.p: wtxid to member; m: member to root -/
structure AnT (W : Type) where
  a : Ans W
  (s m : Path W Bool)
def AnT.wIn (y : AnT W) : List W := [(val o).n2 y.a.x y.a.fee, y.a.cmF, zero o, o.H DomainTagNumber.m (y.a.mIn o), ClT.rt o (y.a.cell.1.map (·.1), y.a.cell.2), ClT.rt o (y.a.cell.1.map (·.2), y.s)]
def AnT.mem (y : AnT W) : W := (val o).climb DomainTagNumber.wb (o.H DomainTagNumber.wtx (y.wIn o)) y.a.p
def AnT.opn (k : Nat) (f : FdT W π) (y : AnT W) : Option (Rw W) := let t := pix (y.m.drop dB)
  if y.m.length == dB + P.dH && (val o).climb DomainTagNumber.nd (y.mem o) y.m == f.R && k * u ≤ t && t < (k + 1) * u && pix y.s == pix y.a.cell.2 && y.a.tst o X
  then some (y.a.rw o X t (((f.sz.getD (t - k * u) []).take (pix (y.m.take dB))).sum + pix y.a.p)) else none
def treeR (pf : Nat → FdT W π → Bool) (vr : W) : Rdr W (Cut W) (FdT W π) (AnT W) where
  u
  root := (·.R)
  test k R f := pf k f && endsAt o P ((k + 1) * u) f.R f.R f.b && (R == zero o || endsAt o P (k * u) f.R R f.a)
  list f := mine X f.list
  opn := AnT.opn o P X dB u
  mt f ρ c := cutAt o X Z (f.list.map (·.fat)) c.lg.isSome ρ == c
  pd f := Cut.pd o X Z vr (f.list.map (·.fat))
  po f := Cut.po o X Z vr (f.list.map (·.fat))
  pn f := Cut.pn o X Z (f.list.map (·.fat))
def fdTC (f : FdT W π) : List (Call W) := climbC o DomainTagNumber.nd f.a.1 f.a.2 ++ climbC o DomainTagNumber.nd f.b.1 f.b.2
def anTC (y : AnT W) : List (Call W) := [(y.a.cell.1.map (·.1), y.a.cell.2), (y.a.cell.1.map (·.2), y.s)].flatMap (fun c => (DomainTagNumber.wc, c.1) :: climbC o DomainTagNumber.wt (o.H DomainTagNumber.wc c.1) c.2) ++
  (DomainTagNumber.wtx, y.wIn o) :: (climbC o DomainTagNumber.wb (o.H DomainTagNumber.wtx (y.wIn o)) y.a.p ++ climbCalls o DomainTagNumber.nd (y.mem o) y.m ++ hdrC o y.a)
def chT (bs : List (List (TxidNoteTree.Mem W))) : List (List (Body W)) := bs.map (·.flatMap (·.bodies))
/-- roots on the grid, and the last root, counted one block later -/
def rtE (bs : List (List (TxidNoteTree.Mem W))) (j : Nat) : W := rtT o P dB bs (if bs.length < j then j else j / u * u)
/-- the duty of pf on the chain bs (absent blocks read as empty): list and counts are those under the root -/
def Told (ok : FdT W π → Prop) (pf : Nat → FdT W π → Bool) (bs : List (List (TxidNoteTree.Mem W))) (fl : Nat → List Bool) (lg : Nat → Rw W → Bool) : Prop :=
  Long o X (chT bs) u lg ∧ ∀ k f, ok f → pf k f = true → f.R = rtT o P dB bs ((k + 1) * u) →
    TrueL o X Z (chT bs) u fl lg k f.list ∧ ∀ i < u, ∀ j, ((f.sz.getD i []).take j).sum = (((bs.getD (k * u + i) []).map (·.bodies.length)).take j).sum
variable {o P X Z dB u} {D : List (Call W)} {bs : List (List (TxidNoteTree.Mem W))}
theorem flat_at {α β} {f : α → List β} : ∀ {l : List α} {j : Nat} {x i y}, l[j]? = some x → (f x)[i]? = some y → (l.flatMap f)[((l.map fun x => (f x).length).take j).sum + i]? = some y
  | _ :: _, 0, _, _, _, a, b => by cases a; simp [getElem?_append_left (List.getElem?_eq_some_iff.1 b).1, b]
  | _ :: l, j + 1, _, _, _, a, b => by simpa [getElem?_append_right, Nat.add_assoc] using flat_at (l := l) a b
variable (c : Cx o P D)
include c
theorem ends_ok {m n R' a} (TT : Tree o P D dB (bs.take m)) (k : climbC o DomainTagNumber.nd a.1 a.2 ⊆ D) (h : endsAt o P n (rtT o P dB bs m) R' a = true) :
    n ≤ min m bs.length + 1 ∧ R' = rtT o P dB bs (min n m) := by
  simp only [endsAt, Bool.and_eq_true, beq_iff_eq, pix, ofBits_idx, climb_val, rtT, TxidNoteTree.rtB] at h
  obtain ⟨⟨⟨l, rfl⟩, e⟩, rfl⟩ := h
  have t := List.Subset.trans (treeC_rootIn DomainTagNumber.nd P.dH _ (by simpa using TT.len)) (append_subset.1 TT.calls).1
  replace e := e.trans (root_eq ..); rw [← l] at t e
  have ne : a.2 ≠ [] := ne_nil_of_length_pos (by have := c.ok.d; have := c.ok.lg; omega)
  obtain ⟨x, y⟩ := c.nc.lft0 a.2 k t e; have x := x ne
  have := y (take (AppendTrees.idx a.2 + 1) _) (fun _ => by rw [length_take]; omega) (length_take_le ..) fun j l => getD_take _ _ _ _ (by omega)
  rw [getD_take _ _ _ _ (Nat.lt_succ_self _), ← c.nc.climb k t rfl e, ← map_take, take_take, l] at this
  exact ⟨by simp at x; omega, this.trans (root_eq ..).symm⟩
theorem side_at {l : List W} (k : TxidNoteTree.sideCalls o l ⊆ D) {x p} (k1 : (DomainTagNumber.wc, x) ∈ D) (k2 : climbC o DomainTagNumber.wt (o.H DomainTagNumber.wc x) p ⊆ D) (e : TxidNoteTree.side o l = ClT.rt o (x, p)) {n} (h : l.length = 4 * n) :
    x = (l.drop (AppendTrees.idx p * 4)).take 4 := by
  have := (Cx.any c (s := DomainTagNumber.wc) (by decide) k2 (List.Subset.trans (treeC_rootIn _ _ _ (by have := @Nat.lt_log2_self (2 * ((TxidNoteTree.quads o l).map (o.H DomainTagNumber.wc)).length - 1); omega)) (append_subset.1 k).2)
    ⟨_, k1, rfl⟩ (forall_mem_map.2 fun q m => ⟨_, k (mem_append_left _ (mem_map_of_mem m)), rfl⟩) ((climb_val ..).symm.trans (e.symm.trans (root_eq ..)))).2
  rw [getElem?_map, Option.map_eq_some_iff] at this; obtain ⟨q, a, b⟩ := this
  rw [← (c.nc.args (k (mem_append_left _ (mem_map_of_mem (mem_of_getElem? a)))) k1 b).2]
  rw [TxidNoteTree.quads, getElem?_map, Option.map_eq_some_iff] at a; obtain ⟨_, a, rfl⟩ := a; obtain ⟨a, rfl⟩ := chunks_get.1 a
  rw [TxidNoteTree.padSplit, show 4 - _ = 0 by simp; omega]; simp
theorem mem_bind {bs'} (a : Tree o P D dB bs) (b : Tree o P D dB bs') (e : TxidNoteTree.rtB o P dB P.dH bs = TxidNoteTree.rtB o P dB P.dH bs') (i j) :
    ((bs.getD i []).getD j (.stamp [])).bodies = ((bs'.getD i []).getD j (.stamp [])).bodies := by
  have f : ∀ {bs}, Tree o P D dB bs → let l := bs.getD i []; TxidNoteTree.rc o dB (l.map (TxidNoteTree.Mem.word o P)) ⊆ D ∧ l.length ≤ 2 ^ dB ∧ ∀ j, let y := l.getD j (.stamp [])
      y.calls o P ⊆ D ∧ ∀ b ∈ y.bodies, mC o b.toHd ⊆ D ∧ b.short = true ∧ b.pairs.length = b.n.toNat := fun {bs} a => by
    have nil : (TxidNoteTree.Mem.stamp []).calls o P ⊆ D ∧ ∀ b ∈ (TxidNoteTree.Mem.stamp ([] : List (Body W))).bodies, mC o b.toHd ⊆ D ∧ b.short = true ∧ b.pairs.length = b.n.toNat :=
      ⟨by simp [TxidNoteTree.Mem.calls, TxidNoteTree.tc, TxidNoteTree.Mem.ids, TxidNoteTree.Mem.low, rootIn], nofun⟩
    rcases getD_or bs i [] with g | g
    · rw [g]; exact ⟨by cases dB <;> simp [TxidNoteTree.rc, rootIn], Nat.zero_le _, fun _ => nil⟩
    · have k := append_subset.1 (show TxidNoteTree.blkCalls o P dB _ ⊆ D from fun _ m => a.calls (mem_append_right _ (mem_flatMap.2 ⟨_, g, m⟩)))
      refine ⟨k.1, (a.blk _ g).1, fun j => ?_⟩
      rcases getD_or (bs.getD i []) j (.stamp []) with h | h
      · rw [h]; exact nil
      · exact ⟨fun _ m => k.2 (mem_flatMap.2 ⟨_, h, m⟩), (a.blk _ g).2 _ h⟩
  have e1 := same_at c (d := []) (by cases dB <;> rfl) (append_subset.1 a.calls).1 (append_subset.1 b.calls).1 a.len b.len e i
  obtain ⟨a1, a2, a3⟩ := f a; obtain ⟨b1, b2, b3⟩ := f b
  have e2 := TxidNoteTree.ids_inj c.nc (a3 j).1 (b3 j).1 (same_at c (d := .stamp []) rfl a1 b1 a2 b2 e1 j)
  have x := a3 j; have y := b3 j
  have mix : ∀ {l cs}, (TxidNoteTree.Mem.stamp l).calls o P ⊆ D → (TxidNoteTree.Mem.mints cs).calls o P ⊆ D → (TxidNoteTree.Mem.stamp l).ids o P = (TxidNoteTree.Mem.mints cs).ids o P → l = [] := fun x y e =>
    eq_nil_iff_forall_not_mem.2 fun b m => by
      obtain ⟨u, mu, q⟩ := mem_map.1 (show TxidNoteTree.wid o P b ∈ (TxidNoteTree.Mem.mints _).ids o P by rw [← e]; exact mem_map_of_mem m)
      exact absurd (c.nc.args (y (mem_append_right _ (mem_map_of_mem mu))) (TxidNoteTree.body_c x m).1 q).1 (by decide)
  generalize (bs.getD i []).getD j (.stamp []) = u at *; generalize (bs'.getD i []).getD j (.stamp []) = v at *
  cases u <;> cases v
  · exact minj (fun b m b' m' g => wid_bind (φ := fun h _ => h.n.toNat) c x.1 y.1 m m' (x.2 b m) (y.2 b' m') g) e2
  · exact mix x.1 y.1 e2
  · exact (mix y.1 x.1 e2.symm).symm
  · rfl
/-- Told follows if each feed that passes is the feed of SOME tree with that root (a sound proof, or one honest server); one version -/
theorem told_of {pf : Nat → FdT W π → Bool} {ok} (TT : ∀ m, Tree o P D dB (bs.take m)) (h : ∀ k f, ok f → pf k f = true → ∃ bs', Tree o P D dB (bs'.take ((k + 1) * u)) ∧
      f.R = rtT o P dB bs' ((k + 1) * u) ∧ f.list ~ (X.span o (chT bs') (k * u) ((k + 1) * u)).map (cutOf o X Z (chT bs') u k) ∧
      ∀ i < u, f.sz.getD i [] = (bs'.getD (k * u + i) []).map (·.bodies.length)) : Told o P X Z dB u ok pf bs (flOf o X (chT bs) u) (isLong o X (chT bs) u) := by
  classical
  refine ⟨long_ok fun _ _ => id, fun k f a b r => ?_⟩
  obtain ⟨bs', t, r', p, sz⟩ := h k f a b; have e := r'.symm.trans r
  have rw' : X.rows o ((chT bs').take ((k + 1) * u)) = X.rows o ((chT bs).take ((k + 1) * u)) := by
    refine zip_getD (fun _ => rfl) 0 fun i => ?_
    have := rtT_bind c t (TT _) e i
    simp only [chT, ← map_take, getD_eq_getElem?_getD, getElem?_map] at this ⊢
    revert this; cases (bs'.take ((k + 1) * u))[i]? <;> cases (bs.take ((k + 1) * u))[i]? <;> exact id
  have sp : ∀ a, X.span o (chT bs') a ((k + 1) * u) = X.span o (chT bs) a ((k + 1) * u) := fun a => by
    have := congrArg (filter (a ≤ ·.t)) rw'; simpa only [rows_take, filter_filter, Ver.span] using this
  have ce : cutOf o X Z (chT bs') u k = cutOf o X Z (chT bs) u k := by funext ρ; simp only [cutG, flOf, isLong, sp]
  rw [sp, ce] at p
  refine ⟨trueL_mix (m := []) (by rwa [append_nil]) nofun (by have := p.map (·.fat); rwa [map_map] at this), fun i l j => ?_⟩
  have m := mem_bind c t (TT _) e (k * u + i); have lt : k * u + i < (k + 1) * u := by rw [Nat.succ_mul]; omega
  rw [getD_take _ _ _ _ lt, getD_take _ _ _ _ lt] at m
  rw [sz i l, ← map_take, ← map_take, ← length_flatMap, ← length_flatMap, flat_getD (d := .stamp []) rfl fun n => ?_]
  by_cases g : n < j
  · rw [getD_take _ _ _ _ g, getD_take _ _ _ _ g, m]
  · simp only [getD_eq_getElem?_getD, getElem?_take, g, ite_false]
/-- Index on the txid tree -/
theorem tree_index {pf : Nat → FdT W π → Bool} {ok fl lg vr} (TT : ∀ m, Tree o P D dB (bs.take m)) (L : Z.Law o X) (C4 : X.C = 4) (u2 : 2 ≤ u) (G : Told o P X Z dB u ok pf bs fl lg) :
    (treeR o P X Z dB u pf vr).Index o X vr (chT bs) (rtE o P dB u bs) (cutG o X Z fl lg) (fun f => ok f ∧ fdTC o f ⊆ D) (fun _ a => anTC o a ⊆ D) := by
  refine ⟨fun _ => rfl, fun k R f h cf t r => ?_⟩
  simp only [treeR, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, rtE] at t r
  obtain ⟨ca, cb⟩ := append_subset.1 cf.2
  obtain ⟨b1, b2⟩ := ends_ok c (TT _) cb (r ▸ t.1.2); replace b2 := r.trans b2
  have s := Nat.succ_mul k u; rw [Nat.succ_eq_add_one] at s
  have le : (k + 1) * u ≤ (if bs.length < h then h else h / u * u) ∧ (k + 1) * u ≤ h := by
    split at b1 <;> simp only [*, ite_true, ite_false]; · omega
    have := Nat.mul_le_mul_right u (show k + 1 ≤ h / u from Nat.lt_of_mul_lt_mul_right (a := u) (by omega)); have := Nat.div_mul_le_self h u; omega
  rw [Nat.min_eq_left le.1] at b2
  obtain ⟨p, sz⟩ := G.2 k f cf.1 t.1.1 b2
  refine ⟨le.2, t.2.elim (fun z => ⟨0, z.trans (by simp [rtE, rtT, TxidNoteTree.rtB, root_eq])⟩) fun e => ⟨k * u, ?_⟩, p.1, fun y ρ kk q => ?_, fun ρ a => (p.tests (vr := vr) L G.1 ρ a).1,
    fun ρ a => (p.tests L G.1 ρ a).2⟩
  · rw [b2] at e; rw [(ends_ok c (TT _) ca e).2, Nat.min_eq_left (by omega), rtE, Nat.mul_div_cancel _ (by omega), ite_self]
  simp only [treeR, AnT.opn, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq, b2] at q
  obtain ⟨⟨⟨⟨⟨⟨l, e⟩, l1⟩, l2⟩, ix⟩, ts⟩, rfl⟩ := q
  simp only [anTC, flatMap_cons, flatMap_nil, append_subset, cons_subset] at kk
  obtain ⟨⟨⟨k1, k2⟩, ⟨k3, k4⟩, _⟩, cw, ⟨c2, c3⟩, c4⟩ := kk
  have N := (TT ((k + 1) * u)).calls
  have j2 := TxidNoteTree.climb_Cl .here (show climbCalls o _ _ _ ⊆ D from c2)
  have nz := j2.nz c.nc (c.nc.ne cw)
  rw [← take_append_drop dB y.m] at c3 e; rw [climb_app] at e
  simp only [climbCalls, calls_append, ChainCircuits.tag, map_append, append_subset, ← climb_eq] at c3
  simp only [TxidNoteTree.nodeCalls, append_subset] at N
  obtain ⟨b, q, e⟩ := TxidNoteTree.leaf_at c.nc (k := P.dH) (by simp [l]) c3.2 N.1 e ((TxidNoteTree.climb_Cl .here c3.1).nz c.nc nz)
  have cb : TxidNoteTree.blkCalls o P dB b ⊆ D := fun x k => N.2 (mem_flatMap.2 ⟨b, mem_of_getElem? q, k⟩)
  obtain ⟨w, s, e2⟩ := TxidNoteTree.leaf_at c.nc (k := dB) (by simp [l]) c3.1 (fun x k => cb (mem_append_left _ k)) e nz
  have m := mem_of_getElem? s
  have cy : w.calls o P ⊆ D := fun x k => cb (mem_append_right _ (mem_flatMap.2 ⟨w, m, k⟩))
  have wf := ((TT _).blk b (mem_of_getElem? q)).2 w m
  rw [getElem?_take_of_lt l2] at q
  cases w with
  | mints =>
    obtain ⟨_, mu, eu⟩ := mem_map.1 (TxidNoteTree.typed c.nc ⟨_, _, cw, by decide, rfl⟩ (fun x k => cy (mem_append_left _ k)) (TxidNoteTree.ids_c cy) (by rwa [← AnT.mem, e2] at j2))
    exact absurd (c.nc.args (cy (mem_append_right _ (mem_map_of_mem mu))) cw eu).1 (by decide)
  | stamp v =>
    have := (Cx.any c (s := DomainTagNumber.wtx) (by decide) c2 (List.Subset.trans (treeC_rootIn _ _ _ (by have := @Nat.lt_log2_self (2 * ((TxidNoteTree.Mem.stamp v).ids o P).length - 1); omega)) (append_subset.1 cy).1)
      ⟨_, cw, rfl⟩ (forall_mem_map.2 fun q m => ⟨_, (TxidNoteTree.body_c cy m).1, rfl⟩) ((climb_val ..).symm.trans (e2.trans (root_eq ..)))).2
    rw [TxidNoteTree.Mem.ids, getElem?_map, Option.map_eq_some_iff] at this; obtain ⟨z, a, eu⟩ := this
    obtain ⟨k0, s1, s2⟩ := TxidNoteTree.body_c cy (mem_of_getElem? a); obtain ⟨w1, w2, w3⟩ := wf z (mem_of_getElem? a)
    have g := (c.nc.args k0 cw eu).2; simp only [TxidNoteTree.wIn, AnT.wIn, cons.injEq, and_true] at g
    refine Ver.mem_rows.2 ⟨z, ⟨_, by rw [chT, getElem?_map]; erw [q]; rfl, ?_⟩, pieces (y := (z, zero o)) c w1 w2 w3 c4 g.1.symm g.2.1.symm g.2.2.2.1.symm (fun n => ?_) ts⟩
    · simp only [Ans.rw]; rw [sz _ (by omega), Nat.add_sub_cancel' l1, getD_eq_getElem?_getD, q]; exact flat_at s (by rwa [pix, ofBits_idx])
    · rw [C4] at n ⊢; simp only [pix, ofBits_idx] at ix
      have f1 := side_at c s1 k1 k2 g.2.2.2.2.1 (by rw [length_map]; exact n); have f2 := side_at c s2 k3 k4 g.2.2.2.2.2 (by rw [length_map]; exact n)
      rw [ix] at f2; rw [← map_drop, ← map_take] at f1 f2
      rw [← zip_unzip y.a.cell.1, ← zip_unzip (take 4 _), unzip_fst, unzip_fst, unzip_snd, unzip_snd, f1, f2]
omit c in
theorem at_flat {α β} {f : α → List β} : ∀ {l : List α} {n y}, (l.flatMap f)[n]? = some y → ∃ j x i, l[j]? = some x ∧ (f x)[i]? = some y ∧ n = ((l.map fun x => (f x).length).take j).sum + i
  | x :: l, n, y, h => by
    rw [flatMap_cons, getElem?_append] at h; split at h
    · exact ⟨0, x, n, rfl, h, by simp⟩
    · obtain ⟨j, z, i, a, b, e⟩ := at_flat h; exact ⟨j + 1, z, i, a, b, by simp only [map_cons, take_succ_cons, sum_cons]; omega⟩
omit c in
/-- true paths pass, whether the last block is empty or not -/
theorem ends_live {m n} (a : 0 < n) (b : n ≤ m) (d : m ≤ bs.length) (e : m ≤ 2 ^ P.dH) : ∃ x, endsAt o P n (rtT o P dB bs m) (rtT o P dB bs n) x = true := by
  generalize er : (bs.take m).map (TxidNoteTree.blkR o P dB) = rs
  have lr : rs.length = m := by rw [← er]; simp; omega
  have q : ∀ j < n, (rs.take n).getD j (zero o) = rs.getD j (zero o) := fun j l => by simp [l]
  refine ⟨(rs.getD (n - 1) (zero o), LedgerRules.AppendTrees.path (Safe.nd o DomainTagNumber.nd) (zero o) P.dH rs (n - 1)), ?_⟩
  simp only [endsAt, Bool.and_eq_true, beq_iff_eq, pix, ofBits_idx, climb_val, AppendTrees.path_length, true_and]
  refine ⟨⟨by rw [AppendTrees.idx_path _ _ _ _ _ (by omega)]; omega, by rw [AppendTrees.climb_path _ _ _ _ _ (by omega) (by omega), ← er]; exact (root_eq ..).symm⟩, ?_⟩
  rw [lft_path _ rs (rs.take n) _ (by omega) (by simp; omega) fun j l => q j (by omega), ← q _ (by omega), AppendTrees.climb_path _ _ _ _ _ (by simp; omega) (by omega),
    ← er, ← map_take, take_take, Nat.min_eq_left b]; exact (root_eq ..).symm
/-- each row of the unit has an answer that opens to it under a true feed -/
theorem row_live {k ρ} {f : FdT W π} (TT : Tree o P D dB (bs.take ((k + 1) * u))) (C4 : X.C = 4) (r : f.R = rtT o P dB bs ((k + 1) * u))
    (sz : ∀ i < u, f.sz.getD i [] = (bs.getD (k * u + i) []).map (·.bodies.length)) (m : ρ ∈ X.span o (chT bs) (k * u) ((k + 1) * u)) : ∃ y, AnT.opn o P X dB u k f y = some ρ := by
  simp only [Ver.span, mem_filter, Bool.and_eq_true, decide_eq_true_eq] at m
  obtain ⟨m, l1, l2⟩ := m; obtain ⟨z, ⟨_, a, b⟩, p⟩ := Ver.mem_rows.1 m
  rw [chT, getElem?_map, Option.map_eq_some_iff] at a; obtain ⟨B, a, rfl⟩ := a
  obtain ⟨j, w, i, ej, ei, en⟩ := at_flat b
  have a' : (bs.take ((k + 1) * u))[ρ.t]? = some B := by rwa [getElem?_take_of_lt l2]
  obtain ⟨cap, wf⟩ := TT.blk B (mem_of_getElem? a'); obtain ⟨_, w2, w3⟩ := wf w (mem_of_getElem? ej) z (mem_of_getElem? ei)
  obtain ⟨⟨n, tl⟩, sh, lt, e⟩ := mem_rowsB p
  cases w with | mints => cases ei | stamp v =>
  have g := opn_ansB (o := o) (X := X) (u := 1) (Q := { P with C := 4 }) c.ok.on C4.symm (B := ⟨[(z, zero o)], [], 0⟩) (i := 0) (k := ρ.t) (kb := 0) (ρ := X.row o (ρ.t * 1 + 0) 0 z ρ.r)
    (f := ⟨zero o, [], zero o, [_], [], zero o, []⟩) rfl (by simp) rfl w2 w3 (by rw [rowsB, ite_eq_left (by simp [n, tl, sh])]; exact mem_map_of_mem (mem_range.2 lt))
  simp only [Ans.opn, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq] at g
  have a3 := (tp_ok (o := o) (t := DomainTagNumber.ta) (x := z.As.getD ρ.r (zero o)) (show z.As[ρ.r]? = _ by simp [lt])).2
  have sd : ∀ φ : W × W → W, let s := tp o DomainTagNumber.wt ((TxidNoteTree.quads o (z.pairs.map φ)).map (o.H DomainTagNumber.wc)) ρ.r
      pix s = ρ.r ∧ ClT.rt o (((z.pairs.drop (ρ.r * 4)).take 4).map φ, s) = TxidNoteTree.side o (z.pairs.map φ) := fun φ => (tp_ok (by
    rw [C4] at n; rw [getElem?_map, TxidNoteTree.quads, getElem?_map, chunks_get.2 ⟨by simp; omega, rfl⟩, Option.map_some, TxidNoteTree.padSplit, show 4 - _ = 0 by simp; omega]; simp)).2
  obtain ⟨_, p2, p3⟩ := tp_ok (o := o) (t := DomainTagNumber.wb) (show ((TxidNoteTree.Mem.stamp v).ids o P)[i]? = some (TxidNoteTree.wid o P z) by rw [TxidNoteTree.Mem.ids, getElem?_map]; erw [ei]; rfl)
  obtain ⟨a1, a2, a4⟩ := HeaderBytes.root_path o DomainTagNumber.nd dB (B.map (TxidNoteTree.Mem.word o P)) j (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 ej).1 cap) (by rw [getElem?_map, ej]; rfl)
  obtain ⟨b1, b2, b3⟩ := HeaderBytes.root_path o DomainTagNumber.nd P.dH ((bs.take ((k + 1) * u)).map (TxidNoteTree.blkR o P dB)) ρ.t (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 a').1 TT.len) (by rw [getElem?_map, a']; rfl)
  obtain ⟨⟨_, g1⟩, g2⟩ := g
  generalize ea : ansB o X { P with C := 4 } 0 ⟨[(z, zero o)], [], 0⟩ 0 (z, zero o) (X.row o (ρ.t * 1 + 0) 0 z ρ.r).r = x at g1 g2
  have pa : pix x.pa = ρ.r := congrArg Rw.r g2
  refine ⟨⟨{ x with cell := (x.cell.1, tp o DomainTagNumber.wt ((TxidNoteTree.quads o (z.pairs.map (·.1))).map (o.H DomainTagNumber.wc)) ρ.r), p := tp o DomainTagNumber.wb ((TxidNoteTree.Mem.stamp v).ids o P) i },
    tp o DomainTagNumber.wt ((TxidNoteTree.quads o (z.pairs.map (·.2))).map (o.H DomainTagNumber.wc)) ρ.r, pathOf o DomainTagNumber.nd dB (B.map (TxidNoteTree.Mem.word o P)) j ++ pathOf o DomainTagNumber.nd P.dH ((bs.take ((k + 1) * u)).map (TxidNoteTree.blkR o P dB)) ρ.t⟩, ?_⟩
  simp only [AnT.opn, drop_left' a1, take_left' a1, a2, b2, p2, (sd _).1]
  rw [ite_eq_left, sz _ (by rw [Nat.succ_mul] at l2; omega), Nat.add_sub_cancel' l1, getD_eq_getElem?_getD, a, Option.getD_some, ← en]
  · exact congrArg some ((congrArg (fun y : Rw W => { y with t := ρ.t, i := ρ.i }) g2).trans e.symm)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, length_append, a1, b1, l1, l2, true_and, and_true]
  refine ⟨?_, ?_⟩
  · rw [climb_app, r, AnT.mem, show AnT.wIn o _ = TxidNoteTree.wIn o P z by
      subst ea; simp only [AnT.wIn, TxidNoteTree.wIn, Ans.mIn, ansB, row, a3.2, (sd _).2, Hd.m, uN_on c.ok.on, u_on c.ok.on]]
    exact (congrArg ((val o).climb DomainTagNumber.nd · _) ((congrArg ((val o).climb DomainTagNumber.nd · _) p3).trans a4)).trans b3
  · simp only [Ans.tst, Bool.and_eq_true, beq_iff_eq] at g1 ⊢
    exact ⟨⟨⟨⟨⟨⟨g1.1.1.1.1.1.1, (sd _).1.trans pa.symm⟩, g1.1.1.1.1.2⟩, g1.1.1.1.2⟩, g1.1.1.2⟩, g1.1.2⟩, g1.2⟩
variable {pf : Nat → FdT W π → Bool} {ok : FdT W π → Prop} {au vr : W} {Hs : Hist} (TT : ∀ m, Tree o P D dB (bs.take m)) (L : Z.Law o X) (C4 : X.C = 4) (u2 : 2 ≤ u)
  (G : ∀ h, ∃ fl lg, Told o P X Z dB u ok pf (bs.take h) fl lg)
include TT L C4 u2 G
/-- On the txid tree: a kept root that is rt_h of the chain was kept for at most h + 1 blocks, and the cache holds Rec below h -/
theorem cache_true_tree {k0 R0 s k h b} (b0 : (treeR o P X Z dB u pf vr).Born (fun f => ok f ∧ fdTC o f ⊆ D) k0 R0) (q : X.Rec o P Hs au vr ((chT bs).take (k0 * u)) = [])
    (r : (treeR o P X Z dB u pf vr).Reach o P Hs X au vr (fun f => ok f ∧ fdTC o f ⊆ D) (fun _ a => anTC o a ⊆ D) k0 R0 s) (m : (k, rtT o P dB bs h) ∈ (s.k, s.R) :: s.old)
    (l : b ≤ k * u) : k * u ≤ h + 1 ∧ cutTo b s.log = X.Rec o P Hs au vr ((chT bs).take (min b h)) := by
  obtain ⟨fl, lg, g⟩ := G h
  have J := tree_index (vr := vr) c (fun m => take_take ▸ TT (min m h)) L C4 u2 g
  have e : chT (bs.take h) = (chT bs).take h := map_take
  have := true_or_stays (h := h + 1) J (b0.on J) (by
    rw [e, take_take, Nat.min_comm, ← take_take]; exact prefix_nil.1 (q ▸ (Rec_prefix h).1)) r m (by rw [rtE, ite_eq_left (by simp), rtT, rtT, take_take, Nat.min_eq_right (by omega)]) l
  rwa [e, take_take] at this
/-- True views on the txid tree: the view is Rec(C[..b]) and the plan lies at b or above, or block b - 1 was read empty and both hold of b - 1 -/
theorem view_true_tree {β γ} {B : Bs W β γ} {bc nfC Sg ins q b view t i y} (LX : Safe.SeedWalletLaws.Law o P X) (F : Facts o P Hs D Sg nfC (chT bs) ins) (A : Base o B D bc (chT bs) (rtT o P dB bs))
    (p : PlanB o P Hs X au vr (treeR o P X Z dB u pf vr) (chT bs) (fun f => ok f ∧ fdTC o f ⊆ D) (fun _ a => anTC o a ⊆ D) B D bc nfC q b view) (a : Safe.SeedWalletLaws.At (chT bs) t i y)
    (e : q.hd.m o P = y.m o P) : ∃ b', (b' = b ∨ b' + 1 = b) ∧ view = X.Rec o P Hs au vr ((chT bs).take b') ∧ b' ≤ t ∧ t ≤ q.hd.till.toNat ∧ q.acts true = ins t i := by
  obtain ⟨_, _, s, k, ev, ls, b0, z, r, m, rfl, rfl, p⟩ := p
  have w := check_ok LX c.num p.chk; have hd := F.hd a p.run e; have n : q.cells.length = y.As.length := by rw [w.c, hd]
  obtain ⟨h, l, x⟩ := A.bind a p.run hd w.lo n w.opn (append_subset.1 p.calls).1
  obtain ⟨v1, v2⟩ := cache_true_tree c TT L C4 u2 G b0 z r (x ▸ m) (Nat.le_refl _)
  exact ⟨_, by show _ = k * u ∨ _ = k * u; omega, v2, by omega, F.life a p.run hd (by simp [ends, w.till]), F.inp a p.run hd w.lo n⟩
/-- Two mined plans on the txid tree share no input; one lies in the other's view, or neither is mined below the prefix that the other read -/
theorem ordered_tree {β γ} {B : Bs W β γ} {bc nfC Sg ins q b view t i y q' b' view' t' i' y'} (LX : Safe.SeedWalletLaws.Law o P X) (F : Facts o P Hs D Sg nfC (chT bs) ins) (A : Base o B D bc (chT bs) (rtT o P dB bs))
    (p : PlanB o P Hs X au vr (treeR o P X Z dB u pf vr) (chT bs) (fun f => ok f ∧ fdTC o f ⊆ D) (fun _ a => anTC o a ⊆ D) B D bc nfC q b view) (a : Safe.SeedWalletLaws.At (chT bs) t i y) (e : q.hd.m o P = y.m o P)
    (p' : PlanB o P Hs X au vr (treeR o P X Z dB u pf vr) (chT bs) (fun f => ok f ∧ fdTC o f ⊆ D) (fun _ a => anTC o a ⊆ D) B D bc nfC q' b' view') (a' : Safe.SeedWalletLaws.At (chT bs) t' i' y')
    (e' : q'.hd.m o P = y'.m o P) (ne : ¬ (t = t' ∧ i = i')) : (∀ n ∈ q.acts true, n ∉ q'.acts true) ∧ ∃ h h', (h = b ∨ h + 1 = b) ∧ (h' = b' ∨ h' + 1 = b') ∧
      view = X.Rec o P Hs au vr ((chT bs).take h) ∧ view' = X.Rec o P Hs au vr ((chT bs).take h') ∧ h ≤ t ∧ h' ≤ t' ∧
      (X.Rec o P Hs au vr ((chT bs).take (t + 1)) <+: view' ∨ X.Rec o P Hs au vr ((chT bs).take (t' + 1)) <+: view ∨ h' ≤ t ∧ h ≤ t') := by
  obtain ⟨h, x, v, l, _, n⟩ := view_true_tree c TT L C4 u2 G LX F A p a e; obtain ⟨h', x', v', l', _, n'⟩ := view_true_tree c TT L C4 u2 G LX F A p' a' e'
  have g : ∀ {t b}, t < b → X.Rec o P Hs au vr ((chT bs).take (t + 1)) <+: X.Rec o P Hs au vr ((chT bs).take b) := fun h => by rw [Rec_span h]; exact Ver.run_pre
  exact ⟨fun z r s => ne (F.spend a a' (n ▸ r) (n' ▸ s)), h, h', x, x', v, v', l, l',
    (Nat.lt_or_ge t h').imp (v' ▸ g ·) fun k => (Nat.lt_or_ge t' h).imp (v ▸ g ·) (⟨k, ·⟩)⟩
omit TT G in
/-- the same on the node with floor rows; each passing feed is that of some tree with its root -/
theorem view_true_node {F : Fam o P Hs} {Sg vs ZB M j2 ch as s g q b view t i y} (LX : Safe.SeedWalletLaws.Law o P X) (I : TX F Sg D dB (bsOf o ch) vs ZB M) (e0 : chOf ZB = blocks ch) (n : ChainF F dB j2 ch as s)
    (f : ∀ z ∈ ZB.flatten, Flr o (F.at' z.t) D g z) (h : ∀ k f, ok f → pf k f = true → ∃ bs', Tree o P D dB (bs'.take ((k + 1) * u)) ∧
      f.R = rtT o P dB bs' ((k + 1) * u) ∧ f.list ~ (X.span o (chT bs') (k * u) ((k + 1) * u)).map (cutOf o X Z (chT bs') u k) ∧ ∀ i < u, f.sz.getD i [] = (bs'.getD (k * u + i) []).map (·.bodies.length))
    (p : PlanB o P Hs X au vr (treeR o P X Z dB u pf vr) (blocks ch) (fun f => ok f ∧ fdTC o f ⊆ D) (fun _ a => anTC o a ⊆ D) (bsT o P dB) D (bcT o) (F.N 0).nfC q b view)
    (a : Safe.SeedWalletLaws.At (blocks ch) t i y) (e : q.hd.m o P = y.m o P) : ∃ b', (b' = b ∨ b' + 1 = b) ∧ view = X.Rec o P Hs au vr ((blocks ch).take b') ∧ b' ≤ t ∧ t ≤ q.hd.till.toNat ∧ q.acts true = insOfZ F ZB t i := by
  have w : blocks ch = chT (bsOf o ch) := (blocks_T ch).symm
  have TT := tree_T I.ok (caps_F n); have x := I.facts c; have z := I.base c f
  rw [e0, w] at x z; rw [w] at p a ⊢
  exact view_true_tree c TT L C4 u2 (fun k => ⟨_, _, told_of c (fun m => take_take ▸ TT (min m k)) h⟩) LX x z p a e
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.view_true_node
#print axioms LedgerRules.ChainCircuits.SeedWallet.row_live
#print axioms LedgerRules.ChainCircuits.SeedWallet.ends_live
#print axioms LedgerRules.ChainCircuits.SeedWallet.told_of
#print axioms LedgerRules.ChainCircuits.SeedWallet.cache_true_tree
#print axioms LedgerRules.ChainCircuits.SeedWallet.view_true_tree
#print axioms LedgerRules.ChainCircuits.SeedWallet.ordered_tree
