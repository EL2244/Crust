import TxidTree.TypedAnchors
import TxidTree.WindowRecord
/-! Typed paths from the node up: applyT, V with typed paths as a computable check, the link to OkT, the ledger, a path for every leaf. P.dI is log room (the shadow's depth). -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (dB k1 k2 : Nat)
abbrev TB (W : Type) := Blk W × List (Mt W)
def mIn (m : Mt W) : List W := [m.2.1, mintPsi o m.1, (val o).n m.2.2]
def mems (l : TB W) : List (TxidNoteTree.Mem W) := if l.1.isEmpty && l.2.isEmpty then [] else .mints (l.2.map (mIn o)) :: l.1.map fun k => .stamp (k.map (·.1))
def viewT (l : TB W) : View W := ⟨(l.1.view o P).pairs, blkR o P dB (mems o l)⟩
def caps (l : TB W) : Bool := l.1.length < 2 ^ dB && l.2.length ≤ 2 ^ k2 && l.1.all (·.length ≤ 2 ^ k2)
/-- the base apply (apply_iff) with the caps and the typed-path block root -/
def applyT (s : St W (Hs.S W)) (l : TB W) : Except Ck (St W (Hs.S W)) := do
  need P .room (s.n + 1 < 2 ^ P.dH && (l.1.leaves ++ l.2.map (mintCm o)).length ≤ P.room && caps dB k2 l)
  need P .one (!P.one || l.1.all Pack.one)
  (l.1.flatten.flatMap (s.cks P Hs.exp)).forM fun c => need P c.1 c.2
  let hs ← Hs.step o s.hs s.n (viewT o P dB l)
  pure (nextSt o P Hs s (viewT o P dB l) hs)
/-- newest first; the middle list opens all anchors (ghost) -/
inductive ChainT : List (TB W) → List (Anc W) → St W (Hs.S W) → Prop
  | nil : ChainT [] (Arch.init o P Hs).ancs (genesis o P Hs)
  | cons {ch as s l s'} : ChainT ch as s → applyT o P Hs dB k2 s l = .ok s' → ChainT (l :: ch) (as ++ [newAnc o P Hs s (viewT o P dB l) s'.hs]) s'
def viewsT (ch : List (TB W)) : List (View W) := ch.reverse.map (viewT o P dB)
def bsOf (ch : List (TB W)) : List (List (TxidNoteTree.Mem W)) := ch.reverse.map (mems o)
/-- a cell's witness: lifts, V with a typed path a position, S -/
structure CW (W : Type) where
  ls : List (LWit W U Bool)
  v0 : VWit W U Bool
  pn : List (Po W × NP W)
  s : SWit W U Bool
/-- b is read from the typed path, bits dB + lgE and up -/
def tie (y : Po W × NP W) : Po W := { y.1 with path := .replicate P.dI (false, zero o) ++ y.2.p3.drop dB }
def CW.v (c : CW W) : VWit W U Bool := { c.v0 with pos := c.pn.map (tie o P dB) }
/-- V less [path] -/
def Vt (x : VPub W U Bool) (w : VWit W U Bool) : Cks W U Bool := (V (val o) P Hs x w).take 15 ++
  (x.g.zip w.pos).flatMap (fun q => (Pos.cks (val o) P Hs w q).eraseIdx 3) ++ Hs.chk (val o) w.hr w.e (hin o P x w) w.hist
example (x w) : V (val o) P Hs x w = (V (val o) P Hs x w).take 15 ++ (x.g.zip w.pos).flatMap (Pos.cks (val o) P Hs w) ++ Hs.chk (val o) w.hr w.e (hin o P x w) w.hist := rfl
example (w q) : ((Pos.cks (val o) P Hs w q)[3]?).map (·.1) = some .path := rfl
def pathT (x : VPub W U Bool) (c : CW W) : Bool := (x.g.zip c.pn).all fun q => !(q.1.1 && q.2.1.sp) ||
  (q.2.2.okB o (dB + P.dH) (q.2.1.cm (val o) P c.v0.rho) c.v0.rt && q.2.2.p1.length ≤ k1 && q.2.2.p2.length ≤ k2)
def cellOk (y : Body W × Nat × W) (k : Nat) (c : CW W) : Bool := let x := y.1.vpub o P y.2.2 k
  (unlift o P y.2.2 c.ls).any (fun a => P.ok (Vt o P Hs { x with anc := a } (c.v o P dB))) && (c.v o P dB).shape P Hs && pathT o P dB k1 k2 x c && P.ok (S (val o) P Au (y.1.spub o P k) c.s)
variable {o P Hs} in
/-- a cell's calls; last, the anchor calls of the shadow -/
def cellCT (N : SC o P Hs) (lv : List (List W)) (y : Body W × Nat × W) (k : Nat) (c : CW W) : List (Call W) := liftC o c.ls ++ callsV N (y.1.vpub o P y.2.2 k) (c.v o P dB) ++
  (c.pn.filter (·.1.sp)).flatMap (fun q => q.2.callsB o (q.1.cm (val o) P c.v0.rho)) ++ callsS o P (y.1.spub o P k) c.s ++
  (range (lv.length + 1)).map fun n => ancC o c.v0.e (r2 o P (lv.take n)) c.v0.hr c.v0.sp
abbrev WT (W : Type) := Nat → Body W × Nat × W → Nat → CW W
def blkT (wt : WT W) (l : TB W) (t : Nat) : List (WB W) := l.1.flatten.map fun y => ⟨y.1, t, fun k => (wt t y k).v o P dB, fun k => (wt t y k).s, 0⟩
def mkT (wt : WT W) : List (TB W) → List (WB W) | [] => [] | l :: r => mkT wt r ++ blkT o P dB wt l r.length
variable {o P Hs} in
/-- clear calls: the node's (anchors, members, trees, files, ids, mints) and the shadow's trees -/
def clearT (N : SC o P Hs) (ch : List (TB W)) (as : List (Anc W)) : List (Call W) := let bs := bsOf o ch
  ancsC o P as ++ (range (bs.length + 1)).flatMap (fun n => rc o P.dH ((bs.take n).map (blkR o P dB))) ++ bs.flatMap (blkCalls o P dB) ++ N.fileC (viewsT o P dB ch) ++
  (bodies (ch.map (·.1))).flatMap (hdC o ·.toHd) ++ (mints ch).map (fun m => (DomainTagNumber.mt, [o.num m.1])) ++ treesC o P (lvOf o bs)
variable {o P Hs Au dB k1 k2} {ch : List (TB W)} {as : List (Anc W)} {s s' : St W (Hs.S W)} {l : TB W} {D : List (Call W)}
theorem applyT_iff (hP : P.Ok) (law : Sound o P Hs) {vs} (h : Spec o P Hs vs as s) : applyT o P Hs dB k2 s l = .ok s' ↔
    (vs.length + 1 < 2 ^ P.dH ∧ (l.1.leaves ++ l.2.map (mintCm o)).length ≤ P.room ∧ caps dB k2 l = true ∧ (!P.one || l.1.all Pack.one) = true) ∧
    (∀ y ∈ l.1.flatten, BodyOk o P Hs as vs.length y) ∧ ∃ hs, Hs.step o s.hs vs.length (viewT o P dB l) = .ok hs ∧ s' = nextSt o P Hs s (viewT o P dB l) hs := by
  simp only [applyT, bind_ok, need_ok hP, forM_need hP, pure, Except.pure, Except.ok.injEq, List.mem_flatMap, exists_const, Bool.and_eq_true, decide_eq_true_eq, and_assoc, ← h.cks law, h.n]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr ⟨fun h y hy c hc => h c ⟨y, hy, hc⟩, fun h c ⟨y, hy, hc⟩ => h y hy c hc⟩ ?_))))
  exact exists_congr fun hs => and_congr Iff.rfl eq_comm
theorem viewsT_cons : viewsT o P dB (l :: ch) = viewsT o P dB ch ++ [viewT o P dB l] := by simp [viewsT]
theorem viewsT_len : (viewsT o P dB ch).length = ch.length := by simp [viewsT]
theorem ChainT.spec (hP : P.Ok) (law : Sound o P Hs) (c : ChainT o P Hs dB k2 ch as s) : Spec o P Hs (viewsT o P dB ch) as s := by
  induction c with
  | nil => exact Spec.init
  | cons _ a ih =>
    obtain ⟨r, k, hs, e, rfl⟩ := (applyT_iff hP law ih).1 a
    rw [viewsT_cons]; exact ih.next hP law (fits_of hP ih.anc r.1 r.2.1 k) e
theorem ChainT.blk (hP : P.Ok) (law : Sound o P Hs) (c : ChainT o P Hs dB k2 ch as s) {r} (m : l :: r <:+ ch) :
    (l.1.leaves ++ l.2.map (mintCm o)).length ≤ P.room ∧ caps dB k2 l = true ∧ ∀ y ∈ l.1.flatten, BodyOk o P Hs as r.length y ∧ y.2.1 ≤ r.length := by
  induction c with
  | nil => cases suffix_nil.1 m
  | @cons ch as s l0 s' c a ih =>
    have up : ∀ {t y x}, BodyOk o P Hs as t y → BodyOk o P Hs (as ++ x) t y := fun b => { b with known :=
      let ⟨an, k1, k2⟩ := b.known; ⟨an, by rw [getElem?_append_left (List.getElem?_eq_some_iff.1 k1).1, k1], k2⟩ }
    rcases suffix_cons_iff.1 m with e | m
    · cases e
      have h := c.spec hP law
      obtain ⟨q, k, _⟩ := (applyT_iff hP law h).1 a
      refine ⟨q.2.1, q.2.2.1, fun y my => ?_⟩
      have b := k y my; obtain ⟨an, k1, _⟩ := b.known; have := h.anc.le k1
      rw [viewsT_len] at b this; exact ⟨up b, this⟩
    · exact ⟨(ih m).1, (ih m).2.1, fun y my => ⟨up ((ih m).2.2 y my).1, ((ih m).2.2 y my).2⟩⟩
theorem Vt_ok (on : ∀ c, P.off c = false) {x w} (h : P.ok (Vt o P Hs x w) = true) (t : ∀ q ∈ x.g.zip w.pos, q.1.1 = true → Typed o P D dB w q.2) :
    x.anc = ancOf (val o) P w.e w.rt w.hr w.sp ∧ VOkT o P Hs D dB x w := by
  simp only [Par.ok, Vt, V, cons_append, take_succ_cons, take_zero, nil_append, List.all_append, Bool.and_eq_true, List.all_flatMap, List.all_cons, on, Chk.ok, u_on on, Bool.false_or] at h
  obtain ⟨a1, a10, a2, a3, a4, a5, a6, a7, a8, a9, a12, a13, a14, a15, a16, hp, hh⟩ := h
  refine ⟨by simpa using a1, by simpa using a2, by simpa using a3, fun e => by simpa [e] using a4,
    fun e => by simpa [e] using a5, fun e => by simpa [e] using a6, fun e => by simpa [e] using a7,
    fun e => ⟨by simpa [e] using a8, by simpa [e] using a9⟩, Eq.symm (by simpa using a10),
    by simpa using a12, ⟨by simpa using a15, by simpa using a14, by simpa using a13⟩,
    fun e => by simpa [e] using a16, fun q m e => ⟨?_, t q m e⟩, by simpa only [Par.ok, on, Bool.false_or, Chk.ok] using hh⟩
  have := List.all_eq_true.1 hp q m
  simp only [Pos.cks, cons_append, nil_append, eraseIdx_cons_succ, eraseIdx_cons_zero, tail_cons, List.all_cons, Bool.and_eq_true, List.all_map] at this
  obtain ⟨b1, b2, b3, b5, b6, b7, b8⟩ := this
  simp only [Chk.ok, Pos.clr, e] at b1 b2 b3 b5 b6 b7
  refine ⟨by simpa using b2, by simpa using b3, fun _ => rfl, fun c d => by simpa [c, d] using b5,
    by simpa using b1, fun c => ⟨by simpa [c] using b6, by simpa [c] using b7, List.all_eq_true.2 fun y my => ?_⟩⟩
  have := List.all_eq_true.1 b8 y my
  obtain ⟨n, k⟩ := y
  cases k <;> simpa [Chk.gate, Chk.ok, e, c, on] using this
theorem calls_path (f : W → W → W) (z : W) : ∀ d (xs : List W) i, i < xs.length → AppendTrees.calls f (xs.getD i z) (AppendTrees.path f z d xs i) ⊆ AppendTrees.tcalls f z d xs
  | 0, _, _, _ => nil_subset _
  | d+1, xs, i, h => by
    simp only [AppendTrees.path, AppendTrees.calls, AppendTrees.tcalls, cons_subset]
    refine ⟨mem_append_left _ ?_, ?_⟩
    · have := AppendTrees.pairs_mem z xs (i / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one i with c | c
      · have e : 2 * (i / 2) = i := by omega
        rw [e] at this; simpa [AppendTrees.arg, AppendTrees.sib, c] using this
      · have e : 2 * (i / 2) = i - 1 := by omega
        have e' : i - 1 + 1 = i := by omega
        rw [e, e'] at this; simpa [AppendTrees.arg, AppendTrees.sib, c] using this
    · rw [AppendTrees.step_getD _ _ _ _ (by omega)]; exact (calls_path f z d _ _ (by simp; omega)).trans (subset_append_right _ _)
/-- the shadow's paths use the calls of its trees -/
theorem pathShadow_sub {lv : List (List W)} {h i} (hh : h < lv.length) (hi : i < (lv.getD h []).length) (cI : (lv.getD h []).length ≤ 2 ^ P.dI) :
    climbC o DomainTagNumber.nd ((lv.getD h []).getD i (zero o)) (AppendTrees.path2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI lv h i) ⊆ tree2C o (zero o) DomainTagNumber.nd P.dH P.dI lv := by
  have g : lv.getD h [] ∈ lv := by rw [getD_eq_getElem?_getD, getElem?_eq_getElem hh]; exact getElem_mem hh
  rw [climbC, AppendTrees.path2, calls_append, AppendTrees.climb_path _ _ _ _ _ hi (by omega), ndC, map_append, append_subset]
  refine ⟨fun y m => mem_append_left _ (mem_flatMap.2 ⟨_, g, map_subset _ (calls_path _ _ _ _ _ hi) m⟩), fun y m => mem_append_right _ (map_subset _ (calls_path _ _ P.dH _ h (by simpa)) ?_)⟩
  have e : (lv.map (AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI)).getD h (zero o) = AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI (lv.getD h []) := by simp [getD_eq_getElem?_getD, getElem?_eq_getElem hh]
  rwa [e]
variable {wt : WT W} {z : WB W} {N : Slot o P Hs} {Sg : W × W → Prop}
theorem mem_mkT (m : z ∈ mkT o P dB wt ch) : ∃ l r, l :: r <:+ ch ∧ z ∈ blkT o P dB wt l r.length := by
  induction ch with
  | nil => cases m
  | cons l r ih =>
    rcases mem_append.1 m with m | m
    · obtain ⟨l', r', e, q⟩ := ih m; exact ⟨l', r', e.trans (suffix_cons ..), q⟩
    · exact ⟨l, r, suffix_rfl, m⟩
theorem blkT_t {t} (m : z ∈ blkT o P dB wt l t) : z.t = t := by obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl
theorem mkT_t (m : z ∈ mkT o P dB wt ch) : z.t < ch.length := by
  obtain ⟨l, r, e, q⟩ := mem_mkT m; have := e.length_le; simp at this; rw [blkT_t q]; omega
theorem mkT_b : (mkT o P dB wt ch).map (·.b) = bodies (ch.map (·.1)) := by
  induction ch with
  | nil => rfl
  | cons l r ih => rw [mkT, map_append, ih, blkT, map_map]; simp only [bodies, map_cons, reverse_cons, flatMap_append, flatMap_singleton]; rfl
theorem at_bs {h : Nat} {b} (q : (bsOf o ch)[h]? = some b) : ∃ l r, l :: r <:+ ch ∧ r.length = h ∧ b = mems o l := by
  induction ch with
  | nil => simp [bsOf] at q
  | cons l r ih =>
    simp only [bsOf, reverse_cons, map_append, getElem?_append, length_map, length_reverse] at q
    split at q
    · obtain ⟨l', r', e, a⟩ := ih q; exact ⟨l', r', e.trans (suffix_cons ..), a⟩
    · have : h = r.length := by have := (List.getElem?_eq_some_iff.1 q).1; simp at this; omega
      subst this; simp at q; exact ⟨l, r, suffix_rfl, rfl, q.symm⟩
theorem sub_mk {r} (m : l :: r <:+ ch) : blkT o P dB wt l r.length ⊆ mkT o P dB wt ch ∧
    (∀ x ∈ l.2, (r.length, (⟨x.2.1, mintPsi o x.1, x.2.2, r.length / P.E⟩ : Mk W)) ∈ mkM o P ch) ∧ mems o l ∈ bsOf o ch := by
  obtain ⟨p, rfl⟩ := m
  refine ⟨?_, ?_, mem_map_of_mem (by simp)⟩ <;> induction p with
  | nil => first | exact subset_append_right _ _ | exact fun x m => mem_append_right _ (mem_map_of_mem m)
  | cons a p ih => first | exact ih.trans (subset_append_left _ _) | exact fun x m => mem_append_left _ (ih x m)
theorem mems_leaves : (mems o l).flatMap (Mem.leaves o) = l.2.map (mintCm o) ++ l.1.leaves := by
  unfold mems; split
  · next e => simp only [Bool.and_eq_true, List.isEmpty_iff] at e; simp [e.1, e.2, Blk.leaves]
  · simp only [flatMap_cons, Mem.leaves, map_map, flatMap_map, Blk.leaves, flatten_eq_flatMap, flatMap_assoc]; rfl
theorem ChainT.room (hP : P.Ok) (law : Sound o P Hs) (c : ChainT o P Hs dB k2 ch as s) : ∀ x ∈ lvOf o (bsOf o ch), x.length ≤ 2 ^ P.dI := fun x m => by
  obtain ⟨b, mb, rfl⟩ := mem_map.1 m; obtain ⟨h, q⟩ := getElem?_of_mem mb; obtain ⟨l, r, e, _, rfl⟩ := at_bs q
  have := (c.blk hP law e).1; have := hP.room.2; rw [mems_leaves]; simp only [length_append] at *; omega
/-- an accepted chain, a witness for each cell (lifts included), the duties on ids -/
theorem linkT (c : Cx o P D) (h : ChainT o P Hs dB k2 ch as s) (cD : clearT dB N.sc ch as ⊆ D)
    (w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let x := wt r.length y k; cellOk o P Hs Au dB k1 k2 y k x = true ∧
      cellCT dB N.sc (lvOf o (bsOf o ch)) y k x ⊆ D ∧ Sg (x.s.au, x.s.msg (val o) P (y.1.spub o P k)))
    (u : OneUse (ch.map (·.1))) (mi : ((mints ch).map (·.1)).Nodup ∧ ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) (nl : ∀ h e r, (P.vt.leaf (val o) h e r).1 = false) :
    OkT (Fam.const Au N c.ok) Sg D false dB (bsOf o ch) (viewsT o P dB ch) (mkT o P dB wt ch) (mkM o P ch) := by
  have sp := h.spec c.ok N.toSound; have rm := h.room c.ok N.toSound
  simp only [clearT, append_subset] at cD
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := cD
  have bl : (bsOf o ch).length = ch.length := by simp [bsOf]
  have mc : ∀ m ∈ mints ch, cmC o m.2.1 (mintPsi o m.1) m.2.2 ∈ D ∧ (DomainTagNumber.mt, [o.num m.1]) ∈ D := fun m a => by
    refine ⟨?_, c6 (mem_map_of_mem a)⟩
    obtain ⟨l, ml, a⟩ := mem_flatMap.1 a
    refine c3 (mem_flatMap.2 ⟨_, mem_map_of_mem ml, mem_append_right _ (mem_flatMap.2 ⟨.mints (l.2.map (mIn o)), ?_, mem_append_right _ (mem_map_of_mem (mem_map_of_mem (f := mIn o) a))⟩)⟩)
    unfold mems; split
    · next e => simp only [Bool.and_eq_true, List.isEmpty_iff] at e; rw [e.2] at a; cases a
    · exact .head _
  refine ⟨fun z m => ?_, ⟨_, sp.run⟩, ?_, fun t b q y my => ?_, fun x m => ?_, ?_, ?_, ?_, fun _ _ => c4, fun n => append_subset.2 ⟨fun y m => c2 (mem_flatMap.2
      ⟨min n (bsOf o ch).length, mem_range.2 (by omega), by rwa [← take_eq_take_min]⟩), fun y m => let ⟨b, mb, m⟩ := mem_flatMap.1 m; c3 (mem_flatMap.2 ⟨b, mem_of_mem_take mb, m⟩)⟩,
    by have := sp.room; rw [sp.n, viewsT_len] at this; omega, rm, fun _ => nl, fun n => (trees_sub _ n).trans c7, fun n t i hh hi => (pathShadow_sub hh hi (rm _ ?_)).trans ((trees_sub _ n).trans c7)⟩
  · have hd : hdC o z.b.toHd ⊆ D := fun _ q => c5 (mem_flatMap.2 ⟨_, mkT_b (P := P) (dB := dB) (wt := wt) ▸ mem_map_of_mem m, q⟩)
    obtain ⟨l, r, e, q⟩ := mem_mkT m
    obtain ⟨y, my, rfl⟩ := mem_map.1 q
    obtain ⟨b, le⟩ := (h.blk c.ok N.toSound e).2.2 y my
    have key : ∀ k < y.1.As.length, let v := (wt r.length y k).v o P dB; (VOkT o P Hs D dB (y.1.vpub o P (zero o) k) v ∧ v.shape P Hs = true ∧ callsV N.sc (y.1.vpub o P (zero o) k) v ⊆ D ∧ v.e = y.1.x) ∧
        ∃ n ≤ r.length, n ≤ (viewsT o P dB ch).length ∧ P.x n = y.1.x.toNat ∧ v.rt = rtX o P false dB P.dH ((bsOf o ch).take n) ∧
          (∃ sn, Run o P Hs ((viewsT o P dB ch).take n) sn ∧ v.hr = Hs.root o sn) ∧ ancC o v.e (r2 o P ((lvOf o (bsOf o ch)).take n)) v.hr v.sp ∈ D := fun k l' => by
      obtain ⟨ok, cs, _⟩ := w l r e y my k l'
      generalize wt r.length y k = x at ok cs
      simp only [cellOk, Bool.and_eq_true, Option.any_eq_true] at ok; simp only [cellCT, append_subset] at cs
      obtain ⟨⟨⟨⟨a, ua, va⟩, sh⟩, pt⟩, _⟩ := ok; obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, _⟩, d5⟩ := cs
      obtain ⟨ea, vo⟩ := Vt_ok (D := D) (dB := dB) c.ok.on va fun q mq on s => by
        simp only [CW.v, zip_map_right] at mq; replace mq := mem_map.1 mq; obtain ⟨q, mq, rfl⟩ := mq
        have := all_eq_true.1 pt q mq
        rw [show q.1.1 = true from on, show q.2.1.sp = true from s] at this
        simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
        exact ⟨q.2.2, this.1.1, fun y m => d3 (mem_flatMap.2 ⟨q.2, mem_filter.2 ⟨(of_mem_zip mq).2, s⟩, m⟩), by simp [tie]⟩
      obtain ⟨n, a1, a2, a3, a4, a5⟩ := anc_T (bs := bsOf o ch) (dB := dB) (v := x.v o P dB) c sp.anc (sp.n ▸ sp.room) c1 (by simp only [viewsT, bsOf, map_map]; rfl) b le (ea ▸ ua) d1 (d2 (by simp [callsV]))
      exact ⟨⟨⟨vo.1, vo.2, vo.3, vo.4, vo.5, vo.6, vo.7, vo.8, vo.9, vo.10, vo.11, vo.12, vo.13⟩, sh, d2, vo.xe⟩, n, a1, a2, a3.trans (congrArg _ vo.xe), a4, a5,
        d5 (mem_map.2 ⟨n, mem_range.2 (by rw [viewsT_len] at a2; simp [lvOf, bl]; omega), rfl⟩)⟩
    refine ⟨⟨b.count, b.nodup, b.vbal, b.short, hd, fun k l' => (key k l').1, fun k l' => ?_⟩, fun k l' => (key k l').2⟩
    obtain ⟨ok, cs, sg⟩ := w l r e y my k l'
    simp only [cellOk, Bool.and_eq_true] at ok; simp only [cellCT, append_subset] at cs
    exact ⟨S_ok c.ok.on ok.2, cs.1.2, sg⟩
  case refine_3 =>
    obtain ⟨l, r, e, rfl, rfl⟩ := at_bs q; obtain ⟨s1, s2, _⟩ := sub_mk (o := o) (P := P) (dB := dB) (wt := wt) e
    unfold mems at my; split at my; cases my
    cases my with
    | head => exact fun x m => let ⟨a, ma, e⟩ := mem_map.1 m; ⟨_, s2 a ma, e ▸ rfl⟩
    | tail _ my =>
      obtain ⟨k, mk, rfl⟩ := mem_map.1 my
      exact fun x m => let ⟨a, ma, e⟩ := mem_map.1 m; ⟨_, s1 (mem_map_of_mem (mem_flatten.2 ⟨k, mk, ma⟩)), rfl, e⟩
  case refine_4 =>
    obtain ⟨y, my, e⟩ := mem_map.1 ((mkM_eq (o := o) (P := P) (ch := ch)).1 ▸ mem_map_of_mem (f := fun x : Nat × Mk W => (x.2.psi, x.2.k, x.2.v)) m)
    simp only [Prod.ext_iff] at e; obtain ⟨e1, e2, e3⟩ := e
    exact ⟨e1 ▸ e2 ▸ e3 ▸ (mc y my).1, mkM_eq.2 x m, e3 ▸ (mi.2 y my).1, _, (mc y my).2, e1.symm⟩
  case refine_5 =>
    have := congrArg (map Prod.fst) (mkM_eq (o := o) (P := P) (ch := ch)).1
    rw [map_map, map_map] at this
    exact this ▸ pairwise_map.2 ((pairwise_map.1 mi.1).imp_of_mem fun a b r e =>
      r (c.num _ _ (mi.2 _ a).2 (mi.2 _ b).2 (by simpa using (c.nc.args (mc _ a).2 (mc _ b).2 e).2)))
  case refine_7 => rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkT_b]; exact u
  case refine_8 => rw [getD_eq_getElem?_getD, getElem?_eq_getElem hh]; exact mem_of_mem_take (getElem_mem hh)
  all_goals clear mc c1 c2 c3 c4 c5 c6 c7 mi u w sp rm h bl
  · induction ch with
    | nil => rfl
    | cons l r ih =>
      rw [viewsT_cons, mkT, flatMap_append, actsT_snoc, ih, viewsT_len]; congr 1
      rw [blkT, flatMap_map, viewT, Blk.view, map_flatMap]; simp only [map_map]; rfl
  · induction ch with
    | nil => exact .nil
    | cons l r ih =>
      exact pairwise_append.2 ⟨ih, pairwise_of_forall_mem_list fun a p b q => by rw [blkT_t p, blkT_t q]; exact Nat.le_refl _,
        fun a p b q => by rw [blkT_t q]; exact Nat.le_of_lt (mkT_t p)⟩
/-- supply, one spend, one psi, one run of a txid, from the node's verdicts -/
theorem ledgerT (c : Cx o P D) (h : ChainT o P Hs dB k2 ch as s) (cD : clearT dB N.sc ch as ⊆ D)
    (w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let x := wt r.length y k; cellOk o P Hs Au dB k1 k2 y k x = true ∧
      cellCT dB N.sc (lvOf o (bsOf o ch)) y k x ⊆ D ∧ Sg (x.s.au, x.s.msg (val o) P (y.1.spub o P k)))
    (u : OneUse (ch.map (·.1))) (mi : ((mints ch).map (·.1)).Nodup ∧ ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) (nl : ∀ h e r, (P.vt.leaf (val o) h e r).1 = false) :
    (Fam.const Au N c.ok).Ledger (mkT o P dB wt ch) (mkM o P ch) := (linkT c h cD w u mi nl).ledger c
/-- the caps give every leaf of an accepted chain a path of V's shape under every later anchor -/
theorem liveT (hP : P.Ok) (law : Sound o P Hs) (c : ChainT o P Hs dB k2 ch as s) (st : P.maxN ≤ 4 * 2 ^ k1) {r} (e : l :: r <:+ ch) {x} (m : x ∈ l.2.map (mintCm o) ++ l.1.leaves)
    {n an} (lt : r.length < n) (a : as[n]? = some an) : ∃ p : NP W, p.okB o (dB + P.dH) x an.rt = true ∧ p.p1.length ≤ k1 ∧ p.p2.length ≤ k2 ∧ ofBits ((p.p3.drop dB).map (·.1)) = r.length := by
  have sp := c.spec hP law
  obtain ⟨_, cp, bo⟩ := c.blk hP law e
  simp only [caps, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at cp
  have rt : an.rt = rtB o P dB P.dH ((bsOf o ch).take n) := by rw [(sp.anc.opn n an a).2.1]; simp only [viewsT, bsOf, rtB, map_take, map_map]; rfl
  have q : ((bsOf o ch).take n)[r.length]? = some (mems o l) := by obtain ⟨p, rfl⟩ := e; simp [bsOf, getElem?_take, lt, getElem?_append]
  obtain ⟨y, my, mx⟩ := mem_flatMap.1 (mems_leaves (o := o) (l := l) ▸ m)
  have := sp.room; have := sp.anc.le a; rw [← sp.n] at this
  rw [rt]; refine pathB_live q (by omega) (by unfold mems; split <;> simp; omega) my mx ?_ ?_ <;> unfold mems at my <;> split at my <;> cases my
  · simpa [Mem.ids] using cp.1.2
  · next my => obtain ⟨k, mk, rfl⟩ := mem_map.1 my; simpa [Mem.ids] using cp.2 k mk
  · nofun
  · next my =>
    obtain ⟨k, mk, rfl⟩ := mem_map.1 my; intro b mb; obtain ⟨y, my, rfl⟩ := mem_map.1 mb
    have := (bo y (mem_flatten.2 ⟨k, mk, my⟩)).1.count; omega
theorem OkT.wf (c : Cx o P D) (h : ChainT o P Hs dB k2 ch as s) {vs Z M} (H : OkT (Fam.const Au N c.ok) Sg D false dB (bsOf o ch) vs Z M) : ∀ b ∈ bsOf o ch, Wf o dB b := fun b mb => by
  obtain ⟨t, q⟩ := getElem?_of_mem mb; obtain ⟨R, G, k⟩ := H.shadow c.nc
  refine and_assoc.1 ⟨?_, fun y my x mx g mg => ?_⟩
  · obtain ⟨l, r, e, _, rfl⟩ := at_bs q
    have cp := (h.blk c.ok N.toSound e).2.1; simp only [caps, Bool.and_eq_true, decide_eq_true_eq] at cp
    unfold mems; split; simp; exact ⟨by simp; omega, by simp [Mem.bodies]⟩
  · have := H.mem t b q y my
    cases y with
    | mints => cases mx
    | stamp l =>
      obtain ⟨z, mz, _, rfl⟩ := this x mx
      have B : BOk Au N Sg D (sh (R z) (G z) z) := (k.body _ (mem_map_of_mem mz)).1
      obtain ⟨a, ma, rfl⟩ := mem_map.1 (show g ∈ _ from (B.aps_pairs c).symm ▸ mg)
      exact ⟨B.word_nz c ma (.inl rfl), B.word_nz c ma (.inr rfl)⟩
/-- The record claim on the node with built files: evidence on the node's own subtree of epoch f gives the hist that a sorting node holds at index f + 1 -/
theorem recordT (od : Gap.Ord o.lt) (c : Cx o P D) {cv d m K} {N : Slot o P (hQuad P false cv d m K)} {s} (h : ChainT o P (hQuad P false cv d m K) dB k2 ch as s) {Z M}
    (H : OkT (Fam.const Au N c.ok) Sg D false dB (bsOf o ch) (viewsT o P dB ch) Z M) {f : U} (x : P.x ch.length = f.toNat + 1) {B L l t u v w rd} (b : 2 ^ P.dF ≤ B) :
    let F := setOf P false (viewsT o P dB ch); let ep := ((bsOf o ch).drop (f.toNat * 2^P.lgE)).take (2^P.lgE)
    one o ∉ F f.toNat → nodeCalls o P dB P.lgE ep ⊆ D → CovB o D false f dB P.lgE (rtB o P dB P.lgE ep) L → t.calls o ++ u.calls o ++ v.calls o ++ w.calls o ⊆ D → (∀ g ∈ L, rdCalls (rd g) ⊆ D) →
    top o no B l t u v w L rd = true → linkQuad (val o) (chQuad o false F f.toNat) (.ofNat f.toNat) (.ofNat f.toNat) [t.word o, u.word o, v.word o, w.word o] = (hQuad P false cv d m K).root o s.hs := by
  intro F ep n1 nd cov ct cq k
  obtain ⟨y, r, _, i⟩ := runQuad_hist (two := false) o c.ok nofun (h.spec c.ok N.toSound).run
  have j := PrunedWindows.run_inv o false c.ok r
  have wf : ∀ b ∈ ep, Wf o dB b := fun b m => H.wf c h b (mem_of_mem_drop (mem_of_mem_take m))
  have pm : (F f.toNat).Perm (filedB f ep) := set_filed c.ok j (by
    simp only [viewsT, bsOf, map_map]; refine map_congr_left fun l _ => ?_
    show (l.1.view o P).pairs = pairsOf (mems o l); unfold mems; split
    · next e => simp only [Bool.and_eq_true, List.isEmpty_iff] at e; rw [e.1]; rfl
    · exact view_pairs ..)
  obtain rfl := covB_exact c.nc (fun _ _ _ _ e => (c.num.pk e).1) (length_take_le ..) nd wf cov
  refine (rec_link ?_).trans (by have := i.cur; rw [viewsT_len, x] at this; exact this.symm)
  rw [sortW_eq o od, Gap.sort_perm od pm, ← sortW_eq o od]
  refine rec_exact od c.nc (pm.length_eq ▸ Nat.lt_of_lt_of_le (PrunedWindows.set_lt o false c.ok j _) b) (pm.nodup_iff.1 (set_nodup j _)) (fun m => ?_) (fun m => n1 (pm.mem_iff.2 m)) ct cq k
  obtain ⟨a, ma, k⟩ := List.mem_flatMap.1 m; obtain ⟨y, my, k⟩ := List.mem_flatMap.1 k; obtain ⟨b, mb, k⟩ := List.mem_flatMap.1 k; obtain ⟨g, mg, k⟩ := List.mem_map.1 k
  have := (wf a ma).2.2 y my b mb g mg; split at k; exact this.1 k; exact this.2 k
/-! Schedules: C, room, branch, history evidence (D, K), authority and both climb depths change by height; dB is fixed. -/
section
inductive ChainF (F : Fam o P Hs) (dB : Nat) (j2 : Nat → Nat) : List (TB W) → List (Anc W) → St W (Hs.S W) → Prop
  | nil : ChainF F dB j2 [] (Arch.init o P Hs).ancs (genesis o P Hs)
  | cons {ch : List (TB W)} {as : List (Anc W)} {s : St W (Hs.S W)} {l : TB W} {s' : St W (Hs.S W)} : ChainF F dB j2 ch as s → applyT o (F.at' ch.length) (upH Hs (F.h ch.length)) dB (j2 ch.length) s l = .ok s' →
      ChainF F dB j2 (l :: ch) (as ++ [newAnc o P Hs s (viewT o P dB l) s'.hs]) s'
def clearF (F : Fam o P Hs) (dB : Nat) (ch : List (TB W)) (as : List (Anc W)) : List (Call W) :=
  clearT (Hs := Hs) (P := P) (o := o) dB { nfC := fun _ _ => [], chkC := fun _ _ _ _ => [], fileC := fun vs => (range ch.length).flatMap fun t => (F.N t).fileC vs } ch as
variable {F : Fam o P Hs} {j1 j2 : Nat → Nat}
theorem ChainF.spec (c : ChainF F dB j2 ch as s) : Spec o P Hs (viewsT o P dB ch) as s := by
  induction c with
  | nil => exact Spec.init
  | @cons ch as s l s' _ a ih =>
    have u : Spec o (F.at' ch.length) (upH Hs (F.h ch.length)) (viewsT o P dB ch) as s := ih.up (F.at' ch.length) (upH Hs (F.h ch.length))
    obtain ⟨r, k, hs, e, rfl⟩ := (applyT_iff (F.ok _) (F.N _).toSound u).1 a
    rw [viewsT_cons]; exact Spec.down (Q := F.at' ch.length) (G := upH Hs (F.h ch.length)) (u.next (F.ok _) (F.N _).toSound (fits_of (F.ok _) u.anc r.1 r.2.1 k) e)
theorem ChainF.blk (c : ChainF F dB j2 ch as s) {r} (m : l :: r <:+ ch) : (l.1.leaves ++ l.2.map (mintCm o)).length ≤ 2 ^ P.dI ∧
    ∀ y ∈ l.1.flatten, BodyOk o (F.at' r.length) (upH Hs (F.h r.length)) as r.length y ∧ y.2.1 ≤ r.length := by
  induction c with
  | nil => cases suffix_nil.1 m
  | @cons ch as s l0 s' c a ih =>
    have up : ∀ {Q G t y x}, BodyOk o Q G as t y → BodyOk o Q G (as ++ x) t y := fun b => { b with known :=
      let ⟨an, k1, k2⟩ := b.known; ⟨an, by rw [getElem?_append_left (List.getElem?_eq_some_iff.1 k1).1, k1], k2⟩ }
    rcases suffix_cons_iff.1 m with e | m
    · cases e
      have h : Spec o (F.at' r.length) (upH Hs (F.h r.length)) (viewsT o P dB r) as s := c.spec.up (F.at' r.length) (upH Hs (F.h r.length))
      obtain ⟨q, k, _⟩ := (applyT_iff (F.ok _) (F.N _).toSound h).1 a
      refine ⟨Nat.le_trans q.2.1 (F.ok _).room.2, fun y my => ?_⟩
      have b := k y my; obtain ⟨an, k1, _⟩ := b.known; have := h.anc.le k1
      rw [viewsT_len] at b this; exact ⟨up b, this⟩
    · exact ⟨(ih m).1, fun y my => ⟨up ((ih m).2 y my).1, ((ih m).2 y my).2⟩⟩
theorem ChainF.room (c : ChainF F dB j2 ch as s) : ∀ x ∈ lvOf o (bsOf o ch), x.length ≤ 2 ^ P.dI := fun x m => by
  obtain ⟨b, mb, rfl⟩ := mem_map.1 m; obtain ⟨h, q⟩ := getElem?_of_mem mb; obtain ⟨l, r, e, _, rfl⟩ := at_bs q
  have := (c.blk e).1; rw [mems_leaves]; simp only [length_append] at *; omega
/-- the same under a schedule -/
theorem linkF (c : Cx o P D) (h : ChainF F dB j2 ch as s) (cD : clearF F dB ch as ⊆ D)
    (w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let x := wt r.length y k; let t := r.length
      cellOk o (F.at' t) (upH Hs (F.h t)) (F.Au t) dB (j1 t) (j2 t) y k x = true ∧ cellCT dB (F.N t).sc (lvOf o (bsOf o ch)) y k x ⊆ D ∧ Sg (x.s.au, x.s.msg (val o) (F.at' t) (y.1.spub o (F.at' t) k)))
    (u : OneUse (ch.map (·.1))) (mi : ((mints ch).map (·.1)).Nodup ∧ ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) (nl : ∀ t h e r, ((F.at' t).vt.leaf (val o) h e r).1 = false) :
    OkT F Sg D false dB (bsOf o ch) (viewsT o P dB ch) (mkT o P dB wt ch) (mkM o P ch) := by
  have sp := h.spec; have rm := h.room
  simp only [clearF, clearT, append_subset] at cD
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := cD
  have bl : (bsOf o ch).length = ch.length := by simp [bsOf]
  have mc : ∀ m ∈ mints ch, cmC o m.2.1 (mintPsi o m.1) m.2.2 ∈ D ∧ (DomainTagNumber.mt, [o.num m.1]) ∈ D := fun m a => by
    refine ⟨?_, c6 (mem_map_of_mem a)⟩
    obtain ⟨l, ml, a⟩ := mem_flatMap.1 a
    refine c3 (mem_flatMap.2 ⟨_, mem_map_of_mem ml, mem_append_right _ (mem_flatMap.2 ⟨.mints (l.2.map (mIn o)), ?_, mem_append_right _ (mem_map_of_mem (mem_map_of_mem (f := mIn o) a))⟩)⟩)
    unfold mems; split
    · next e => simp only [Bool.and_eq_true, List.isEmpty_iff] at e; rw [e.2] at a; cases a
    · exact .head _
  refine ⟨fun z m => ?_, ⟨_, sp.run⟩, ?_, fun t b q y my => ?_, fun x m => ?_, ?_, ?_, ?_, fun z m _ q => c4 (mem_flatMap.2 ⟨_, mem_range.2 (mkT_t m), q⟩), fun n => append_subset.2 ⟨fun y m => c2 (mem_flatMap.2
      ⟨min n (bsOf o ch).length, mem_range.2 (by omega), by rwa [← take_eq_take_min]⟩), fun y m => let ⟨b, mb, m⟩ := mem_flatMap.1 m; c3 (mem_flatMap.2 ⟨b, mem_of_mem_take mb, m⟩)⟩,
    by have := sp.room; rw [sp.n, viewsT_len] at this; omega, rm, nl, fun n => (trees_sub _ n).trans c7, fun n t i hh hi => (pathShadow_sub hh hi (rm _ ?_)).trans ((trees_sub _ n).trans c7)⟩
  · have hd : hdC o z.b.toHd ⊆ D := fun _ q => c5 (mem_flatMap.2 ⟨_, mkT_b (P := P) (dB := dB) (wt := wt) ▸ mem_map_of_mem m, q⟩)
    obtain ⟨l, r, e, q⟩ := mem_mkT m
    obtain ⟨y, my, rfl⟩ := mem_map.1 q
    obtain ⟨b, le⟩ := (h.blk e).2 y my
    have key : ∀ k < y.1.As.length, let v := (wt r.length y k).v o P dB; let Q := F.at' r.length; let G := upH Hs (F.h r.length)
        (VOkT o Q G D dB (y.1.vpub o Q (zero o) k) v ∧ v.shape Q G = true ∧ callsV (F.N r.length).sc (y.1.vpub o Q (zero o) k) v ⊆ D ∧ v.e = y.1.x) ∧
        ∃ n ≤ r.length, n ≤ (viewsT o P dB ch).length ∧ P.x n = y.1.x.toNat ∧ v.rt = rtX o P false dB P.dH ((bsOf o ch).take n) ∧
          (∃ sn, Run o P Hs ((viewsT o P dB ch).take n) sn ∧ v.hr = Hs.root o sn) ∧ ancC o v.e (r2 o P ((lvOf o (bsOf o ch)).take n)) v.hr v.sp ∈ D := fun k l' => by
      obtain ⟨ok, cs, _⟩ := w l r e y my k l'
      generalize wt r.length y k = x at ok cs
      simp only [cellOk, Bool.and_eq_true, Option.any_eq_true] at ok; simp only [cellCT, append_subset] at cs
      obtain ⟨⟨⟨⟨a, ua, va⟩, sh⟩, pt⟩, _⟩ := ok; obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, _⟩, d5⟩ := cs
      obtain ⟨ea, vo⟩ := Vt_ok (D := D) (dB := dB) (F.ok r.length).on va fun q mq on s => by
        simp only [CW.v, zip_map_right] at mq; replace mq := mem_map.1 mq; obtain ⟨q, mq, rfl⟩ := mq
        have := all_eq_true.1 pt q mq
        rw [show q.1.1 = true from on, show q.2.1.sp = true from s] at this
        simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
        exact ⟨q.2.2, this.1.1, fun y m => d3 (mem_flatMap.2 ⟨q.2, mem_filter.2 ⟨(of_mem_zip mq).2, s⟩, m⟩), by simp [tie]⟩
      obtain ⟨n, a1, a2, a3, a4, sn, a5, a6⟩ := anc_T (bs := bsOf o ch) (dB := dB) (v := x.v o (F.at' r.length) dB) (cx c r.length) (sp.up (F.at' r.length) (upH Hs (F.h r.length))).anc (sp.n ▸ sp.room) c1 (by simp only [viewsT, bsOf, map_map]; rfl) b le (ea ▸ ua) d1 (d2 (by simp [callsV]))
      exact ⟨⟨⟨vo.1, vo.2, vo.3, vo.4, vo.5, vo.6, vo.7, vo.8, vo.9, vo.10, vo.11, vo.12, vo.13⟩, sh, d2, vo.xe⟩, n, a1, a2, a3.trans (congrArg _ vo.xe), a4, ⟨sn, Run.down a5, a6⟩,
        d5 (mem_map.2 ⟨n, mem_range.2 (by rw [viewsT_len] at a2; simp [lvOf, bl]; omega), rfl⟩)⟩
    refine ⟨⟨b.count, b.nodup, b.vbal, b.short, hd, fun k l' => (key k l').1, fun k l' => ?_⟩, fun k l' => (key k l').2⟩
    obtain ⟨ok, cs, sg⟩ := w l r e y my k l'
    simp only [cellOk, Bool.and_eq_true] at ok; simp only [cellCT, append_subset] at cs
    exact ⟨S_ok (F.ok r.length).on ok.2, cs.1.2, sg⟩
  case refine_3 =>
    obtain ⟨l, r, e, rfl, rfl⟩ := at_bs q; obtain ⟨s1, s2, _⟩ := sub_mk (o := o) (P := P) (dB := dB) (wt := wt) e
    unfold mems at my; split at my; cases my
    cases my with
    | head => exact fun x m => let ⟨a, ma, e⟩ := mem_map.1 m; ⟨_, s2 a ma, e ▸ rfl⟩
    | tail _ my =>
      obtain ⟨k, mk, rfl⟩ := mem_map.1 my
      exact fun x m => let ⟨a, ma, e⟩ := mem_map.1 m; ⟨_, s1 (mem_map_of_mem (mem_flatten.2 ⟨k, mk, ma⟩)), rfl, e⟩
  case refine_4 =>
    obtain ⟨y, my, e⟩ := mem_map.1 ((mkM_eq (o := o) (P := P) (ch := ch)).1 ▸ mem_map_of_mem (f := fun x : Nat × Mk W => (x.2.psi, x.2.k, x.2.v)) m)
    simp only [Prod.ext_iff] at e; obtain ⟨e1, e2, e3⟩ := e
    exact ⟨e1 ▸ e2 ▸ e3 ▸ (mc y my).1, mkM_eq.2 x m, e3 ▸ (mi.2 y my).1, _, (mc y my).2, e1.symm⟩
  case refine_5 =>
    have := congrArg (map Prod.fst) (mkM_eq (o := o) (P := P) (ch := ch)).1
    rw [map_map, map_map] at this
    exact this ▸ pairwise_map.2 ((pairwise_map.1 mi.1).imp_of_mem fun a b r e =>
      r (c.num _ _ (mi.2 _ a).2 (mi.2 _ b).2 (by simpa using (c.nc.args (mc _ a).2 (mc _ b).2 e).2)))
  case refine_7 => rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkT_b]; exact u
  case refine_8 => rw [getD_eq_getElem?_getD, getElem?_eq_getElem hh]; exact mem_of_mem_take (getElem_mem hh)
  all_goals clear mc c1 c2 c3 c4 c5 c6 c7 mi u w sp rm h bl
  · induction ch with
    | nil => rfl
    | cons l r ih =>
      rw [viewsT_cons, mkT, flatMap_append, actsT_snoc, ih, viewsT_len]; congr 1
      rw [blkT, flatMap_map, viewT, Blk.view, map_flatMap]; simp only [map_map]; rfl
  · induction ch with
    | nil => exact .nil
    | cons l r ih =>
      exact pairwise_append.2 ⟨ih, pairwise_of_forall_mem_list fun a p b q => by rw [blkT_t p, blkT_t q]; exact Nat.le_refl _,
        fun a p b q => by rw [blkT_t q]; exact Nat.le_of_lt (mkT_t p)⟩
end
end LedgerRules.Safe
#print axioms LedgerRules.Safe.linkF
#print axioms LedgerRules.Safe.recordT
#print axioms LedgerRules.Safe.linkT
#print axioms LedgerRules.Safe.ledgerT
#print axioms LedgerRules.Safe.liveT
