import TxidTree.SparseRoot
import LedgerRules.SafeNode
/-! A chain witnessed under the transaction tree, with or without the sparse root, has a shadow (same bodies, base trees) that meets Fam.Ok; so the ledger laws hold. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
/-- the base position checks with [path] deleted -/
def PosT (w : VWit W U Bool) (g : W × W) (p : Po W) : Prop :=
  PosOk o P Hs { w with rt := AppendTrees.climb (nd o DomainTagNumber.nd) (p.leaf (val o) P w.rho w.e).2 p.path } g p
/-- the typed [path]; the base path field only carries the height bits, from which b is read -/
def Typed (D : List (Call W)) (dB : Nat) (w : VWit W U Bool) (p : Po W) : Prop := p.sp = true → ∃ n : NP W,
  n.okB o (dB + P.dH) (p.cm (val o) P w.rho) w.rt = true ∧ n.callsB o (p.cm (val o) P w.rho) ⊆ D ∧ (n.p3.drop dB).map (·.1) = (p.path.drop P.dI).map (·.1)
structure VOkT (D : List (Call W)) (dB : Nat) (x : VPub W U Bool) (w : VWit W U Bool) : Prop where
  link : x.Ap = w.prev.cell (val o) P
  cell : x.A = (w.link (val o) P x).cell (val o) P
  new1 : x.first = true → w.nw = true
  newOk : w.nw = true → w.prev.owed = false
  keep : w.nw = false → w.rho = w.prev.rho
  rho : w.clr (val o) x = true → w.rho = o.H DomainTagNumber.r [w.tr, w.gr]
  clrU : w.cu = true → w.gr = x.u ∧ x.hasU = true
  xe : w.e = x.x
  win : w.e ≤ w.x1
  fee : x.fee ≤ w.cap ∧ w.cap ≤ w.w ∧ w.w ≤ P.MAX
  cmF : x.last = true → x.cmF = cmOf (val o) w.kF x.A (w.w - x.fee)
  pos : ∀ q ∈ x.g.zip w.pos, q.1.1 = true → PosT o P Hs w q.1.2 q.2 ∧ Typed o P D dB w q.2
  hist : P.ok (Hs.chk (val o) w.hr w.e (hin o P x w) w.hist) = true
def np (f : Po W → List (Bool × W)) (p : Po W) : Po W := { p with path := f p }
def rp (r : W) (f : Po W → List (Bool × W)) (w : VWit W U Bool) : VWit W U Bool := { w with rt := r, pos := w.pos.map (np f) }
def sh (r : Nat → W) (f : Nat → Po W → List (Bool × W)) (z : WB W) : WB W := { z with vw := fun k => rp (r k) (f k) (z.vw k) }
def lvOf (bs : List (List (Mem W))) : List (List W) := bs.map (·.flatMap (Mem.leaves o))
/-- i: the sparse root rt on or off -/
def rtX (i : Bool) (dB dH : Nat) (bs : List (List (TxidNoteTree.Mem W))) : W := if i then rtS o P dB dH bs else rtB o P dB dH bs
def NodeX (i : Bool) (D : List (Call W)) (dB dH : Nat) (bs : List (List (TxidNoteTree.Mem W))) : Prop := if i then NodeS o P D dB dH bs else nodeCalls o P dB dH bs ⊆ D
abbrev r2 (lv : List (List W)) : W := AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI lv
variable {o P Hs} {D : List (Call W)} {I : Bool} {dB : Nat} {r : W} {f : Po W → List (Bool × W)} {x : VPub W U Bool} {w : VWit W U Bool}
theorem key_np (hb : ∀ p, (np f p).b (val o) P = p.b (val o) P) (p e) : (np f p).key (val o) P e = p.key (val o) P e := by
  simp only [Pos.key, hb]; rfl
theorem clr_rp : (rp r f w).clr (val o) x = w.clr (val o) x := by
  simp only [VWit.clr, rp, zip_map_right, foldl_map]; rfl
theorem link_rp : (rp r f w).link (val o) P x = w.link (val o) P x := by
  simp only [VWit.link, clr_rp]; simp only [rp, zip_map_right, foldl_map, map_map]; rfl
theorem descs_rp : descs o P x (rp r f w) = descs o P x w := by
  simp only [descs, rp, zip_map_right, map_map]; rfl
theorem hin_rp (hb : ∀ p, (np f p).b (val o) P = p.b (val o) P) : hin o P x (rp r f w) = hin o P x w := by
  simp only [hin, rp, zip_map_right, map_map]; exact map_congr_left fun q _ => by simp only [Function.comp, Prod.map, id, key_np hb]
theorem vok_rp (h : VOkT o P Hs D dB x w) (hb : ∀ p, (np f p).b (val o) P = p.b (val o) P)
    (c : ∀ q ∈ x.g.zip w.pos, q.1.1 = true → (q.2.leaf (val o) P w.rho w.e).1 = true → AppendTrees.climb (nd o DomainTagNumber.nd) (q.2.leaf (val o) P w.rho w.e).2 (f q.2) = r) : VOk o P Hs x (rp r f w) := by
  refine ⟨h.link, by rw [link_rp]; exact h.cell, h.new1, h.newOk, h.keep, fun a => h.rho (by rwa [clr_rp] at a), h.clrU, h.xe, h.win, h.fee, h.cmF, fun q m on => ?_, by rw [hin_rp hb]; exact h.hist⟩
  simp only [rp, zip_map_right] at m
  replace m := mem_map.1 m; obtain ⟨q, m, rfl⟩ := m
  have a := (h.pos q m on).1
  refine ⟨?_, ?_, c q m on, a.clr, a.rng, a.kind⟩
  · rw [show (Prod.map id (np f) q).1.2.1 = _ from a.g0]; simp only [Pos.g0, Prod.map, key_np hb]; rfl
  · rw [show (Prod.map id (np f) q).1.2.2 = _ from a.g1]; simp only [Pos.g1, Prod.map, key_np hb]; rfl
theorem calls_rp {N : SC o P Hs} (h : callsV N x w ⊆ D) (hb : ∀ p, (np f p).b (val o) P = p.b (val o) P) (a : ancC o w.e r w.hr w.sp ∈ D)
    (c : ∀ p ∈ w.pos, climbC o DomainTagNumber.nd (p.leaf (val o) P w.rho w.e).2 (f p) ⊆ D) : callsV N x (rp r f w) ⊆ D := by
  simp only [callsV, link_rp, descs_rp, hin_rp hb, append_subset, cons_subset] at h ⊢
  obtain ⟨⟨⟨⟨⟨_, h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨⟨⟨⟨⟨a, ?_, h2⟩, h3⟩, h4⟩, fun y m => ?_⟩, h6⟩
  · simp only [rp, map_map]; exact h1
  obtain ⟨p', mq, m⟩ := mem_flatMap.1 m
  obtain ⟨p, mp, rfl⟩ := mem_map.1 mq
  have g : ∀ y, _ → y ∈ D := fun y m => h5 (mem_flatMap.2 ⟨p, mp, m⟩)
  simp only [key_np hb, mem_append] at m g
  rcases m with (m | m) | m
  · exact g y (.inl (.inl m))
  · exact c p mp m
  · exact g y (.inr m)
/-- a typed path has a twin in the base form with the same birth -/
theorem twin (nc : NC o.H (zero o) D) {Q : Par} {bs} (e1 : Q.lgE = P.lgE) (N : NodeX o Q I D dB P.dH bs) (len : bs.length ≤ 2^P.dH) (room : ∀ l ∈ lvOf o bs, l.length ≤ 2^P.dI) {p : Po W}
    (rt : w.rt = rtX o Q I dB P.dH bs) (t : Typed o P D dB w p) (s : p.sp = true) (c : posC o P w.rho p ⊆ D) : ∃ h i, h < (lvOf o bs).length ∧ i < ((lvOf o bs).getD h []).length ∧
      ((lvOf o bs).getD h []).getD i (zero o) = p.cm (val o) P w.rho ∧ let q := AppendTrees.path2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lvOf o bs) h i
      AppendTrees.climb (nd o DomainTagNumber.nd) (p.cm (val o) P w.rho) q = r2 o P (lvOf o bs) ∧ ({ p with path := q } : Po W).b (val o) P = p.b (val o) P := by
  obtain ⟨n, k, cs, e⟩ := t s
  obtain ⟨h, b, q, m, u⟩ : ∃ h b, bs[h]? = some b ∧ p.cm (val o) P w.rho ∈ b.flatMap (Mem.leaves o) ∧ ofBits ((n.p3.drop (dB + Q.lgE)).map (·.1)) = h / 2^Q.lgE := by
    rw [rt] at k; cases I
    · exact pathB_sound (P := Q) (n := n) nc N (c (.head _)) cs k
    · exact pathS_sound (P := Q) (n := n) nc N (c (.head _)) cs k
  obtain ⟨i, hi, ei⟩ := getElem_of_mem m
  have hh : h < bs.length := (List.getElem?_eq_some_iff.1 q).1
  have g : (lvOf o bs).getD h [] = b.flatMap (Mem.leaves o) := by simp [lvOf, getD_eq_getElem?_getD, q]
  have cI : i < 2^P.dI := Nat.lt_of_lt_of_le hi (room _ (mem_map.2 ⟨b, mem_of_getElem? q, rfl⟩))
  have cH : h < 2^P.dH := Nat.lt_of_lt_of_le hh len
  have l : ((lvOf o bs).getD h []).getD i (zero o) = p.cm (val o) P w.rho := by rw [g, getD_eq_getElem?_getD, getElem?_eq_getElem hi, ei]; rfl
  refine ⟨h, i, by simpa [lvOf] using hh, g ▸ hi, l, l ▸ AppendTrees.climb_path2 _ _ _ _ _ h i (by simpa [lvOf] using hh) (g ▸ hi) cH cI, ?_⟩
  show UInt64.ofNat (ofBits _) = UInt64.ofNat (ofBits _); congr 1
  have a : (p.path.drop (P.dI + P.lgE)).map (·.1) = (n.p3.drop (dB + Q.lgE)).map (·.1) := by
    rw [e1, ← drop_drop, ← drop_drop, map_drop, ← e, ← map_drop]
  rw [a, u, ofBits_idx, idx_drop, AppendTrees.idx_path2 _ _ _ _ _ h i cH cI, e1, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt cI, Nat.zero_add]
variable {Au : Auth} in
variable (Au) in
structure BOkT (N : Slot o P Hs) (Sg : W × W → Prop) (D : List (Call W)) (dB : Nat) (z : WB W) : Prop where
  count : 0 < z.b.n.toNat ∧ z.b.n.toNat ≤ P.maxN ∧ z.b.pairs.length = z.b.n.toNat ∧ z.c = P.cells z.b.n.toNat
  nodup : (z.b.cmF :: z.b.pairs.flatMap fun g => [g.1, g.2]).Nodup
  vbal : z.b.vbal ≤ P.MAX ∨ 0 - z.b.vbal ≤ P.MAX
  short : z.b.short = true
  hd : hdC o z.b.toHd ⊆ D
  v : ∀ k < z.c, VOkT o P Hs D dB (z.x o P k) (z.vw k) ∧ (z.vw k).shape P Hs = true ∧ callsV N.sc (z.x o P k) (z.vw k) ⊆ D ∧ (z.vw k).e = z.b.x
  s : ∀ k < z.c, SOk o P Au (z.b.spub o P k) (z.sw k) ∧ callsS o P (z.b.spub o P k) (z.sw k) ⊆ D ∧ Sg ((z.sw k).au, (z.sw k).msg (val o) P (z.b.spub o P k))
variable (o P Hs) in
/-- anchored under typed paths, with or without the sparse root: rt is the tree of members, sparse if I; the last clause lists the shadow's anchor call -/
def AnchT (D : List (Call W)) (I : Bool) (dB : Nat) (bs : List (List (Mem W))) (vs : List (View W)) (z : WB W) : Prop :=
  ∀ k < z.c, ∃ n ≤ z.t, n ≤ vs.length ∧ P.x n = z.b.x.toNat ∧ (z.vw k).rt = rtX o P I dB P.dH (bs.take n) ∧
    (∃ sn, Run o P Hs (vs.take n) sn ∧ (z.vw k).hr = Hs.root o sn) ∧ ancC o (z.vw k).e (r2 o P ((lvOf o bs).take n)) (z.vw k).hr (z.vw k).sp ∈ D
/-- an accepted chain under typed paths, with or without the sparse root; P.dI is only the shadow's depth. tree, paths: the shadow's public calls -/
structure OkT (F : Fam o P Hs) (Sg : W × W → Prop) (D : List (Call W)) (I : Bool) (dB : Nat) (bs : List (List (Mem W))) (vs : List (View W)) (Z : List (WB W)) (M : List (Nat × Mk W)) : Prop where
  body : ∀ z ∈ Z, BOkT (F.Au z.t) (F.N z.t) Sg D dB z ∧ AnchT o P Hs D I dB bs vs z
  run : ∃ s, Run o P Hs vs s
  actsT : actsT vs = Z.flatMap fun z => z.b.pairs.map (z.t, z.b.x.toNat, ·)
  mem : ∀ (h : Nat) (b : List (TxidNoteTree.Mem W)), bs[h]? = some b → ∀ y ∈ b, match y with
    | .stamp l => ∀ u ∈ l, ∃ z ∈ Z, z.t = h ∧ z.b = u | .mints cs => ∀ c ∈ cs, ∃ n, (h, n) ∈ M ∧ n.cm o = o.H DomainTagNumber.cm c
  mint : ∀ m ∈ M, cmC o m.2.k m.2.psi m.2.v ∈ D ∧ m.2.b = m.1 / P.E ∧ m.2.v ≤ P.MAX ∧ Tag o D DomainTagNumber.mt m.2.psi
  mintN : (M.map (·.2.psi)).Nodup
  sorted : Z.Pairwise fun y z => y.t ≤ z.t
  coins : Z.Pairwise fun y z => y.b.coin ≠ 0 → y.b.coin ≠ z.b.coin
  file : ∀ z ∈ Z, (F.N z.t).fileC vs ⊆ D
  node : ∀ n, NodeX o P I D dB P.dH (bs.take n)
  len : bs.length ≤ 2^P.dH
  room : ∀ l ∈ lvOf o bs, l.length ≤ 2^P.dI
  noLeaf : ∀ t h e r, ((F.at' t).vt.leaf (val o) h e r).1 = false
  tree : ∀ n, tree2C o (zero o) DomainTagNumber.nd P.dH P.dI ((lvOf o bs).take n) ⊆ D
  paths : ∀ n h i, h < ((lvOf o bs).take n).length → i < (((lvOf o bs).take n).getD h []).length → climbC o DomainTagNumber.nd ((((lvOf o bs).take n).getD h []).getD i (zero o))
    (AppendTrees.path2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI ((lvOf o bs).take n) h i) ⊆ D
variable {F : Fam o P Hs} {Sg : W × W → Prop} {bs : List (List (Mem W))} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)}
theorem OkT.cell (nc : NC o.H (zero o) D) (H : OkT F Sg D I dB bs vs Z M) {z} (mz : z ∈ Z) (k) : ∃ g : W × (Po W → List (Bool × W)), k < z.c → let w := rp g.1 g.2 (z.vw k)
    (VOk o (F.at' z.t) (upH Hs (F.h z.t)) (z.x o (F.at' z.t) k) w ∧ w.shape (F.at' z.t) (upH Hs (F.h z.t)) = true ∧ callsV (F.N z.t).sc (z.x o (F.at' z.t) k) w ⊆ D ∧ w.e = z.b.x) ∧
    ∃ n ≤ z.t, n ≤ vs.length ∧ P.x n = z.b.x.toNat ∧ w.rt = r2 o P ((lvOf o bs).take n) ∧ ∃ sn, Run o P Hs (vs.take n) sn ∧ w.hr = Hs.root o sn := by
  by_cases l : k < z.c; rotate_left; exact ⟨(zero o, fun _ => []), fun a => (l a).elim⟩
  obtain ⟨B, A⟩ := H.body z mz; obtain ⟨v, s, c, e⟩ := B.v k l; obtain ⟨n, a1, a2, a3, rt, a4, an⟩ := A k l
  generalize z.vw k = w at *; generalize z.x o (F.at' z.t) k = x at *
  have lv : lvOf o (bs.take n) = (lvOf o bs).take n := map_take ..
  have c' := c; simp only [callsV, append_subset] at c'
  have cp : ∀ p ∈ w.pos, ∀ y, _ → y ∈ D := fun p mp y m => c'.1.2 (mem_flatMap.2 ⟨p, mp, m⟩)
  simp only [VWit.shape, Bool.and_eq_true, all_eq_true, beq_iff_eq] at s
  have : ∀ p : Po W, ∃ q, ({ p with path := q } : Po W).b (val o) (F.at' z.t) = p.b (val o) (F.at' z.t) ∧ (p ∈ w.pos → q.length = P.dI + P.dH ∧ climbC o DomainTagNumber.nd (p.leaf (val o) (F.at' z.t) w.rho w.e).2 q ⊆ D) ∧
      ∀ g, (g, p) ∈ x.g.zip w.pos → g.1 = true → (p.leaf (val o) (F.at' z.t) w.rho w.e).1 = true → AppendTrees.climb (nd o DomainTagNumber.nd) (p.leaf (val o) (F.at' z.t) w.rho w.e).2 q = r2 o P ((lvOf o bs).take n) := fun p => by
    by_cases u : ∃ g, (g, p) ∈ x.g.zip w.pos ∧ g.1 = true ∧ (p.leaf (val o) (F.at' z.t) w.rho w.e).1 = true
    · obtain ⟨g, m, on, lf⟩ := u; obtain ⟨a, t⟩ := v.pos _ m on
      have sp : p.sp = true := by simp only [Pos.leaf, H.noLeaf] at lf; simpa [val] using lf
      have nv : p.isV (val o) (F.at' z.t) = false := by cases q : p.isV (val o) (F.at' z.t); rfl; have := (a.kind q).1; simp only [] at this; rw [sp] at this; cases this
      have lc : (p.leaf (val o) (F.at' z.t) w.rho w.e).2 = p.cm (val o) (F.at' z.t) w.rho := by simp only [Pos.leaf, nv]; rfl
      obtain ⟨h, i, hh, hi, ei, cl, b⟩ := twin (P := F.at' z.t) (Q := P) nc rfl (H.node n) (Nat.le_trans (length_take_le' ..) H.len) (fun l m => H.room l (mem_of_mem_take (lv ▸ m))) rt t sp
        fun y m' => cp p (of_mem_zip m).2 y (by simp [m'])
      rw [lv] at hh hi ei cl b
      exact ⟨_, b, fun _ => ⟨by simp [AppendTrees.path2]; rfl, by rw [lc, ← ei]; exact H.paths n h i hh hi⟩, fun _ _ _ _ => lc ▸ cl⟩
    · exact ⟨p.path, rfl, fun m => ⟨(s.1.2 p m).1, fun y m' => cp p m y (by simp [m'])⟩, fun g a b c => (u ⟨g, a, b, c⟩).elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice this
  refine ⟨(r2 o P ((lvOf o bs).take n), f), fun _ => ⟨⟨vok_rp v (fun p => (hf p).1) fun q m => (hf q.2).2.2 q.1 m, ?_, calls_rp c (fun p => (hf p).1) an fun p m => ((hf p).2.1 m).2, e⟩, n, a1, a2, a3, rfl, a4⟩⟩
  simp only [VWit.shape, rp, Bool.and_eq_true, all_eq_true, beq_iff_eq, length_map, mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨⟨s.1.1, fun p m => ⟨((hf p).2.1 m).1, (s.1.2 p m).2⟩⟩, s.2⟩
/-- the shadow differs in rt and paths only, and is a chain of the base form -/
theorem OkT.shadow (nc : NC o.H (zero o) D) (H : OkT F Sg D I dB bs vs Z M) : ∃ (R : WB W → Nat → W) (G : WB W → Nat → Po W → List (Bool × W)), F.Ok Sg D (lvOf o bs) vs (Z.map fun z => sh (R z) (G z) z) M := by
  have : ∀ z : WB W, ∃ g : Nat → W × (Po W → List (Bool × W)), z ∈ Z → F.B Sg D (sh (fun k => (g k).1) (fun k => (g k).2) z) ∧ Anch o P Hs (lvOf o bs) vs (sh (fun k => (g k).1) (fun k => (g k).2) z) := fun z => by
    by_cases m : z ∈ Z; rotate_left; exact ⟨fun _ => (zero o, fun _ => []), fun a => (m a).elim⟩
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice (H.cell nc m); have B := (H.body z m).1
    exact ⟨g, fun _ => ⟨⟨B.count, B.nodup, B.vbal, B.short, B.hd, fun k l => (hg k l).1, B.s⟩, fun k l => (hg k l).2⟩⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice this
  refine ⟨fun z k => (g z k).1, fun z k => (g z k).2, fun z m => ?_, H.run, by rw [H.actsT, flatMap_map]; rfl, fun h l e y m => ?_, H.mint, H.mintN, pairwise_map.2 H.sorted, pairwise_map.2 H.coins, H.tree, fun z m => ?_⟩
  · replace m := mem_map.1 m; obtain ⟨z, m, rfl⟩ := m; exact hg z m
  · simp only [lvOf, getElem?_map, Option.map_eq_some_iff] at e; obtain ⟨b, q, rfl⟩ := e
    obtain ⟨u, mu, m⟩ := mem_flatMap.1 m; have := H.mem h b q u mu
    cases u with
    | stamp l => obtain ⟨a, ma, m⟩ := mem_flatMap.1 m; obtain ⟨z, mz, t, rfl⟩ := this a ma; exact .inl ⟨_, mem_map_of_mem mz, t, m⟩
    | mints cs => obtain ⟨a, ma, rfl⟩ := mem_map.1 m; exact .inr (this a ma)
  · replace m := mem_map.1 m; obtain ⟨z, m, rfl⟩ := m; exact H.file z m
def er (a : AP W) : AP W := { a with p := { a.p with path := [] } }
variable {R : Nat → W} {G : Nat → Po W → List (Bool × W)} {z : WB W}
theorem aps_sh : ((sh R G z).aps o P).map er = (z.aps o P).map er := by
  simp only [WB.aps, map_flatMap]; congr 1; funext k
  simp only [WB.cell, sh, rp, zip_map_right, filterMap_map, map_filterMap]; congr 1; funext q
  obtain ⟨⟨b, g⟩, p⟩ := q; cases b <;> rfl
theorem fil_sh {π : AP W → Bool} {α} {φ : AP W → α} (a : π = π ∘ er) (b : φ = φ ∘ er) : (((sh R G z).aps o P).filter π).map φ = ((z.aps o P).filter π).map φ := by
  rw [a, b, ← map_map, ← map_map, ← filter_map, ← filter_map, aps_sh]
theorem mks_sh : (sh R G z).mks o P = z.mks o P := by
  unfold WB.mks WB.outs; rw [show (sh R G z).omk o P = z.omk o P from rfl, fil_sh rfl rfl]; rfl
/-- the moves that the games read are the same -/
theorem mv_sh : (sh R G z).mv o P = z.mv o P := by
  unfold WB.mv WB.sps WB.outs; rw [fil_sh rfl rfl, fil_sh rfl rfl]; rfl
/-- supply, one spend, one psi, one run of a txid, under typed paths, with or without the sparse root -/
theorem OkT.ledger (c : Cx o P D) (H : OkT F Sg D I dB bs vs Z M) : F.Ledger Z M := by
  obtain ⟨R, G, h⟩ := H.shadow c.nc; have L := h.ledger c
  have s : ∀ {α : Type} (φ : AP W → α), φ = φ ∘ er → ∀ z, (F.sps (sh (R z) (G z) z)).map φ = (F.sps z).map φ := fun φ e z => fil_sh rfl e
  have S : ∀ {α : Type} (φ : AP W → α), φ = φ ∘ er → ((Z.map fun z => sh (R z) (G z) z).flatMap F.sps).map φ = (Z.flatMap F.sps).map φ := fun φ e => by
    simp only [flatMap_map, map_flatMap, s φ e]
  have k : ∀ z, F.mks (sh (R z) (G z) z) = F.mks z := fun z => mks_sh
  have K : (Z.map fun z => sh (R z) (G z) z).flatMap F.mks = Z.flatMap F.mks := by simp only [flatMap_map, k]
  refine ⟨fun z m => ?_, fun z m a ma => ?_, S (·.cm o P) rfl ▸ L.oneSpend, S (·.mkk o P) rfl ▸ L.oneKey, K ▸ L.oneBirth, K ▸ L.onePsi, ?_, ?_⟩
  · have := L.balance _ (mem_map_of_mem m); rwa [s (·.p.v.toNat) rfl, k] at this
  · have : er a ∈ (F.sps (sh (R z) (G z) z)).map er := by rw [s er rfl]; exact mem_map_of_mem ma
    obtain ⟨a', m', e⟩ := mem_map.1 this
    obtain ⟨t, l, n, mn, e1, e2⟩ := L.born _ (mem_map_of_mem m) a' m'
    refine ⟨t, l, n, mn.imp_left fun ⟨y, my, q⟩ => ?_, e1.trans (congrArg (·.cm o P) e), e2.trans (congrArg (·.p.v) e)⟩
    replace my := mem_map.1 my; obtain ⟨y, my, rfl⟩ := my; exact ⟨y, my, q.1, k y ▸ q.2⟩
  · have := L.oneTx; rwa [map_map] at this
  · have := L.supply; rwa [K, S (·.cm o P) rfl, map_map] at this
end LedgerRules.Safe
#print axioms LedgerRules.Safe.OkT.ledger
#print axioms LedgerRules.Safe.mv_sh
#print axioms LedgerRules.Safe.OkT.shadow
