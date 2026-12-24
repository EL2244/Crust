import SeedRecovery.ExtraLeafBase
/-! From the node (apply with native leaves = mints, then the extra leaves) and witnesses to OkX and IX. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} (F : Fam o P Hs) {Sg : W × W → Prop} {D : List (Call W)}
/-- blocks as the node applies them, newest first -/
def mbX (o : Ops W) (ex : Nat → List W) : List (Blk W × List (Mt W)) → List (MB W)
  | [] => [] | l :: r => (l.1, l.2.map (mintCm o) ++ ex r.length) :: mbX o ex r
def mkZB (lk : Nat → Look W) : List (Blk W × List (Mt W)) → List (List (WB W))
  | [] => [] | l :: r => mkZB lk r ++ [blkZ o (F.at' r.length) (l.1, lk r.length, 0) r.length]
/-- bodies by block, oldest first -/
def blocks (ch : List (Blk W × List (Mt W))) : List (List (Body W)) := ch.reverse.map (·.1.flatten.map (·.1))
def clearX (ex : Nat → List W) (ch : List (Blk W × List (Mt W))) : List (Call W) :=
  ancsC o P (archS o P Hs F.sch (mbX o ex ch)).ancs ++ treesC o P (leavesM (mbX o ex ch)) ++
  ((range ch.length).flatMap fun t => (F.N t).fileC (viewsM o P (mbX o ex ch))).eraseDups ++ (bodies (ch.map (·.1))).flatMap (hdC o ·.toHd) ++
  (mints ch).flatMap fun m => [cmC o m.2.1 (mintPsi o m.1) m.2.2, (DomainTagNumber.mt, [o.num m.1])]
variable {F} {lk : Nat → Look W} {ch : List (Blk W × List (Mt W))} {ex : Nat → List W}
@[simp] theorem mbX_len : (mbX o ex ch).length = ch.length := by induction ch <;> simp_all [mbX]
theorem mbX_app (p) : ∃ q, mbX o ex (p ++ ch) = q ++ mbX o ex ch := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons a p ih => obtain ⟨q, e⟩ := ih; exact ⟨_ :: q, by rw [cons_append, mbX, e]; rfl⟩
theorem mkZB_eq : (mkZB F lk ch).flatten = F.mkZ lk ch ∧ chOf (mkZB F lk ch) = blocks ch ∧ (mkZB F lk ch).length = ch.length ∧ Lay (mkZB F lk ch) := by
  induction ch with
  | nil => exact ⟨rfl, rfl, rfl, nofun⟩
  | cons l r ih =>
    obtain ⟨a, b, c, d⟩ := ih
    refine ⟨by simp [mkZB, Fam.mkZ, a], ?_, by simp [mkZB, c], fun t x e z m => ?_⟩
    · simp only [chOf, blocks] at b; simp only [chOf, blocks, mkZB, map_append, b, reverse_cons, map_cons, map_nil, blkZ, map_map]; rfl
    · rw [mkZB, getElem?_append] at e; split at e
      · exact d t x e z m
      · have := (List.getElem?_eq_some_iff.1 e).1; cases mem_singleton.1 (mem_of_getElem? e); rw [blkZ_t m]; simp at this; omega
theorem lv_at {l r} (e : l :: r <:+ ch) : (leavesM (mbX o ex ch))[r.length]? = some (l.1.leaves ++ (l.2.map (mintCm o) ++ ex r.length)) := by
  obtain ⟨p, rfl⟩ := e; obtain ⟨q, e⟩ := mbX_app (o := o) (ex := ex) (ch := l :: r) p
  simp [e, leavesM, mbX, -map_reverse]
theorem at_lv {h x} (e : (leavesM (mbX o ex ch))[h]? = some x) : ∃ l r, l :: r <:+ ch ∧ r.length = h ∧ x = l.1.leaves ++ (l.2.map (mintCm o) ++ ex h) := by
  have lt : h < ch.length := by simpa [leavesM] using (List.getElem?_eq_some_iff.1 e).1
  have s : ch[ch.length - 1 - h] :: ch.drop (ch.length - 1 - h + 1) <:+ ch := by rw [← drop_eq_getElem_cons]; exact drop_suffix ..
  have n : (ch.drop (ch.length - 1 - h + 1)).length = h := by simp; omega
  have := lv_at (o := o) (ex := ex) s; rw [n, e] at this
  exact ⟨_, _, s, n, Option.some.inj this⟩
theorem sub_mk {l r} (e : l :: r <:+ ch) : blkZ o (F.at' r.length) (l.1, lk r.length, 0) r.length ⊆ F.mkZ lk ch ∧
    ∀ m ∈ l.2, (r.length, ⟨m.2.1, mintPsi o m.1, m.2.2, r.length / P.E⟩) ∈ mkM o P ch := by
  obtain ⟨p, rfl⟩ := e
  induction p with
  | nil => exact ⟨subset_append_right .., fun _ m => mem_append_right _ (mem_map_of_mem m)⟩
  | cons a p ih => exact ⟨ih.1.trans (subset_append_left ..), fun _ m => mem_append_left _ (ih.2 _ m)⟩
theorem linkX (c : Cx o P D) {s} (h : ChainS o P Hs F.sch (mbX o ex ch) s) (cD : clearX F ex ch ⊆ D) (xt : ∀ h < ch.length, ∀ y ∈ ex h, Tag o D tlx y)
    (w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Wd (F.Au r.length) (F.N r.length) Sg D (lk r.length) f)
    (u : OneUse (ch.map (·.1))) (mi : ((mints ch).map (·.1)).Nodup ∧ ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) :
    F.OkX Sg D (leavesM (mbX o ex ch)) (viewsM o P (mbX o ex ch)) (F.mkZ lk ch) (mkM o P ch) ex := by
  simp only [clearX, append_subset] at cD
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := cD
  have mc : ∀ m ∈ mints ch, cmC o m.2.1 (mintPsi o m.1) m.2.2 ∈ D ∧ (DomainTagNumber.mt, [o.num m.1]) ∈ D := fun m a =>
    ⟨c5 (mem_flatMap.2 ⟨m, a, .head _⟩), c5 (mem_flatMap.2 ⟨m, a, .tail _ (.head _)⟩)⟩
  have key : ∀ z ∈ F.mkZ lk ch, (F.B Sg D z ∧ Anch o P Hs (leavesM (mbX o ex ch)) (viewsM o P (mbX o ex ch)) z) ∧ (z.b.till = 0 ∨ z.t ≤ z.b.till.toNat) ∧
      z.t / P.E ≤ z.b.x.toNat + 1 ∧ ∃ l, (leavesM (mbX o ex ch))[z.t]? = some l ∧ z.b.leaves ⊆ l := fun z m => by
    have hd : hdC o z.b.toHd ⊆ D := fun _ q => c4 (mem_flatMap.2 ⟨_, Fam.mkZ_b (F := F) (lk := lk) ▸ mem_map_of_mem m, q⟩)
    obtain ⟨p, l, r, e, q⟩ := Fam.mem_mkZ m
    obtain ⟨y, my, _, rfl⟩ := mem_blkZ q
    obtain ⟨p1, e1⟩ := mbX_app (o := o) (ex := ex) (ch := l :: r) p
    obtain ⟨p2, e2⟩ := mbX_app (o := o) (ex := ex) (ch := r) (p ++ [l])
    rw [← e] at e1; rw [append_assoc, singleton_append, ← e] at e2
    obtain ⟨_, k, _⟩ := ChainS.suffix (e1 ▸ h)
    obtain ⟨_, _, t, pf⟩ := ChainS.suffix (e2 ▸ h)
    cases k with
    | cons c0 a =>
      have b := c0.body F.sch_ok a y my
      have sp := h.spec F.sch_ok (F.at' r.length) (upH Hs (F.h r.length))
      obtain ⟨an, k1, k2⟩ := b.known
      have le := (c0.spec F.sch_ok P Hs).anc.le k1
      simp only [viewsM, length_map, length_reverse, mbX_len] at b k2 le
      obtain ⟨g1, g2⟩ := wb_ok (lv := leavesM (mbX o ex ch)) (id := 0) (cx c r.length) sp.anc (sp.n ▸ sp.room) c1
        (by simp only [viewsM, leavesM, map_map]; rfl) { b with known := ⟨an, by
          rw [e2, ← pf, getElem?_append_left (List.getElem?_eq_some_iff.1 k1).1, k1], k2⟩ } le hd (w l r ⟨p, e.symm⟩ y my)
      refine ⟨⟨g1, fun k lt => let ⟨n, a, b, d, e, sn, r, q⟩ := g2 k lt; ⟨n, a, b, d, e, sn, Run.down r, q⟩⟩, b.expiry, ?_, _, lv_at ⟨p, e.symm⟩,
        fun _ a => mem_append_left _ (mem_flatMap.2 ⟨y, my, a⟩)⟩
      have a1 : Hs.exp y.1.x.toNat + _ + 1 = (y.1.x.toNat + 2) * P.E := (F.N r.length).exp.2 y.1.x.toNat
      have a2 : r.length ≤ Hs.exp y.1.x.toNat := b.age
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul P.E_pos).2 (by show r.length < (y.1.x.toNat + 2) * P.E; omega))
  refine ⟨⟨fun z m => (key z m).1, ⟨_, (h.spec F.sch_ok P Hs).run⟩, ?_, fun i x e y m => ?_, fun i l => xt i (by simpa [leavesM] using l), fun x m => ?_, ?_, ?_, ?_,
    fun n => (trees_sub _ n).trans c2, fun z m _ q => c3 (mem_eraseDups.2 (mem_flatMap.2 ⟨_, mem_range.2 (Fam.mkZ_t m), q⟩)), fun z m => (key z m).2.1, fun z m => (key z m).2.2.1⟩,
    fun z m => (key z m).2.2.2, fun i x e => ?_, ?_, h.arch.2.2 ▸ (archS_ok F.sch_ok _ P Hs).room⟩
  case refine_2 =>
    obtain ⟨l, r, s, rfl, rfl⟩ := at_lv e; obtain ⟨s1, s2⟩ := sub_mk (F := F) (lk := lk) s
    exact (mem_append.1 m).imp (fun m => let ⟨_, a, b⟩ := mem_flatMap.1 m; ⟨_, s1 (mem_map_of_mem a), rfl, b⟩)
      fun m => (mem_append.1 m).imp_left fun m => let ⟨_, a, b⟩ := mem_map.1 m; ⟨_, s2 _ a, b⟩
  case refine_3 =>
    obtain ⟨y, my, e⟩ := mem_map.1 ((mkM_eq (o := o) (P := P) (ch := ch)).1 ▸ mem_map_of_mem (f := fun x : Nat × Mk W => (x.2.psi, x.2.k, x.2.v)) m)
    simp only [Prod.ext_iff] at e; obtain ⟨e1, e2, e3⟩ := e
    exact ⟨e1 ▸ e2 ▸ e3 ▸ (mc y my).1, mkM_eq.2 x m, e3 ▸ (mi.2 y my).1, _, (mc y my).2, e1.symm⟩
  case refine_4 =>
    have := congrArg (map Prod.fst) (mkM_eq (o := o) (P := P) (ch := ch)).1
    rw [map_map, map_map] at this
    exact this ▸ pairwise_map.2 ((pairwise_map.1 mi.1).imp_of_mem fun a b r e =>
      r (c.num _ _ (mi.2 _ a).2 (mi.2 _ b).2 (by simpa using (c.nc.args (mc _ a).2 (mc _ b).2 e).2)))
  case refine_6 => rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), Fam.mkZ_b]; exact u
  case refine_7 => obtain ⟨l, r, s, rfl, rfl⟩ := at_lv e; exact fun _ a => mem_append_right _ (mem_append_right _ a)
  case refine_8 => have := (h.spec F.sch_ok P Hs).room; rw [h.n F.sch_ok] at this; simpa [leavesM] using this
  all_goals clear key mc c1 c2 c3 c4 c5 mi u w h xt
  · induction ch with
    | nil => rfl
    | cons l r ih =>
      rw [Fam.mkZ, flatMap_append, ← ih, blkZ_acts P _ _ (l.2.map (mintCm o) ++ ex r.length)]; simp [viewsM, actsT_snoc, -map_reverse, mbX]
  · induction ch with
    | nil => exact .nil
    | cons l r ih =>
      exact pairwise_append.2 ⟨ih, pairwise_of_forall_mem_list fun a p b q => by rw [blkZ_t p, blkZ_t q]; exact Nat.le_refl _,
        fun a p b q => by rw [blkZ_t q]; exact Nat.le_of_lt (Fam.mkZ_t p)⟩
variable (F D) in
/-- a chain that the node accepts under rule IX; bk: its blocks under the headers -/
structure NodeIX (u : Nat) (ix ln : Nat → W) (bk : List (Bk W)) (ch : List (Blk W × List (Mt W))) : Prop where
  node : ∃ s, ChainS o P Hs F.sch (mbX o (exX o F.at' u ix ln bk) ch) s
  bs : bk.map (·.bs.map (·.1)) = blocks ch
  u0 : 0 < u
  size : ∀ B ∈ bk, B.bs.length < 2 ^ 64 ∧ B.ms.length < 2 ^ 64 ∧ B.nl < 2 ^ 64
  fresh : Fresh ch
  mint : ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256
  calls : clearX F (exX o F.at' u ix ln bk) ch ++ ixC o F.at' u ix ln bk ⊆ D
variable {u ix ln bk} (c : Cx o P D) (n : NodeIX F D u ix ln bk ch)
abbrev lvX (F : Fam o P Hs) (u ix ln bk ch) := leavesM (mbX o (exX o F.at' u ix ln bk) ch)
include c n
theorem NodeIX.link (w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Wd (F.Au r.length) (F.N r.length) Sg D (lk r.length) f) :
    IX F Sg D (lvX F u ix ln bk ch) (viewsM o P (mbX o (exX o F.at' u ix ln bk) ch)) (mkZB F lk ch) (mkM o P ch) u ix ln bk := by
  obtain ⟨a, b, _, d⟩ := mkZB_eq (F := F) (lk := lk) (ch := ch); obtain ⟨k1, k2⟩ := append_subset.1 n.calls; obtain ⟨s, h⟩ := n.node
  have l : bk.length = ch.length := by simpa [blocks] using congrArg length n.bs
  refine ⟨a ▸ linkX c h k1 (fun i lt y m => ?_) w n.fresh.1 ⟨n.fresh.2, n.mint⟩, d, b ▸ n.bs, by simp [leavesM, l], n.u0, n.size, k2⟩
  unfold exX at m; split at m; swap; cases m
  next g => exact ⟨_, k2 (mem_flatMap.2 ⟨(bk[i], i), mem_zipIdx_iff_getElem?.2 (getElem?_eq_getElem _), mem_append_right _ (by simp [g])⟩), mem_singleton.1 m⟩
omit c n in
variable (o D) in
/-- the two rows of the floor rule beside a witness of V -/
def FlrW (P : Par) (g : Nat) : Fact W → Wit W → Prop
  | .v x, .v _ w => ∃ r, r.p.length + g = P.dH ∧ P.ok (flr (val o) x w r) = true ∧ flrC o r ⊆ D
  | _, _ => True
/-- every fact has a witness (with Q): the chain is an IX whose witnesses have Q -/
theorem NodeIX.wit (Q : Nat → Fact W → Wit W → Prop) (cv : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2,
      ∃ w, True1 o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) Sg (f, w) ∧ witC (F.N r.length).sc (f, w) ⊆ D ∧ Q r.length f w) :
    ∃ ZB, chOf ZB = blocks ch ∧ IX F Sg D (lvX F u ix ln bk ch) (viewsM o P (mbX o (exX o F.at' u ix ln bk) ch)) ZB (mkM o P ch) u ix ln bk ∧
      ∀ z ∈ ZB.flatten, ∀ k < z.c, ∃ a ls, Q z.t (.v (z.b.vpub o (F.at' z.t) a k)) (.v ls (z.vw k)) := by
  classical
  let lk : Nat → Look W := fun t f => if h : ∃ w, True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg (f, w) ∧ witC (F.N t).sc (f, w) ⊆ D ∧ Q t f w then some h.choose else none
  have w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Wd (F.Au r.length) (F.N r.length) Sg D (lk r.length) f ∧
      ∀ w, lk r.length f = some w → Q r.length f w := fun l r e y my f mf => by
    have g := cv l r e y my f mf
    exact ⟨⟨_, dif_pos g, g.choose_spec.1.1, g.choose_spec.2.1, g.choose_spec.1.2⟩, fun w e => Option.some.inj ((dif_pos g).symm.trans e) ▸ g.choose_spec.2.2⟩
  refine ⟨_, mkZB_eq.2.1, n.link c fun l r e y my f mf => (w l r e y my f mf).1, fun z m k lt => ?_⟩
  rw [mkZB_eq.1] at m
  obtain ⟨p, l, r, e, q⟩ := Fam.mem_mkZ m; obtain ⟨y, my, _, rfl⟩ := mem_blkZ q
  obtain ⟨a, b⟩ := w l r ⟨p, e.symm⟩ y my _ (mem_facts (F.ok _) lt).1
  obtain ⟨ls, _, g, _⟩ := a.v
  exact ⟨_, ls, b _ g⟩
/-- the end, floor rule and IX: from accepted blocks and witnesses with the floor rule's rows -/
theorem NodeIX.endF {off g} (on : ∀ i, off i = false) (cv : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2,
      ∃ w, True1 o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) Sg (f, w) ∧ witC (F.N r.length).sc (f, w) ⊆ D ∧ FlrW o D (F.at' r.length) g f w) :
    ∃ ins, Facts o P Hs D Sg (F.N 0).nfC (blocks ch) ins ∧ Base o (bsF o P off u) D (bcF o) (blocks ch) (rtOf o P (lvX F u ix ln bk ch)) :=
  let ⟨_, e, I, f⟩ := n.wit c (fun t => FlrW o D (F.at' t) g) cv
  ⟨_, e ▸ I.facts c, e ▸ I.baseF c on fun z m k lt => let ⟨_, _, h⟩ := f z m k lt; h⟩
/-- the end, pin rule and IX: Pin is the node's test on each mined body -/
theorem NodeIX.endP {off back} (on : ∀ i, off i = false) (cv : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2,
      ∃ w, True1 o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) Sg (f, w) ∧ witC (F.N r.length).sc (f, w) ⊆ D)
    (pin : ∀ z : WB W, (∃ i, At (blocks ch) z.t i z.b) → Pin o P D back (lvX F u ix ln bk ch) z) :
    ∃ ins, Facts o P Hs D Sg (F.N 0).nfC (blocks ch) ins ∧ Base o (bsP o P off u) D (bcP o P) (blocks ch) (rtOf o P (lvX F u ix ln bk ch)) :=
  let ⟨_, e, I, _⟩ := n.wit c (fun _ _ _ => True) fun l r s y m f k => let ⟨w, a, b⟩ := cv l r s y m f k; ⟨w, a, b, trivial⟩
  ⟨_, e ▸ I.facts c, e ▸ I.baseP c on fun z m => pin z (let ⟨i, a⟩ := I.lay.atZ m; ⟨i, e ▸ a.at⟩)⟩
omit c n in
/-- the rule is causal: the leaf of block h reads blocks up to h only -/
theorem exX_take {Pt h k} (l : h < k) : exX o Pt u ix ln (bk.take k) h = exX o Pt u ix ln bk h := by
  have : (heads o Pt (bk.take k)).take (h + 1) = (heads o Pt bk).take (h + 1) := by
    apply ext_getElem?; intro i
    simp only [heads, getElem?_take, getElem?_map, getElem?_zipIdx]; split
    · rw [if_pos (by omega)]
    · rfl
  simp only [exX, unitHs, this]
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.NodeIX.link
#print axioms LedgerRules.Safe.SeedWalletLaws.NodeIX.endF
#print axioms LedgerRules.Safe.SeedWalletLaws.NodeIX.endP
