import LedgerRules.SafeNonVacuity
import LedgerRules.BytesEndExample
/-! On a toy hash and small parameters, the hypotheses of noRoadblock hold for bodies that are not on the chain, in each case of its conclusion,
    and the conclusion can fail at a word of a virtual action. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List Fam
set_option maxRecDepth 100000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
instance (z : WB W) (w : W) : Decidable (z.virt o P w) :=
  decidable_of_iff ((∃ a ∈ z.aps o P, _) ∨ z.b.n.toNat < z.b.pairs.length ∧ (w = (z.b.dp o).1 ∨ w = (z.b.dp o).2))
    (or_congr_right ⟨fun ⟨a, b⟩ => ⟨_, ⟨a, rfl⟩, b⟩, fun ⟨_, ⟨a, rfl⟩, b⟩ => ⟨a, b⟩⟩)
instance (as t) (y : Body W × Nat × W) : Decidable (BodyOk o P Hs as t y) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (∃ an ∈ as[y.2.1]?, an.word o P = y.2.2) ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩⟩
theorem wd_of {N : Slot o P Hs} {Sg D} {X : Tb W} (t : ∀ y ∈ X, True1 o P Hs box Sg y) (c : X.flatMap (witC N.sc) ⊆ D) {f} (m : f ∈ X.map (·.1)) :
    Wd box N Sg D (lk X) f := by
  obtain ⟨x, mx, ex⟩ := mem_map.1 m
  cases q : X.find? (·.1 == f) with
  | none => simpa [ex] using find?_eq_none.1 q x mx
  | some y =>
    have e : y.1 = f := by simpa using find?_some q
    have my := mem_of_find?_eq_some q
    exact ⟨y.2, by simp only [lk, q]; rfl, e ▸ (t y my).1, e ▸ fun _ a => c (mem_flatMap.2 ⟨y, my, a⟩), e ▸ (t y my).2⟩
variable {k : Kit W} {s : Story W}
/-- a chain that the node accepts, and witnessed bodies offered at its anchors -/
theorem offered {t : BT W} (b : bareOk k s.toScn = true) (n : t.ok k (calls k (s.ver.flatMap fun y => hdC k.o y.1.toHd) s.toScn) = true)
    (cv : covers k s.toScn s.ver = true) (g : ∀ y ∈ s.ver, BodyOk k.o k.P (HS k) (arch k.o k.P (HS k) s.ch).ancs y.2.1 y) :
    let D := calls k (s.ver.flatMap fun y => hdC k.o y.1.toHd) s.toScn
    Cx k.o k.P D ∧ COk box (NS k) (· ∈ s.log) D (leaves k.o k.P s.ch) (views k.o k.P s.ch) (ZZ k s) ∧ ∀ y ∈ s.ver,
      BOk box (NS k) (· ∈ s.log) D (verZ k s y) ∧ Anch k.o k.P (HS k) (leaves k.o k.P s.ch) (views k.o k.P s.ch) (verZ k s y) := by
  intro D
  obtain ⟨⟨st, ch⟩, u, t, v⟩ := bareOk_iff b
  have c : Cx k.o k.P D := ⟨BT.nc n, k.num, k.ok⟩
  have wd : ∀ f ∈ s.X.map (·.1), Wd box (NS k) (· ∈ s.log) D (lk s.X) f := fun _ => wd_of t (subset_append_right ..)
  have e : s.wb.map (·.1) = s.ch := by simp [Scn.wb, Function.comp_def]
  have cD : chainC (NS k).sc s.ch ⊆ D := fun _ a => mem_append_left _ (mem_append_left _ a)
  have H := link (ls := s.wb) c (e.symm ▸ ch) (e.symm ▸ cD) (fun l m y my f mf => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact wd f (v b mb y my f mf))
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H
  have sp := ch.spec k.ok (NS k).toSound
  simp only [covers, all_eq_true, contains_iff_mem] at cv
  exact ⟨c, H, fun y my => wb_ok c sp.anc (sp.n ▸ sp.room) (fun _ a => cD (by simp only [chainC, mem_append]; exact .inl (.inl (.inl a))))
    views_root (g y my) (Nat.le_refl _) (fun _ a => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, a⟩))) fun f m => wd f (cv y my f m)⟩
end

/-! Fixed parameters, with the slot of virtual actions on. -/
/-- Mined: a deposit of two notes, then a payment from the first note with a lock and a bundle with no input. Not mined: a withdrawal of the first note with the lock,
    the deposit at another fee, a withdrawal of the second note with the lock, the bundle with no input at an earlier index. -/
def rivals : Option (Story Nat) := do
  let k := kitV; let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 1, 60), (pk 1 2, 30)] (-100) 10 (pk 1 0) 2)
  let (b, s) ← s.prove k (HS k) (nks k 1) p 3
  let (b', s) ← s.prove k (HS k) (nks k 1) p 4
  let go (s : Scn Nat) (q : Req (Note Nat) Nat) := do let (q, s) ← s.plan k 1 q (vs := k.vs); s.prove k (HS k) (nks k 1) q 1
  let (r, s) ← (s.mine [b]).plan k 1 (pay k [] [(pk 2 1, 0)] 0 0 (pk 1 0) 0)
  let (f', s) ← s.prove k (HS k) (nks k 1) r 0
  let (f, s) ← (s.idle 2).prove k (HS k) (nks k 1) r 0
  let (c, s) ← go s (pay k [(1, ← p.dr.outs[0]?)] [(pk 2 1, 59)] 0 1 (pk 1 0) 0)
  let (c', s) ← go s (pay k [(1, ← p.dr.outs[0]?)] [] 59 1 (pk 1 0) 0)
  let (e, s) ← go s (pay k [(2, ← p.dr.outs[1]?)] [] 29 1 (pk 1 0) 0)
  pure { s.mine [c, f] with ver := c' ++ b' ++ e ++ f' }
def sR : Story Nat := rivals.getD {}
abbrev oR := kitV.o
abbrev DR := calls kitV (sR.ver.flatMap fun y => hdC oR y.1.toHd) sR.toScn
abbrev ZR := ZZ kitV sR
abbrev lvR := leaves oR PV sR.ch
abbrev vsR := views oR PV sR.ch
/-- the hypotheses of COk.noRoadblock but the last, for a body that is not on the chain -/
structure Shown (z : WB Nat) (g d : Nat × Nat) : Prop where
  cx : Cx oR PV DR
  chain : COk box (NS kitV) (· ∈ sR.log) DR lvR vsR ZR
  body : BOk box (NS kitV) (· ∈ sR.log) DR z
  anch : Anch oR PV (HS kitV) lvR vsR z
  pair : g ∈ z.b.pairs
  shown : d ∈ ChainCircuits.shown (acts vsR)
  word : d.2 = g.1 ∨ d.2 = g.2
  off : ∀ y ∈ ZR, y.b ≠ z.b
def tR : BT Nat := eval% BT.of kitV DR
theorem shownR {Q : WB Nat → Nat → Prop} (h : ∃ x ∈ sR.ver, ∃ g ∈ x.1.pairs, ∃ d ∈ shown (acts vsR), (d.2 = g.1 ∨ d.2 = g.2) ∧
    (∀ y ∈ ZR, y.b ≠ x.1) ∧ Q (verZ kitV sR x) d.2) : ∃ z g d, Shown z g d ∧ Q z d.2 :=
  let ⟨c, H, v⟩ := offered (k := kitV) (s := sR) (t := tR) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let ⟨x, m, g, mg, d, md, e, f, q⟩ := h; ⟨_, g, d, ⟨c, H, (v x m).1, (v x m).2, mg, md, e, f⟩, q⟩
/-- A body with a virtual action shows a real word; the mined body has another txid and spends the same note. -/
theorem road_input : ∃ z g d, Shown z g d ∧ ¬ z.virt oR PV d.2 ∧ (∃ a ∈ z.aps oR PV, a.isV oR PV = true) ∧
    ∃ y ∈ ZR, y.b.m oR PV ≠ z.b.m oR PV ∧ ∃ n ∈ (z.mv oR PV).ins, n ∈ (y.mv oR PV).ins := by
  obtain ⟨z, g, d, h, nv, v, c0, d0, m⟩ := shownR (Q := fun z w => ¬ z.virt oR PV w ∧ (∃ a ∈ z.aps oR PV, a.isV oR PV = true) ∧ z.b.coin = 0 ∧ z.ds oR PV = [] ∧
    ∀ y ∈ ZR, y.b.m oR PV ≠ z.b.m oR PV) (by decide +kernel)
  obtain ⟨y, my, r⟩ := h.chain.noRoadblock h.cx h.body h.anch h.pair h.shown h.word nv
  exact ⟨z, g, d, h, nv, v, y, my, m y my, r.resolve_right fun r => r.elim (·.1 c0) fun ⟨_, a, _⟩ => by rw [d0] at a; cases a⟩
/-- A body with no shielded input and no virtual action; the mined body has another fee and uses the same coin. -/
theorem road_coin : ∃ z g d, Shown z g d ∧ ¬ z.virt oR PV d.2 ∧ (z.mv oR PV).ins = [] ∧ (∀ a ∈ z.aps oR PV, a.isV oR PV = false) ∧
    ∃ y ∈ ZR, y.b.fee ≠ z.b.fee ∧ z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin := by
  obtain ⟨z, g, d, h, nv, e, d0, v, f⟩ := shownR (Q := fun z w => ¬ z.virt oR PV w ∧ (z.mv oR PV).ins = [] ∧ z.ds oR PV = [] ∧ (∀ a ∈ z.aps oR PV, a.isV oR PV = false) ∧
    ∀ y ∈ ZR, y.b.coin = z.b.coin → y.b.fee ≠ z.b.fee) (by decide +kernel)
  obtain ⟨y, my, r⟩ := h.chain.noRoadblock h.cx h.body h.anch h.pair h.shown h.word nv
  replace r := (r.resolve_left fun ⟨_, a, _⟩ => by rw [e] at a; cases a).resolve_right fun ⟨_, a, _⟩ => by rw [d0] at a; cases a
  exact ⟨z, g, d, h, nv, e, v, y, my, f y my r.2, r⟩
/-- A body with no input of either kind; the mined body has another index and is grounded on the same bare key. -/
theorem road_bare : ∃ z g d, Shown z g d ∧ ¬ z.virt oR PV d.2 ∧ (z.mv oR PV).ins = [] ∧ z.b.coin = 0 ∧
    ∃ y ∈ ZR, y.b.x ≠ z.b.x ∧ ∃ u ∈ z.ds oR PV, u ∈ y.ds oR PV := by
  obtain ⟨z, g, d, h, nv, e, c0, f⟩ := shownR (Q := fun z w => ¬ z.virt oR PV w ∧ (z.mv oR PV).ins = [] ∧ z.b.coin = 0 ∧
    ∀ y ∈ ZR, ∀ u ∈ y.ds oR PV, y.b.x ≠ z.b.x) (by decide +kernel)
  obtain ⟨y, my, r⟩ := h.chain.noRoadblock h.cx h.body h.anch h.pair h.shown h.word nv
  obtain ⟨u, p, q⟩ := (r.resolve_left fun ⟨_, a, _⟩ => by rw [e] at a; cases a).resolve_left (·.1 c0)
  exact ⟨z, g, d, h, nv, e, c0, y, my, f y my u q, u, p, q⟩
/-- The last hypothesis is needed: a word of a virtual action is shown, while the input is unspent and there is no coin or bare key. -/
theorem road_virtual : ∃ z g d, Shown z g d ∧ (∃ a ∈ z.aps oR PV, a.isV oR PV = true ∧ (d.2 = a.g.1 ∨ d.2 = a.g.2)) ∧
    ¬ ∃ y ∈ ZR, (∃ n ∈ (z.mv oR PV).ins, n ∈ (y.mv oR PV).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) ∨ ∃ u ∈ z.ds oR PV, u ∈ y.ds oR PV := by
  obtain ⟨z, g, d, h, v, c0, d0, q⟩ := shownR (Q := fun z w => (∃ a ∈ z.aps oR PV, a.isV oR PV = true ∧ (w = a.g.1 ∨ w = a.g.2)) ∧ z.b.coin = 0 ∧ z.ds oR PV = [] ∧
    ∀ y ∈ ZR, ∀ n ∈ (z.mv oR PV).ins, ∀ m ∈ (y.mv oR PV).ins, n.psi ≠ m.psi) (by decide +kernel)
  exact ⟨z, g, d, h, v, fun ⟨y, my, r⟩ => r.elim (fun ⟨n, a, b⟩ => q y my n a n b rfl) fun r => r.elim (·.1 c0) fun ⟨_, a, _⟩ => by rw [d0] at a; cases a⟩

/-! A schedule with a mint, whose slot is empty at genesis and holds the lock from height 3. -/
abbrev FU := FB kit4
abbrev oU := kit4.o
def sU : Up := (up kit4).getD {}
def minted : Note W4 := ⟨(key kit4 1 2).pk oU P0, mintPsi oU 9, oU.num 6, 40⟩
/-- not mined: a withdrawal of the minted note, with the lock, proved at height 5 -/
def rivalU : Pack W4 × Tb W4 × List (W4 × W4) := Option.getD (dflt := ([], [], [])) do
  let (q, u) ← Scn.plan (kB kit4 5) (Scn.idle {} 5) 1 (pay kit4 [(2, minted)] [] 39 1 ((key kit4 1 0).pk oU P0) 0)
    (vs := [(oU.num 8, ⟨[oU.num 9, oU.num 10], [0], [], []⟩)])
  let r ← prove oU (kB kit4 5).P (hB false) (archS oU P0 H0 FU.sch (sU.ch.tail.map (mb oU))) (nks kit4 1) q [] 1 5
  pure (r.1, ← steps (kB kit4 5) [] r.2, u.log ++ sU.log)
abbrev SgU (x : W4 × W4) : Prop := x ∈ rivalU.2.2
abbrev BU := (rivalU.1.flatMap fun y => hdC oU y.1.toHd) ++ rivalU.2.1.flatMap (witC (FU.N 5).sc)
abbrev DU := clear (o := oU) (P := P0) (Hs := H0) FU.sch (fun t => (FU.N t).fileC) sU.ch ++ stmtC (o := oU) FU.at' LB sU.ch ++ BU ++ sU.X.flatMap (cl kit4)
abbrev lvU := leavesM (sU.ch.map (mb oU))
abbrev vsU := viewsM oU P0 (sU.ch.map (mb oU))
def tU : BT W4 := eval% BT.of kit4 DU
/-- The hypotheses of Fam.Ok.noRoadblock, for a body with a virtual action that is not on the chain; the mined body has another txid and spends the minted note. -/
theorem road_fam : (FU.at' 0).vt.on = false ∧ mkM oU P0 sU.ch ≠ [] ∧ Cx oU P0 DU ∧ ∃ Z, FU.Ok SgU DU lvU vsU Z (mkM oU P0 sU.ch) ∧
    ∃ z, FU.B SgU DU z ∧ Anch oU P0 H0 lvU vsU z ∧ ∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts vsU), (d.2 = g.1 ∨ d.2 = g.2) ∧ ¬ FU.virt z d.2 ∧
      (∃ a ∈ FU.aps z, a.isV oU (FU.at' z.t) = true) ∧ (∀ y ∈ Z, y.b ≠ z.b) ∧ ∃ y ∈ Z, y.b.m oU P0 ≠ z.b.m oU P0 ∧ minted ∈ (FU.mv z).ins ∧ minted ∈ (FU.mv y).ins := by
  obtain ⟨⟨st, a⟩, -⟩ := bytes_up
  have kn := knows (k := kit4) (s := sU) (xs := prt kit4 sU.ch) (ch := sU.ch)
  have sub : ∀ x ∈ sU.log, SgU x := by decide +kernel
  have up : ∀ {Q G y}, True1 oU Q G box (· ∈ sU.log) y → True1 oU Q G box SgU y := fun h => ⟨h.1, fun x s p q => sub _ (h.2 x s p q)⟩
  obtain ⟨c, Z, eZ, H, -⟩ := (bytes_end (F := FU) (Sg := SgU) P0_ok kit4.num BU (cl kit4) a (lane0_once P0_ok) (kn.imp fun _ _ ⟨e, m, g⟩ => ⟨_, m, e, by
    cases e; exacts [⟨g.1, g.2.1, fun x m => up (g.2.2 x m)⟩, ⟨g.1, g.2.1, up g.2.2.1, g.2.2.2⟩], Subset.refl _⟩)).of_nc (BT.nc (t := tU) (by decide +kernel))
  have sp := (a.node kn).1.split.1.spec FU.sch_ok (FU.at' 5) (upH H0 (FU.h 5))
  have t : ∀ y ∈ rivalU.2.1, True1 oU (FU.at' 5) (upH H0 (FU.h 5)) box SgU y := fun y m =>
    trueLog_ok (kB kit4 5) _ (all_eq_true.1 (show rivalU.2.1.all (trueLog (kB kit4 5) (upH H0 (FU.h 5)) rivalU.2.2) = true by decide +kernel) y m)
  obtain ⟨x, mx, b, le, cv, c0, ins, d0, ne, v, g, mg, d, md, e, nv⟩ : ∃ x ∈ rivalU.1, BodyOk oU (FU.at' 5) (upH H0 (FU.h 5)) (archS oU P0 H0 FU.sch (sU.ch.map (mb oU))).ancs 5 x ∧
      x.2.1 ≤ 5 ∧ (∀ f ∈ x.1.facts oU (FU.at' 5) x.2.2, f ∈ rivalU.2.1.map (·.1)) ∧ x.1.coin = 0 ∧ let z := wbOf oU (FU.at' 5) (lk rivalU.2.1) x.1 x.2.2 5 0
      (FU.mv z).ins = [minted] ∧ FU.ds z = [] ∧ (∀ y ∈ bodies (sU.ch.map (·.1)), y.m oU P0 ≠ x.1.m oU P0) ∧ (∃ a ∈ FU.aps z, a.isV oU (FU.at' 5) = true) ∧
      ∃ g ∈ x.1.pairs, ∃ d ∈ shown (acts vsU), (d.2 = g.1 ∨ d.2 = g.2) ∧ ¬ FU.virt z d.2 := by decide +kernel
  have bD : BU ⊆ DU := fun _ a => mem_append_left _ (mem_append_right _ a)
  obtain ⟨h, an⟩ := wb_ok (N := FU.N 5) (Sg := SgU) (lv := lvU) (id := 0) (cx c 5) sp.anc (sp.n ▸ sp.room)
    (fun _ a => by simp only [DU, clear, mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inl a)))))))
    (by simp only [lvU, viewsM, leavesM, map_map]; rfl) b le (fun _ a => bD (mem_append_left _ (mem_flatMap.2 ⟨x, mx, a⟩)))
    fun f m => wd_of t (fun _ a => bD (mem_append_right _ a)) (cv f m)
  replace an : Anch oU P0 H0 lvU vsU (wbOf oU (FU.at' 5) (lk rivalU.2.1) x.1 x.2.2 5 0) :=
    fun k lt => let ⟨n, a, b, d, e, sn, r, q⟩ := an k lt; ⟨n, a, b, d, e, sn, Run.down r, q⟩
  replace h : FU.B SgU DU (wbOf oU (FU.at' 5) (lk rivalU.2.1) x.1 x.2.2 5 0) := h
  replace ne : ∀ y ∈ Z, y.b.m oU P0 ≠ x.1.m oU P0 := fun y m => ne _ (eZ ▸ mem_map_of_mem m)
  obtain ⟨y, my, ⟨n, p, q⟩ | r | ⟨_, r, _⟩⟩ := H.noRoadblock c h an mg md e nv
  · rw [ins] at p; cases mem_singleton.1 p
    exact ⟨rfl, by decide +kernel, c, Z, H, _, h, an, g, mg, d, md, e, nv, v, fun y m e => ne y m (congrArg (·.m oU P0) e), y, my, ne y my, ins ▸ .head _, q⟩
  · exact (r.1 c0).elim
  · rw [d0] at r; cases r
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.road_input
#print axioms LedgerRules.Safe.Demo.road_coin
#print axioms LedgerRules.Safe.Demo.road_bare
#print axioms LedgerRules.Safe.Demo.road_virtual
#print axioms LedgerRules.Safe.Demo.road_fam
