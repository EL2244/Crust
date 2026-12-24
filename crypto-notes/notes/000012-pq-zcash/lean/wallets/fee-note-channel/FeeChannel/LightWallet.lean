import FeeChannel.LightRecord
/-! The main theorem for the light wallet, on the node on bytes. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {au vr : W} {D : List (Safe.Call W)} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs}
  {Z : List (WB W)} {M} {ms : Ms W} {J d : Nat} {z : WB W} {q : SReq W} {a : Arch W (Hs.S W)} {ch : List (Blk W)}
variable (o P Hs X a ch ms) in
/-- The light record of (au, vr): FeePay.exact applies; receipts are the block reader's; sent and held facts are true; a held note is hit iff the chain shows its nullifier. -/
structure Lit (au vr : W) : Prop where
  td : Td o P Hs X au vr ch.length (rows ch) ms
  nd : (rows ch).Nodup
  rcv : ∀ b g, Rc o P Hs X au vr (rows ch) ms (.rcv b g) ↔ (b, g) ∈ X.got o P Hs au vr (rows ch)
  snt : ∀ b g, Rc o P Hs X au vr (rows ch) ms (.snt b g) → (b, g) ∈ snd o P Hs X vr (rows ch)
  hld : ∀ t y, Rc o P Hs X au vr (rows ch) ms (.hld t y) → y ∈ X.found o P Hs au vr (rows ch) (ms.map (·.2)) ∧ y.2.pk = y.1.pk o P ∧
    ((∃ b ∈ rows ch, (X.sys o P Hs au vr).hit (.hld t y) b = true) ↔ a.live o P Hs (y.1.mkk o P y.2) = false)
theorem rows_lt {x} (m : x ∈ rows ch) : x.1 < ch.length := by
  induction ch with
  | nil => cases m
  | cons b r ih => exact (mem_append.1 m).elim (fun m => Nat.lt_succ_of_lt (ih m)) fun m => let ⟨_, _, e⟩ := mem_map.1 m; e ▸ Nat.lt_succ_self _
variable (c : Cx o P D) (H : Fm.Ok Sg D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = rows ch)
include c H er
theorem lit_any (av : a.views = vs) (k : readC o P X au vr Hs (Fm.N 0).nfC (ch.length / P.E + 1) (rows ch) ms ⊆ D)
    (hm : ∀ m ∈ ms, m.1 < ch.length ∧ ∃ n, (m.1, n) ∈ M ∧ n.psi = mintPsi o m.2.2.1) : Lit o P Hs X ms a ch au vr := by
  have hJ : ∀ b ∈ rows ch, b.1 / P.E < ch.length / P.E + 1 := fun _ m => Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (rows_lt m)))
  have i {x} := rc_in (x := x) c H er k hJ fun m u => (hm m u).2
  refine ⟨tidy c H er k hJ (fun m u => (hm m u).2) ⟨fun _ => rows_lt, fun m u => (hm m u).1⟩, .of_map (·.2.m o P) (by rw [← er, map_map]; exact (H.ledger c).oneTx),
    fun b g => ⟨i, fun m => got_rc _ m _ (.head _)⟩, fun b g r => (i r).2, fun t y r => ⟨(i r).1, (i r).2.1, ?_⟩⟩
  obtain ⟨_, _, _, n, e, kc, _⟩ := (i r).key c H er k
  have e : y.1.mkk o P y.2 = _ := e
  have lv : a.live o P Hs (y.1.mkk o P y.2) = false ↔ ∃ g ∈ ChainCircuits.acts vs, g.1 ≤ P.x vs.length ∧ Hs.Nf (val o) (y.1.mkk o P y.2) (.ofNat g.1) = g.2.1 := by
    simp only [Arch.live, av, all_eq_false, Bool.not_eq_true, bne_eq_false_iff_eq, ChainCircuits.acts, mem_flatMap, getElem?_map, Option.map_eq_some_iff,
      List.getElem?_eq_some_iff, length_range, getElem_range]
    exact ⟨fun ⟨v, a, g, b, _, ⟨l, rfl⟩, e⟩ => ⟨g, ⟨v, a, b⟩, Nat.le_of_lt_succ l, e⟩, fun ⟨g, ⟨v, a, b⟩, l, e⟩ => ⟨v, a, g, b, _, ⟨Nat.lt_succ_of_le l, rfl⟩, e⟩⟩
  rw [lv, H.acts]
  refine ⟨fun ⟨b, m, u⟩ => ?_, fun ⟨g, m, _, u⟩ => ?_⟩
  · obtain ⟨z, mz, rfl, w, mw, v, _⟩ := spend_of c H er kc m (hJ _ m) (e ▸ Sys.hit_files u)
    obtain ⟨_, _, p⟩ := (H.body z mz).1.ap (mem_filter.1 mw).1
    obtain ⟨_, _, l, ex, _⟩ := (H.body z mz).2 _ p.lt
    exact ⟨_, mem_flatMap.2 ⟨z, mz, mem_map_of_mem ((H.body z mz).1.aps_pairs (cx c _) ▸ mem_map_of_mem (mem_filter.1 mw).1)⟩, ex ▸ Nat.div_le_div_right (by omega),
      (e.trans v.symm).symm ▸ (p.shows (cx c _) (mem_filter.1 mw).2).1.symm⟩
  · obtain ⟨z, mz, m⟩ := mem_flatMap.1 m; obtain ⟨g, mg, rfl⟩ := mem_map.1 m
    have mb : (z.t, z.b) ∈ rows ch := er ▸ mem_map_of_mem mz
    obtain ⟨w, mw, v, _⟩ := H.shows c mz (kc (.head _)) (fun _ v => kc (.tail _ (mem_flatMap.2 ⟨_, mem_range.2 (Nat.lt_of_le_of_lt (H.epoch mz).1 (hJ _ mb)), v⟩))) mg (.inl (e ▸ u))
    exact ⟨_, mb, show files o P Hs (y.1.mkk o P y.2) _ = true from (v.trans e.symm) ▸ (files_of c H mz mw : files o P Hs (w.mkk o P) _ = true)⟩
omit c H er in
variable (o P Hs X ch ms) in
/-- Of a press whose bundle b is funded by the lane or spends a held note: the light record holds the change; it holds the fee note and each payment too,
    but on a link with a first contact in a bundle that is not own (paid by gifts alone), where the fee note is a baton worth the cap. -/
def Mine (au vr : W) (b : Rwf W) (dp : Display (Note W) W) (ls : List (ChainCircuits.Shown W)) : Prop :=
  let R := Rc o P Hs X au vr (rows ch) ms
  let Gift (g : GoF W) := ∃ y ∈ rows ch, ∃ g' ∈ X.outgoing o P (X.ovk o vr) y.2, g'.l = g.l ∧ ¬ Own o P Hs X au vr (rows ch) ms y
  b.2.coin ≠ 0 ∨ (∃ t y, R (.hld t y) ∧ y.2 ∈ dp.ins) →
    (∀ n, dp.chg = some n → (∃ k, R (.hld b.1 (k, atFee n b.2.fee.toNat))) ∨ n.v.toNat = dp.cap ∧ ∃ g, Gift g) ∧
    ∀ x ∈ dp.outs.zip ls, x.2.fp = zero o ∧ (∃ k, R (.hld b.1 (k, x.1))) ∨ ∃ g, x.2 = X.face o (some g) ∧ x.1 = X.note o g ∧ (R (.snt b { g with j := 0 }) ∨ Gift g)
theorem mine_any (L : PS.Law o X.toPS) {P' Hs' chk sd cd en ln dp ls ss ys} {N' : Slot o P' Hs'} (c' : Cx o P' D) (ru : Runs o P' X ys chk)
    (pr : press o P' d sd chk cd en ln q = some (dp, ls, ss)) (k : devC N'.sc (cd.avk o d sd) q ++ chkC o P X ys (cd.avk o d sd) (cd.view o sd) q ⊆ D)
    (kr : readC o P X (cd.avk o d sd) (cd.view o sd) Hs (Fm.N 0).nfC J (rows ch) ms ⊆ D) (lt : Lit o P Hs X ms a ch (cd.avk o d sd) (cd.view o sd))
    (hon : Hon o P X D Fm Sg Z (cd.avk o d sd)) (mz : z ∈ Z) (e : q.hd.m o P = z.b.m o P) : Mine o P Hs X ms ch (cd.avk o d sd) (cd.view o sd) (z.t, z.b) dp ls := by
  obtain ⟨rfl, hd, s, l, m, v⟩ := pressed c c' (H.body z mz).1 ru pr (append_subset.1 k).1 (append_subset.1 k).2 e
  unfold Mine; intro R Gift h
  have ow := own_of c H er mz s v (h.imp_right fun ⟨t, y, r, i⟩ => ⟨t, y, r, i, (lt.hld t y r).2.1,
    fun _ u => kr (mem_append_right _ (mem_flatMap.2 ⟨y, (lt.hld t y r).1, mem_append_left _ u⟩))⟩)
  have kp {y} (u : y ∈ X.kept o P _ _ z.b []) : R (.hld z.t y) := ow _ (mem_append_left _ (mem_map_of_mem u))
  have st {g} (p : Paid o P X D _ (cd.view o sd) q z.b g) (n : ¬ Gift g) := snt_rc c H er L hon p.lnk.1 p.lnk.2.1
    (fun y my g' u e => Classical.not_not.1 fun w => n ⟨_, er ▸ mem_map_of_mem my, g', u, e, w⟩) mz hd s p rfl
  refine ⟨fun n u => ?_, fun x mx => (v.out x mx).imp (·.imp_right fun t => let ⟨_, u⟩ := v.chg c.ok.on t; ⟨_, kp u⟩) fun ⟨g, f, n, p⟩ =>
    ⟨g, f, n, Classical.or_iff_not_imp_right.2 fun w => st p w _ (.head _)⟩⟩
  obtain t | ⟨w, g, p, t⟩ := v.feeNote c.ok.on u (congrArg Prod.fst (cons.inj (s.1.chg n u).2.2.1).1).symm
  · exact .inl (let ⟨_, u⟩ := t _; ⟨_, kp u⟩)
  · exact (Classical.em (Gift g)).symm.imp (fun n => ⟨_, st p n _ (.tail _ (mem_map_of_mem (t _ 0 (.head _))))⟩) (⟨w, g, ·⟩)
omit c H er
/-- mints with their heights -/
def mintsT : List (Blk W × List (Mt W)) → List (Nat × Mt W)
  | [] => [] | l :: r => mintsT r ++ l.2.map (r.length, ·)
theorem mem_mintsT {ch : List (Blk W × List (Mt W))} {m} (h : m ∈ mintsT ch) : m.1 < ch.length ∧ ∃ n, (m.1, n) ∈ mkM o P ch ∧ n.psi = mintPsi o m.2.1 := by
  induction ch with
  | nil => cases h
  | cons l r ih =>
    obtain u | u := mem_append.1 h
    · exact let ⟨a, n, b, e⟩ := ih u; ⟨Nat.lt_succ_of_lt a, n, mem_append_left _ b, e⟩
    · obtain ⟨y, my, rfl⟩ := mem_map.1 u; exact ⟨Nat.lt_succ_self _, _, mem_append_right _ (mem_map_of_mem my), rfl⟩
theorem readC_tg {N} (t : ∀ k j, Tg (N k j)) {bs} : Tg (readC o P X au vr Hs N J bs ms) :=
  have : ∀ xs, Tg (nfsC o N J xs) := fun _ => Tg_pair (Tg_flat fun _ => t _ _)
  Tg_app.2 ⟨Tg_flat fun _ => this _, Tg_flat fun _ => Tg_app.2 ⟨by unfold openC cmC; tg, this _⟩⟩
variable (X Fm d ms a) in
def Light (Ver : W × W → Prop) (ad : Nat) (Lg : List (Pf W)) (p : Quo W) (bl : List (Blk W)) (au vr : W) : Prop :=
  Lit o P Hs X ms a bl au vr ∧ ∀ y ys ss, (y, .inl ys, ss) ∈ Lg → y.c.avk o d y.sd = au → y.c.view o y.sd = vr → p.au o ad = au →
    ∀ chk ln dp ls, Runs o (Fm.at' y.t) X ys chk → press o (Fm.at' y.t) d y.sd chk y.c y.en ln y.q = some (dp, ls, ss) → ∀ b ∈ rows bl, y.q.hd.m o P = b.2.m o P →
      Mine o P Hs X ms bl au vr b dp ls ∨ Forged o P Ver Lg p (Safe.bodies bl)
variable (X Fm d ms) in
def lightC (ad : Nat) (Lg : List (Pf W)) (p : Quo W) (bl : List (Blk W)) (au vr : W) : List (Safe.Call W) :=
  Lg.flatMap (Pf.calls X Fm d) ++ polQ o ad 1 p ++ readC o P X au vr Hs (Fm.N 0).nfC (bl.length / P.E + 1) (rows bl) ms
theorem light_wit {ch : List (Blk W × List (Mt W))} {Ver ad D2 Lg p} (law : PS.Law o X.toPS) (mm : ∀ m ∈ ms, (m.1, m.2.2) ∈ mintsT ch) (lg : ∀ x ∈ Lg, x.Ok X Fm d)
    (av : a.views = viewsM o P (ch.map (mb o))) (k : lightC X Fm ms d ad Lg p (ch.map (·.1)) au vr ⊆ D) (w : WitClean Fm (SgQ o ad 1 Ver D) ch D D2) :
    Light X Fm ms d a Ver ad Lg p (ch.map (·.1)) au vr := by
  obtain ⟨nc2, c, Z, zb, H, _⟩ := w
  have er := rows_eq H zb
  have sb := append_subset.1 k
  have sc := append_subset.1 sb.1
  have lt := lit_any c H er av sb.2 fun m u => by simpa only [length_map] using mem_mintsT (mm m u)
  refine ⟨lt, ?_⟩
  rintro y ys ss my rfl rfl pa chk ln dp ls ru pr b hb e
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ hb)
  exact Classical.or_iff_not_imp_right.2 fun n => mine_any (N' := (Fm.N y.t).split _ nc2) c H er law (cx (F := Fm) c y.t) ru pr (fun _ u => sc.1 (mem_flatMap.2 ⟨_, my, u⟩)) sb.2 lt
    (pa ▸ hon_of (Fm := Fm.split _ nc2) c (fun x m => ⟨lg x m, fun _ u => sc.1 (mem_flatMap.2 ⟨x, m, u⟩)⟩) sc.2 (fun z m => (H.body z m).1) (zb ▸ n)) mz e
theorem lightC_tg (t : ∀ t, (Fm.N t).sc.core.Tg) {ad Lg p bl} : Tg (lightC X Fm ms d ad Lg p bl au vr) :=
  Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat (Pf.tg t), by unfold polQ; tg⟩, readC_tg (t 0).nf⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- LIGHT = BLOCK ON BYTES, for any keys (au, vr), with no premise on signers; and the payer's side of any logged press under (au, vr). -/
theorem bytes_light {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {X : FeePay W4} {ms : Ms W4} (law : PS.Law oK X.toPS) (mm : ∀ m ∈ ms, (m.1, m.2.2) ∈ mintsT ch) {d : Nat} (au vr : W4)
    {Lg : List (Pf W4)} (lg : ∀ x ∈ Lg, x.Ok X FF d) (p : Quo W4) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ lightC X FF ms d ad Lg p (ch.map (·.1)) au vr))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ Xs.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK Xs L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) Xs (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C Xs (cl1 ad FF)
      (Light X FF ms d (archS oK P H0 (FF).sch (ch.map (mb oK))) Ver ad Lg p (ch.map (·.1)) au vr)) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, lightC_tg (scQuad k)⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp (light_wit law mm lg h.split.1.toNode.split.1.arch.2.1
    fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))))
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.bytes_light
