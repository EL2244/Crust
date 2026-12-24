import FeeChannel.MemoVersions
/-! H1 as the page states it: a member's key may also serve other accounts, whose approvals owe nothing. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {D : List (Safe.Call W)} {Fm : Fam o P Hs} {Z : List (WB W)} {q : SReq W} {d : Nat} {Sg : W × W → Prop}
  {a : Arch W (Hs.S W)} {ms : List (Nat × Nat × W × U)}
variable (Fm d) in
/-- a logged approval, under any check, for an account other than au -/
def Pf.Other (x : Pf W) (au : W) : Prop := (∃ chk ln dp ls, press o (Fm.at' x.1.t) d x.1.sd chk x.1.c x.1.en ln x.1.q = some (dp, ls, x.2.2)) ∧ x.1.c.avk o d x.1.sd ≠ au
theorem hon_ofS (c : Cx o P D) {Ver ad p} {Lg : List (FeePay W × Pf W)}
    (lg : ∀ x ∈ Lg, ((x.1 = X ∨ x.1.par o ≠ X.par o) ∧ x.2.Ok x.1 Fm d ∨ x.2.Other Fm d (p.au o ad)) ∧ x.2.calls x.1 Fm d ⊆ D)
    (pc : polQ o ad 1 p ⊆ D) (hz : ∀ z ∈ Z, Fm.B Sg D z) (n : ¬ Forged o P Ver (Lg.map (·.2)) p (Z.map (·.b))) :
    HonV o P X D (fun _ _ _ _ => True) Fm (SgQ o ad 1 Ver D) Z (p.au o ad) := fun y my lo hi s => by
  refine Classical.byContradiction fun u => n ⟨_, mem_map_of_mem my, lo, hi, (s p pc rfl).imp fun k v => ⟨v, forall_mem_map.2 fun x mx m => u ?_⟩⟩
  obtain ⟨⟨t, ok⟩ | ⟨⟨_, _, _, _, e⟩, ne⟩, kc⟩ := lg x mx
  · obtain ⟨ks, a, b, e, f⟩ := Pf.run c ok kc m
    exact ⟨_, _, ks, a, b, e, fun r hd => r ▸ (f y (hz y my) hd).imp_left (·.ver c.ok.on (t.imp_left (⟨·, fun _ _ => trivial⟩)))⟩
  · simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, _, _, _, _, _, ⟨_, s0⟩, e, _, _, es⟩ := e
    obtain ⟨_, u, v⟩ := (cx (F := Fm) c x.2.1.t).sign e (append_subset.1 kc).1
    obtain ⟨w, mw, ew⟩ := mem_map.1 (es ▸ m)
    obtain ⟨t, rfl⟩ := u w mw
    rw [t] at v
    exact ⟨_, _, _, c.dev (cx c x.2.1.t) v, t, (Prod.mk.inj ew).2, fun r => (ne r).elim⟩
theorem shared_wit {ch : List (Blk W × List (Mt W))} {Ver ad D2 p t sd en chk ys ln r as cd} {b : Nat × Body W} {Lg : List (FeePay W × Pf W)} (law : PS.Law o X.toPS)
    (fl : Filed o a (ch.map (·.1)) ms) (lg : ∀ x ∈ Lg, (x.1 = X ∨ x.1.par o ≠ X.par o) ∧ x.2.Ok x.1 Fm d ∨ x.2.Other Fm d (p.au o ad)) (pa : p.au o ad = cd.avk o d sd) (ru : Runs o (Fm.at' t) X ys chk)
    (pr : press o (Fm.at' t) d sd chk cd en ln q = some r) (hb : b ∈ rows (ch.map (·.1))) (e : q.hd.m o P = b.2.m o P)
    (k : versC X Fm d ad (⟨t, sd, cd, en, q⟩, .inl ys, []) Lg p as ⊆ D) (w : WitClean Fm (SgQ o ad 1 Ver D) ch D D2) :
    Found o P Hs X a (ch.map (·.1)) ms (cd.avk o d sd) (cd.view o sd) b r.1 r.2.1 as ∨ Forged o P Ver (Lg.map (·.2)) p (Safe.bodies (ch.map (·.1))) := by
  obtain ⟨nc2, c, Z, zb, H, _⟩ := w
  have er := rows_eq H zb
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ hb)
  have sb := append_subset.1 k
  have sc := append_subset.1 sb.1
  exact Classical.or_iff_not_imp_right.2 fun n => found_anyV (N' := (Fm.N t).split _ nc2) c law H er fl (cx (F := Fm) c t) ru pr (append_subset.1 sc.1).1 sb.2
    (pa ▸ hon_ofS (Fm := Fm.split _ nc2) c (fun x m => ⟨lg x m, fun _ u => sc.1 (mem_flatMap.2 ⟨x, .tail _ m, u⟩)⟩) sc.2 (fun z m => (H.body z m).1) (zb ▸ n)) mz e
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES. A body on an accepted chain has the txid of a press under policy p: Found; or p is met off the log; or a hash breaks on listed inputs.
    The log has presses under any versions whose par words differ, and presses for other accounts under any check. -/
theorem finalS {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {X : FeePay W4} {ms} (law : PS.Law oK X.toPS) (mm : ms.map (·.2) ⊆ mints ch) {t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {chk ys ln own x r p} {cd : Card W4} {q : SReq W4} {b : Nat × Body W4} {Lg : List (FeePay W4 × Pf W4)}
    (lg : ∀ x ∈ Lg, (x.1 = X ∨ x.1.par oK ≠ X.par oK) ∧ x.2.Ok x.1 FF d ∨ x.2.Other FF d (p.au oK ad)) (pa : p.au oK ad = cd.avk oK d sd)
    (ru : Runs oK ((FF).at' t) X ys chk) (pr : pressL oK ((FF).at' t) d sd R chk cd en ln own q x = some r)
    (hb : b ∈ rows (ch.map (·.1))) (e : q.hd.m oK P = b.2.m oK P) (as : List (W4 × W4 × Nat)) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ versC X FF d ad (⟨t, sd, cd, en, q⟩, .inl ys, []) Lg p as))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ Xs.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK Xs L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) Xs (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C Xs (cl1 ad FF)
      (Found oK P H0 X (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms (cd.avk oK d sd) (cd.view oK sd) b r.1.1.1 r.1.1.2.1 as ∨
        Forged oK P Ver (Lg.map (·.2)) p (Safe.bodies (ch.map (·.1))))) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, versC_tg (scQuad k)⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp (shared_wit law (filed_of h.split.1.toNode.split.1.arch.2.2 mm) lg pa ru
    (pressN_inv _ _ _ _ _ ((FF).ok t).on (pressL_inv _ _ _ _ _ (((FF).ok t).on _) pr).1).1 hb e
    fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))))
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.finalS
