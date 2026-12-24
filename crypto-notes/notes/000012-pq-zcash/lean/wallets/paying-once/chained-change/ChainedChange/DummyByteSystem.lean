import LedgerRules.ClosedInstance
import ChainedChange.DatedDummy
/-! The byte-level system with the dummy slot D: closed on bytes (BLAKE3 and the permutation Kp, quorum rows). -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.DummyByteSlot
open LedgerRules.ChainCircuits List Fam
/-- what may change at a height: dials, file depth d, ports m, rows R, signature rows r, slot D or none -/
structure Dial (ι : Bool) where
  p : Par
  (d m R r : Nat)
  u : Bool := false
variable {ι : Bool}
def Dial.par (x : Dial ι) : Par := { x.p with vt := bif x.u then virtD ι else .empty }
abbrev Dial.h (x : Dial ι) (P : Par) : Hist := hQuad P false true x.d x.m x.R
variable (net : UInt64) (chid pk : W4) (Kp : List U → W4) {P : Par} (a : Nat) {v : Nat → Dial ι}
structure DialOk (P : Par) (v : Nat → Dial ι) : Prop where
  base : P.Ok ∧ P.dH - P.lgE ≤ 24
  each : ∀ t, (upP P (v t).par).Ok ∧ (v t).r < 2 ^ 64
theorem runQuad {o : Ops W4} {Q} {x y : Dial ι} {vs s} (r : Run o (upP P Q) (upH (x.h P) (y.h (upP P Q))) vs s) : Run o (upP P Q) (y.h (upP P Q)) vs s := by
  induction r with
  | nil => exact .nil
  | snoc _ f e ih => exact .snoc ih f e
theorem Dial.vt (x : Dial ι) : (upP P x.par).vt.on = true → (upP P x.par).vt = virtD ι := by
  show x.par.vt.on = true → x.par.vt = _
  unfold Dial.par; cases x.u; exact nofun; exact fun _ => rfl
def Dial.slot {o : Ops W4} {Hs} (x : Dial ι) (N : Sound o (upP P x.par) Hs) : Slot o (upP P x.par) Hs :=
  Slot.d N x.vt
def famQ (k : DialOk P v) : Fam (opsQuadK net chid pk Kp) P ((v 0).h P) where
  p t := (v t).par
  h t := (v t).h (upP P (v t).par)
  Au t := quorum (v t).r a
  N t :=
    let N := hQuad_sound (two := false) _ (k.each t).1 nofun (v t).d (v t).m (v t).R (opsQuad_ord net chid pk Kp) (opsQuad_num net chid pk Kp)
      (opsQuad_split net chid pk Kp (k.each t).1)
    (v t).slot ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, fun r nc f z => (N.once (runQuad r) nc f z).imp
      fun R mk b n sn ps rows a1 a2 a3 a4 a5 a6 => R mk b n sn ps rows a1 a2 a3 a4 a5 (runQuad a6)⟩
  nf _ := rfl
  ok t := (k.each t).1
variable {net chid pk Kp a} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4)}
theorem scQuad (t) : ((famQ net chid pk Kp a k).N t).sc.core.Tg :=
  ⟨fun _ _ => Tg_pair (t := DomainTagNumber.nf) Tg_nil, fun _ _ => by show Tg (dC ..); unfold dC; tg, fun _ _ _ => by show Tg (dC ..); unfold dC; tg, fun _ _ _ _ => Tg_nil⟩
theorem tgCl (x) : Tg (cl1 a (famQ net chid pk Kp a k) x) := by
  cases x
  · exact Tg_app.2 ⟨Un.tg (scQuad k _) _, Tg_flat (authC_tg a)⟩
  · show Tg (liftC _ _); unfold liftC ChainCircuits.ancC; tg
theorem filesQuad (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s) : ∀ c ∈ clear2 (famQ net chid pk Kp a k) ch, WfQuad c.1 c.2 := fun c m => by
  obtain ⟨t, _, m⟩ := mem_flatMap.1 (mem_eraseDups.1 m)
  have sp := h.split.1.spec (Fam.sch_ok _) P ((v 0).h P)
  have rm : _ < 2 ^ P.dH := sp.n ▸ sp.room
  refine calls_wf net chid pk Kp (cv := true) (d := 0) (hr := .z) (ports := []) (rs := []) k.base.1 ?_ ?_ c (mem_append_left _ m)
  · refine Nat.div_le_of_le_mul (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) rm)) ?_)
    show _ ≤ 2 ^ P.lgE * 2 ^ 24
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by have := k.base.2; omega)
  · simp [innerQuad, runsQuad, Par.ok, Chk.ok, val]
include tr
theorem rowsWf : ∀ x ∈ X, ∀ c ∈ cl2 (famQ net chid pk Kp a k) x, WfQuad c.1 c.2 := by
  intro x m c q
  obtain ⟨t, hr, e, ps, rs, ok, q⟩ := cl2_ok _ tr m q
  exact rows_wf (P := upP P (v t).par) (d := (v t).d) (m := (v t).m) (hr := hr) (x := e) (ps := ps) (rs := rs) (k.each t).1 ok c q
variable {B : List (Call W4)} (hB : Tg B)
include hB
/-- CLOSED, on bytes. -/
theorem bytesQuad {L Check xs} (h : AcceptedO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let B' := stmtC (o := o) F.at' L ch ++ B
    let D := clear1 F ch ++ B' ++ X.flatMap (cl1 a F); let D2 := clear2 F ch ++ X.flatMap (cl2 F); let Sg := SgQ o a 1 Ver D
    (NC o.H (zero o) D → Fresh ch ∧ Knows o F.at' L Check xs ch (Has F Sg L D D2)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F)
      (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ B') X (cl1 a F) (WitClean F Sg ch D D2)) :=
  bytes_break k.base.1 (readsQuad ..) hB (fun x _ => tgCl k x) (filesQuad k h.toNode) (rowsWf k tr) h
omit tr hB in
/-- what WitClean gives under slot D: a witnessed chain, the ledger laws (supply, one spend, one psi, one txid), one run per dummy key, and for ι = true no word twice -/
theorem witBytes {Sg D D2} (w : WitClean (famQ net chid pk Kp a k) Sg ch D D2) : ∃ (F : Fam (opsQuadK net chid pk Kp) P ((v 0).h P)), ∃ Z lv vs M,
    F.p = (fun t => (v t).par) ∧ Cx (opsQuadK net chid pk Kp) P D ∧ (∀ t, IsD ι (F.N t)) ∧ Z.map (·.b) = bodies (ch.map (·.1)) ∧ F.Ok Sg D lv vs Z M ∧ F.Ledger Z M ∧
    (Z.flatMap F.dkb).Nodup ∧ (ι = true → (Z.flatMap F.dks).Nodup ∧ (Z.flatMap fun z => z.b.pairs.flatMap fun g => [g.1, g.2]).Nodup) := by
  obtain ⟨nc, c, Z, e, H, L⟩ := w
  have i : ∀ t, IsD ι (((famQ net chid pk Kp a k).split D2 nc).N t) := fun t => ⟨(v t).vt, fun _ _ _ => Subset.refl _⟩
  exact ⟨_, Z, _, _, _, rfl, c, i, e, H, L, (H.donce c i).1, fun j => ⟨(H.donce c i).2 j, H.dwords c i j⟩⟩
omit tr hB k in
/-- the standard dials, with slot D at any set of heights -/
theorem stdFour_dials (u : Nat → Bool) (d m R : Nat → Nat) (r : Fin 64) : DialOk (ι := ι) Par.stdFour fun t =>
    ⟨Par.stdFour, d t, m t, R t, r, u t⟩ :=
  ⟨⟨stdFour_ok, by decide⟩, fun _ => ⟨{ stdFour_ok with }, Nat.lt_trans r.2 (by decide)⟩⟩
end LedgerRules.Safe.DummyByteSlot
#print axioms LedgerRules.Safe.DummyByteSlot.bytesQuad
#print axioms LedgerRules.Safe.DummyByteSlot.witBytes
