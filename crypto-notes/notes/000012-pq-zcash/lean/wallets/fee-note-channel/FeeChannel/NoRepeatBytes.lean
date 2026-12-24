import FeeChannel.NoRepeat
/-! No repeat, on bytes. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] (o : Ops W) {P : Par} {Hs : Hist} (X : FeePay W) (bs : List (Rwf W))
def onceC : List (Safe.Call W) := (X.ix o bs).map fun y => (DomainTagNumber.fword, [y.1.2.A o, o.num (6 : Nat), o.num (y.2.2 + 1 : Nat)])
/-- the points under which memos are masked do not repeat: A, N_r, and every word of a pair (cm among them) -/
def NoRep : Prop := (∀ b ∈ bs, ∀ b' ∈ bs, b.2.A o = b'.2.A o → b = b') ∧ (∀ y ∈ X.ix o bs, ∀ y' ∈ X.ix o bs, y.2.1.2 = y'.2.1.2 → y = y') ∧
  (bs.flatMap fun b => b.2.pairs.flatMap fun g => [g.1, g.2]).Nodup
variable {o X}
theorem once_wit {ch : List (Blk W × List (Mt W))} {Fm : Fam o P Hs} {Sg D D2} (hp : X.prs = X.parseF o) (e : ∀ t, (Fm.at' t).vt.on = false)
    (k : onceC o X (rows (ch.map (·.1))) ⊆ D) (w : WitClean Fm Sg ch D D2) : NoRep o X (rows (ch.map (·.1))) :=
  let ⟨_, c, _, zb, H, _⟩ := w; have er := rows_eq H zb
  ⟨fun _ m _ m' => A_once c H er m m', fun _ m _ m' => nonce_once c H er (fun _ _ u => Nat.lt_trans (parse_few (hp ▸ u)) (by decide)) (fun _ u => k (mem_map_of_mem u)) m m',
    words_once c H er e⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
theorem bytes_once {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {X : FeePay W4} (hp : X.prs = X.parseF oK) (e : ∀ t, (v t).u = none) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ onceC oK X (rows (ch.map (·.1)))))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ Xs.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK Xs L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) Xs (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C Xs (cl1 ad FF)
      (NoRep oK X (rows (ch.map (·.1))))) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, Tg_map⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp (once_wit hp (fun t => show (v t).par.vt.on = false by rw [Dial.par, e]; rfl)
    fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))))
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.bytes_once
