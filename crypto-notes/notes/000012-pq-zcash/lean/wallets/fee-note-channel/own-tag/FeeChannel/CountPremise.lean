import FeeChannel.ListFacts
/-! The count premise on bytes, and the join: what a logged press shows is in the wallet after one true pass. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Fm : Fam o P Hs}
theorem cnt_wit {ch : List (Blk W × List (Mt W))} {Sg D D2} (w : WitClean Fm Sg ch D D2) : ∀ b ∈ rows (ch.map (·.1)), b.2.pairs.length = b.2.n.toNat :=
  let ⟨_, _, _, zb, H, _⟩ := w; rows_cnt H (rows_eq H zb)
/-- THE JOIN: one session on the true lists ends, and holds the fee note and the kept outputs of a whole bundle -/
theorem topT {X : FeePay W} {au vr k G dg bs ms tip tr a b dp ls} (on : ∀ c, P.off c = false) (nd : (bs.map (·.2.A o)).Nodup) (G0 : 0 < G) (al : ∀ t, t / G * G / P.E = t / P.E)
    (T : Td o P Hs X au vr tip bs ms) (g : StoredT o P Hs X au vr k G dg bs tr a) (nc : ∀ w l, a.seen[w]? = some l → dg l = dg (X.lists o P G bs w) → l = X.lists o P G bs w)
    (h : Whole o P Hs X k au vr bs b dp ls) : let Run := X.SyncT o P Hs au vr G dg false (X.indexH o P G dg k tip bs []) (X.backH o P Hs au vr G tr a)
    (∃ a', Run a') ∧ ∀ a', Run a' →
      (∀ n, dp.chg = some n → ∃ y, .hld b.1 (y, atFee n b.2.fee.toNat) ∈ a'.S) ∧ ∀ x ∈ dp.outs.zip ls, x.2.kept = true → ∃ y, .hld b.1 (y, x.1) ∈ a'.S :=
  let ⟨e, p⟩ := sessionT_ends on nd G0 al T g
  ⟨e, fun a' r => have p := (p a' r).resolve_right fun ⟨w, l, x, y, z⟩ => y (nc w l x z)
    ⟨fun n u => (h.2.1 n u).imp fun _ => (p _).2, fun x m u => ((h.2.2 x m).resolve_right fun ⟨_, q, _⟩ => by rw [q] at u; cases u).2.imp fun _ => (p _).2⟩⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- n pairs a body, on bytes -/
theorem bytes_cnt {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ []))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ Xs.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK Xs L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) Xs (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C Xs (cl1 ad FF)
      (∀ b ∈ rows (ch.map (·.1)), b.2.pairs.length = b.2.n.toNat)) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, show Tg ([] : List (Safe.Call W4)) from nofun⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp cnt_wit)
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.bytes_cnt
#print axioms LedgerRules.ChainCircuits.FeePay.topT
