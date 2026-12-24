import FeeChannel.TagBytes
import FeeChannel.PayLiveness
/-! What buildO returns is proved and mined. -/
namespace LedgerRules.ChainCircuits.FeePay
open Safe List
open Safe.Fam
theorem buildO_built {W} [DecidableEq W] {o : Ops W} {P Au au vr x} {X : FeePay W} (hP : P.Ok) (ow : P.own = false) {low live r p} (b : X.buildO o P Au low live au vr x r = some p)
    (hi : ∀ y ∈ r.ins, y.2.pk = y.1.pk o P ∧ y.1.au = au) (ne : r.ins ≠ [] ∨ r.2.any (fun y => (X.go o au vr y au).x != 0) = false) (lm : p.q.hd.memo.length < 65536) :
    ∃ q all f, Built o P Au (fun a => r.ks o au vr a.2) (fun i => (r.ks o au vr i).nk) x q (planCk o P X au vr x live r) p all f (∀ y ∈ q.ins, y.2.v ≤ P.MAX) ∧
      (∀ Hs N ks nk, LedgerRules.ChainCircuits.versC (o := o) (P := P) (Hs := Hs) N ks nk (X.req o au r) = LedgerRules.ChainCircuits.versC N ks nk q) ∧ r.ext = q.ext ∧ r.cap.toNat = q.cap ∧ p.q.hd.till.toNat < 2 ^ 32 ∧
      r.ins.length = q.ins.length ∧ ∀ y ∈ q.ins, (r.ks o au vr y.1.2, y.2) ∈ r.ins := by
  obtain ⟨p0, h2, m⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 b).1
  simp only [memoO, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at m
  obtain ⟨_, _, _, _, _, _, rfl⟩ := m
  obtain ⟨outs, _, _, _, Bt, t, _, _, pm, _⟩ := plan_built (rg := ∀ y ∈ (X.req o au r).ins, y.2.v ≤ P.MAX) hP ow h2 hi
    (fun g y m => let ⟨i, e⟩ := getElem?_of_mem m; g _ (mem_map_of_mem (mem_zipIdx_iff_getElem? (x := (y, i)).2 e))) ne lm
  have el : (X.req o au r).outs.length = outs.length := by
    have a := Bt.outs.length_eq; have c := pm.length_eq
    rw [show p0.q.acts false = _ from Bt.ok.acts hP false] at c
    rw [show bOuts P _ = _ from filter_eq_self.2 fun _ _ => by simp [bFold, ow]] at a
    simp [req] at a c ⊢; omega
  exact ⟨_, _, _, Bt, fun _ _ _ _ => by unfold LedgerRules.ChainCircuits.versC; rw [el], rfl, rfl, Bt.hd.2.2.2 ▸ t, by simp [req], forall_mem_map.2 fun y u => by
    rw [Ask.ks, mem_zipIdx_iff_getElem?.1 u]; exact fst_mem_of_mem_zipIdx u⟩
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
/-- Inputs that Accept credits (a baton is one), under the anchor: the plan is proved and mined in the next block, or a hash breaks. -/
theorem bytes_payO {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) {X : FeePay W4} {Au' low live au vr x r p sig fee n} (ow : (QQ).own = false)
    (b : X.buildO oK QQ Au' low live au vr x r = some p) (ne : r.ins ≠ [] ∨ r.2.any (fun y => (X.go oK au vr y au).x != 0) = false)
    (lm : p.q.hd.memo.length < 65536) (le : n ≤ ch.length)
    (ins : ∀ y ∈ r.ins, y.1.au = au ∧ accept oK P H0 (now FF ch) y.1 y.2 = true ∧ (∃ l ∈ (now FF ch).leaves.take n, y.2.cm oK ∈ l) ∧
      min (QQ).C r.ins.length * (P.x n - (now FF ch).born P (y.2.cm oK)) ≤ (v ch.length).R)
    (coin : r.ext.coin = 0 ∨ ∀ y ∈ Safe.bodies (ch.map (·.1)), y.coin ≠ r.ext.coin) (till : r.ext.till = 0 ∨ ch.length ≤ r.ext.till)
    (age : ch.length < (P.x n + 2) * P.E) (win : (QQ).win = 0 ∨ P.x n ≤ x + (QQ).win.toNat) (hfee : fee ≤ r.cap.toNat)
    (room : ch.length + 1 < 2 ^ P.dH)
    (hs : sig.map Row.shape = ((FF).Au ch.length).shape ∧ (QQ).ok (((FF).Au ch.length).met (val oK) p.au (p.q.msg oK QQ) sig) = true) :
    LivesOr net chid pk Kp ad k ch Xs B L Lb Check xs s (fun a => r.ks oK au vr a.2) (fun i => (r.ks oK au vr i).nk) (X.req oK au r)
      (planCk oK QQ X au vr x live r) p sig fee n := by
  obtain ⟨q, _, _, Bt, ev, e4, e3, t, e1, ki⟩ := buildO_built ((FF).ok _) ow b (fun y m => by
    have := (ins y m).2.1
    simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, (ins y m).1⟩) ne lm
  rw [e1] at ins; rw [e4] at coin till; rw [e3] at hfee
  unfold LivesOr; rw [ev]
  exact whole_live k tr hB h wi hm wd Bt.range le (fun y m => (ins _ (ki y m)).2) coin ⟨till, t⟩ age win hfee room hs
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.bytes_payO
