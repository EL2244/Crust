import FeeChannel.ChannelBytes
/-! The fee-note protocol with the honest holdings and device runs of Safe.whole_N: what a press showed is credited, or spent under its account's policy. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (a : Arch W (Hs.S W)) (ms : List (Nat × Nat × W × U))
/-- All found notes being listed under policy p: n is credited, or a body shows its nullifier and p is met on a message of it, each place by a run of that key
    that agrees with the body and lists n, or by no run of that key (hon.runs: ALL presses; else keys lost or forged). -/
def Owned (c : List (Blk W × List (Mt W))) (hon : Safe.Hon W) (Ver : W × W → Prop) (au vr : W) (n : Note W) : Prop := let F := X.found o P Hs au vr (rows (c.map (·.1))) ms
  ∀ p, (∀ y ∈ F, (y, p) ∈ hon.notes) → n ∈ X.credit o P Hs au vr a (c.map (·.1)) ms ∨
    ∃ b ∈ Safe.bodies (c.map (·.1)), (∃ k, (k, n) ∈ F ∧ ∃ w ∈ b.pairs, ∃ i ≤ P.x c.length, w.1 = Hs.Nf (val o) (k.mkk o P n) (.ofNat i)) ∧
      ∃ lo hi, let m := msgOf (val o) P (b.m o P) lo hi
      Safe.Met p fun k => Ver (k, m) ∧ ((∃ r ∈ hon.runs, r.1.2 = k ∧ r.2.1 = au ∧ Agree o P b r.2.2 ∧ n ∈ r.2.2.acts true) ∨
      ∀ r ∈ hon.runs, r.1.2 = k → r.2.2.tau = none → r.2.2.msg o P ≠ m)
variable {o P Hs X a ms} {c : List (Blk W × List (Mt W))} {hon : Safe.Hon W}
theorem filed_of (lv : a.leaves = leavesM (c.map (mb o))) (mm : ms.map (·.2) ⊆ mints c) : Filed o a (c.map (·.1)) ms := by
  refine ⟨fun b m => ?_, fun m u => ?_⟩
  · obtain ⟨u, mu, rfl⟩ := mem_map.1 m
    exact ⟨_, by rw [lv]; exact mem_map_of_mem (mem_reverse.2 (mem_map_of_mem mu)), subset_append_left ..⟩
  · obtain ⟨y, my, u⟩ := mem_flatMap.1 (mm (mem_map_of_mem u))
    exact ⟨_, by rw [lv]; exact mem_map_of_mem (mem_reverse.2 (mem_map_of_mem (mem_reverse.1 my))), mem_append_right _ (mem_map_of_mem u)⟩
theorem Has.safe (on : ∀ c, P.off c = false) {ad Ver J au vr n} (ok : ∀ x ∈ hon.notes, x.2.au o ad = x.1.1.au)
    (s : Words o P Hs (hon.Sg o ad Ver) J c (hon.notes.map (·.1)) (hon.runs.map (·.2))) (hJ : P.x c.length < J) (mm : ms.map (·.2) ⊆ mints c)
    (lv : a.leaves = leavesM (c.map (mb o))) (vw : a.views = viewsM o P (c.map (mb o))) (h : Has o P Hs X a (c.map (·.1)) ms au vr n) :
    Owned o P Hs X a ms c hon Ver au vr n := fun p all => h.imp_right fun ⟨k, mf, e⟩ => by
  have m := all _ mf
  obtain ⟨ea, _, lf⟩ := found_sound on (filed_of lv mm) mf
  simp only [Arch.live, vw, viewsM, all_eq_false, Bool.not_eq_true, mem_map, mem_reverse, bne_eq_false_iff_eq, length_map, length_reverse] at e
  obtain ⟨_, ⟨_, ⟨u, mu, rfl⟩, rfl⟩, g, mg, e⟩ := e
  obtain ⟨y, my, mg⟩ := mem_flatMap.1 mg
  obtain ⟨w, mw, rfl⟩ := mem_map.1 mg
  obtain ⟨i, li, e⟩ := mem_map.1 (mem_of_getElem? e)
  have mb : y.1 ∈ Safe.bodies (c.map (·.1)) := mem_flatMap.2 ⟨u.1, mem_reverse.2 (mem_map_of_mem mu), mem_map_of_mem my⟩
  obtain ⟨lo, hi, t, z⟩ := s.theft _ (mem_map_of_mem m) (lv ▸ mem_flatten.2 lf :) _ mb w mw
    (any_eq_true.2 ⟨i, mem_range.2 (by have := mem_range.1 li; omega), Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 e.symm))⟩)
  exact ⟨_, mb, ⟨k, mf, w, mw, i, Nat.le_of_lt_succ (mem_range.1 li), e.symm⟩, lo, hi, (t _ m (ok _ m)).imp fun _ v =>
    ⟨v, Classical.or_iff_not_imp_left.2 fun n r mr q t e => n ⟨r, mr, q, ea ▸ z _ (mem_map_of_mem mr) t e⟩⟩⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES, for any account: each Has in the conclusion of finalS (receipts, change, fee notes, batons) is Owned. The payee, who holds a baton's nk, is no place of p. -/
theorem whole_owned {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (X : FeePay W4) {ms} (mm : ms.map (·.2) ⊆ mints ch) {hon : Safe.Hon W4} (ho : hon.Ok ad FF) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ hon.calls ad FF (P.x ch.length + 2))); let a := archS oK P H0 (FF).sch (ch.map (mb oK))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ Xs.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK Xs L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) Xs (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C Xs (cl1 ad FF)
      (∀ au vr n, Has oK P H0 X a (ch.map (·.1)) ms au vr n → Owned oK P H0 X a ms ch hon Ver au vr n)) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, Safe.Hon.tg (a := ad) (F := FF) (scQuad k) (P.x ch.length + 2) hon⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp fun w _ _ _ => Has.safe k.base.1.on (fun x m => (ho.1 x m).2)
    (Safe.Hon.words ho (fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ m)))) (by omega) w) (by omega) mm
    h.split.1.toNode.split.1.arch.2.2 h.split.1.toNode.split.1.arch.2.1)
/-- the premise of Owned is met by listing what the wallet finds: such holdings are Ok -/
theorem held_ok {W} [DecidableEq W] {o : Ops W} {P Hs} {X : FeePay W} {a : Arch W (Hs.S W)} {ch ms au vr ad} {p : Quo W} (on : ∀ c, P.off c = false) (fl : Filed o a ch ms)
    (e : p.au o ad = au) : ∀ x ∈ (X.found o P Hs au vr (rows ch) ms).map (·, p), x.1.2.pk = x.1.1.pk o P ∧ x.2.au o ad = x.1.1.au :=
  forall_mem_map.2 fun _ m => let ⟨u, v, _⟩ := found_sound on fl m; ⟨v, e.trans u.symm⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.whole_owned
