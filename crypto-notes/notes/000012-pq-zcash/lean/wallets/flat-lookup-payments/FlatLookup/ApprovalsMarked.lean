import FlatLookup.ScanClosureSync
/-! 'All approvals are marked': a spend of a found note is a marked body, or the policy is met off the account's presses. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FL
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : FL W} {kd : Nat} {au vr : W} {b : Body W} {q : SReq W}
theorem agree_marked (on : ∀ c, P.off c = false) (k : kd ≠ 0) {ys ls} (e : F.chk o P kd ys au vr q = some ls) (hd : q.hd = b.toHd)
    (ch : ∀ n, q.chg o P = some n → b.cmF = (atFee n b.fee.toNat).cm o) : F.marked o P au vr b = true := by
  obtain ⟨_, _, a, ⟨m1, m2, m3⟩, _⟩ := (chk_iff on).1 e
  obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 (m2.resolve_left k)
  obtain ⟨u, t, rfl⟩ := a n e
  simp only [marked, ← hd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff, beq_iff_eq, Option.any_eq_true]
  exact ⟨⟨fun u => m1 ((ents_pos k).trans u), (m3.resolve_left (by simp [e])).1.trans (ite_eq_right k)⟩, .inr ⟨u, t, (ch _ e).symm⟩⟩
variable (o P Hs F kd au vr) in
def Marks (hon : Hon W) (Ver : W × W → Prop) (bs : List (Rwb W)) : Prop := ∀ b ∈ bs, ∀ g ∈ F.scan o P kd au vr b.2, ∀ p, ((pakV o au vr g.j, g.nt), p) ∈ hon.notes →
  ∀ c ∈ bs, files o P Hs (nk o P au vr g) c = true → F.marked o P au vr c.2 = true ∨ ∃ lo hi, let m := msgOf (val o) P (c.2.m o P) lo hi
    Safe.Met p fun k => Ver (k, m) ∧ ∀ r ∈ hon.runs, r.1.2 = k → r.2.2.tau = none → r.2.2.msg o P ≠ m
theorem marks_of {Fm : Fam o P Hs} {ch : List (Blk W × List (Mt W))} {hon : Hon W} {ad Ver} (on : ∀ c, P.off c = false) (k : kd ≠ 0)
    (ru : ∀ r ∈ hon.runs, r.2.1 = au → ∃ ys ls, F.chk o (Fm.at' r.1.1) kd ys au vr r.2.2 = some ls) (s : hon.Safe o P Hs ad Ver (ch.length / P.E + 1) ch) :
    Marks o P Hs F kd au vr hon Ver (rows (ch.map (·.1))) := fun b mb g mg p mp c mc f => Classical.or_iff_not_imp_left.2 fun n => by
  obtain ⟨y, my, e⟩ := mem_map.1 (contains_iff_mem.1 f)
  obtain ⟨_, m1, m2⟩ := mem_flatMap.1 (show b.2 ∈ Safe.bodies (ch.map (·.1)) from rows_snd (ch.map (·.1)) ▸ mem_map_of_mem mb)
  obtain ⟨z, mz, ez⟩ := mem_map.1 m2
  obtain ⟨u, mu, rfl⟩ := mem_map.1 (mem_reverse.1 m1)
  obtain ⟨m, t⟩ := s.2 _ mp (mem_flatten.2 ⟨_, mem_map_of_mem (mem_reverse.2 (mem_map_of_mem mu)), mem_append_left _ (mem_flatMap.2 ⟨z, mz, ez ▸ (scan_sound on mg).2⟩)⟩)
    c.2 (rows_snd (ch.map (·.1)) ▸ mem_map_of_mem mc) y my (any_eq_true.2 ⟨_, mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (length_map (as := ch) _ ▸ rows_lt mc)))),
      Bool.or_eq_true_iff.2 (by split at e; exact .inl (beq_iff_eq.2 e); exact .inr (beq_iff_eq.2 e))⟩)
  exact ⟨m.1, m.2, t.imp fun _ v => ⟨v.1, v.2.resolve_left fun ⟨r, mr, _, a, ag, _⟩ => let ⟨_, _, e⟩ := ru r mr a
    n (agree_marked (P := Fm.at' r.1.1) (Fm.ok _).on k e ag.hd fun x h => (ag.chg x h).1)⟩⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES; hon.runs: ALL presses of the account's keys, each under FL's check -/
theorem bytes_marked {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {F : FL W4} {kd au vr} (k0 : kd ≠ 0) {hon : Hon W4} (ho : hon.Ok ad FF)
    (ru : ∀ r ∈ hon.runs, r.2.1 = au → ∃ ys ls, F.chk oK ((FF).at' r.1.1) kd ys au vr r.2.2 = some ls) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ hon.calls ad FF (ch.length / P.E + 1)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (Marks oK P H0 F kd au vr hon Ver (rows (ch.map (·.1))))) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, Hon.tg (scQuad k) _ hon⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp fun w => marks_of k.base.1.on k0 ru (Hon.safe ho (Hon.words ho
    (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))) (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))) w)))
end LedgerRules.ChainCircuits.FL
#print axioms LedgerRules.ChainCircuits.FL.bytes_marked
