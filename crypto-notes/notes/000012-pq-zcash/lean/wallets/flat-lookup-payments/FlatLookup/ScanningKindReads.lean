import FlatLookup.ScanClosureSync
/-! Kind 0 reads what PS reads; A is mined once, so a run of equal nu is a collision of nu. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FL
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : FL W} {kd : Nat} {au vr ik : W} {b : Body W} {g : Got W}
/-- each receipt of PS (kind bits 0, widths) is kind 0's on the entry with the box word repacked, under any tag -/
theorem kind0_back (on : ∀ c, P.off c = false) (L : Lw o F.X) (z : F.q 0 = F.X.g) {pkOf e i} (u : F.X.recv o P ik pkOf b.pairs e i = some g) (k : kind g.j = 0)
    (w : g.nt.v.toNat < 2 ^ 51 ∧ b.pairs.length ≤ 2 ^ 13) (t a) (l : t < 2 ^ 64) : ∃ x, F.recv o P 0 ik pkOf b (setB o e x t, a) i = some g := by
  simp only [PS.recv, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, beq_iff_eq, Bool.and_eq_true] at u
  obtain ⟨_, c, u⟩ := u
  have ej := (fin_some on u).1
  obtain ⟨y, a1, u⟩ := Option.bind_eq_some_iff.1 u
  obtain ⟨pk, a2, u⟩ := Option.bind_eq_some_iff.1 u
  dsimp only at u
  generalize er : F.X.rOf o _ y.1 e = r at u
  obtain _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, s⟩⟩⟩⟩⟩⟩ := e
  iterate 6 simp [PS.opn, mask] at u
  generalize ee : e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: s = e at *
  generalize ex : F.X.unpack (F.X.xor e5 (F.bp o r e)) = x
  have op {w} (h : F.X.unpack (F.X.xor w (F.bp o r e)) = x) : F.X.opn o P b.pairs r (e.set 5 w) = F.X.opn o P b.pairs r e := by
    funext who; unfold PS.opn; rw [ct_set]; unfold bp at h ex; generalize F.X.ct e = c at *; subst ee
    simp only [set_cons_succ, set_cons_zero, drop_succ_cons, drop_zero, Nat.add_comm 1, take_succ_cons, mask, mapIdx_cons, h, ex]
  have ⟨h1, h2, h3⟩ : x.1.toNat < 2 ^ 51 ∧ x.2.1 < 2 ^ 128 ∧ x.2.2 < 2 ^ 13 := by
    unfold PS.opn at u; unfold bp at ex; generalize F.X.ct e = c at *; subst ee
    simp only [drop_succ_cons, drop_zero, Nat.add_comm 1, take_succ_cons, mask, mapIdx_cons, ex, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at u
    obtain ⟨_, p, _, _, _, _, rfl⟩ := u
    exact ⟨w.1, ex ▸ Nat.mod_lt _ (by decide), Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 p).1 w.2⟩
  refine ⟨(x.1.toNat + 2 ^ 51 * x.2.2 + 2 ^ 64 * x.2.1) ^^^ F.X.un (F.bp o r e), ?_⟩
  have ub : F.unbox o r (setB o e ((x.1.toNat + 2 ^ 51 * x.2.2 + 2 ^ 64 * x.2.1) ^^^ F.X.un (F.bp o r e)) t) = e.set 5 (F.X.xor (pack o x.1 x.2.1 x.2.2) (F.bp o r e)) := by
    simp only [unbox, un_setB L (show 5 < e.length by rw [← ee]; simp) l]
    simp only [setB, bp, ct_set, set_set]
    rw [Nat.xor_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_mod, ← Nat.xor_mod_two_pow, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.mod_eq_of_lt (b := 2 ^ 192) (by omega),
      show (x.1.toNat + 2 ^ 51 * x.2.2 + 2 ^ 64 * x.2.1) % 2 ^ 51 = x.1.toNat by omega, show (x.1.toNat + 2 ^ 51 * x.2.2 + 2 ^ 64 * x.2.1) / 2 ^ 64 = x.2.1 by omega,
      show (x.1.toNat + 2 ^ 51 * x.2.2 + 2 ^ 64 * x.2.1) / 2 ^ 51 % 2 ^ 13 = x.2.2 by omega, UInt64.ofNat_toNat]
  rw [← op (w := F.X.xor (pack o x.1 x.2.1 x.2.2) (F.bp o r e)) (by rw [L.xor, L.up h2 (by omega)]), ← ub] at u
  simp only [recv, setB, ct_set, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, beq_iff_eq, Bool.and_eq_true, scope, z]
  subst ee er
  exact ⟨(), rfl, (), ⟨c, ej ▸ k⟩, Option.bind_eq_some_iff.2 ⟨y, a1, Option.bind_eq_some_iff.2 ⟨pk, a2, u⟩⟩⟩
/-- kind 0's receipts, and Sent of any kind, are PS's on the entry with the box word repacked under its r -/
theorem kind0_exact {pkOf e i k prs} : (F.q 0 = F.X.g → F.recv o P 0 ik pkOf b e i = some g → ∃ r, F.X.recv o P ik pkOf b.pairs (F.unbox o r e.1) i = some g) ∧
    (F.out o P k prs e.1 = some g → ∃ r, F.X.out o P k prs (F.unbox o r e.1) = some g) := by
  have s (r i z) (l : 5 ≠ i) : (F.unbox o r e.1).getD i z = e.1.getD i z := by simp only [unbox, getD_eq_getElem?_getD, getElem?_set_ne l]
  have c (r) : F.X.ct (F.unbox o r e.1) = F.X.ct e.1 := ct_set
  have h (r z) : (F.unbox o r e.1).headD z = e.1.headD z := by obtain ⟨_ | _, _⟩ := e <;> rfl
  refine ⟨fun z u => ?_, fun u => ?_⟩ <;> simp only [recv, out, fin, opn, PS.recv, PS.out, PS.fin, told, plc, pkIn, rOf, scope, PS.scope, c, h, s _ 1 _ (by decide), s _ 2 _ (by decide),
    s _ 3 _ (by decide), s _ 4 _ (by decide), Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.and_eq_true] at u ⊢
  · exact let ⟨_, _, _, a, x, p, y, q, v⟩ := u; ⟨_, (), z ▸ a.1, x, p, y, q, v⟩
  · exact let ⟨x, p, v⟩ := u; ⟨_, x, p, v⟩
theorem once_wit {Fm : Fam o P Hs} {Sg D D2} {ch : List (Blk W × List (Mt W))} (w : WitClean Fm Sg ch D D2) : ((Safe.bodies (ch.map (·.1))).map (·.As.getLast?.getD (zero o))).Nodup := by
  obtain ⟨_, c, Z, zb, H, _⟩ := w
  rw [← zb, map_map]
  refine (Nodup.of_map _ (H.ledger c).oneTx).map_on fun y my z mz e => H.same c my mz (share c (H.body y my).1 (H.body z mz).1 (mem_append_right _ (.head _)) (mem_append_right _ (.head _)) ?_)
  simp only [Function.comp_def, getLast?_eq_getElem?, ← getD_eq_getElem?_getD] at e; exact e
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES: A = A_(c-1) is mined once -/
theorem bytes_once {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) : let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ B)
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      ((Safe.bodies (ch.map (·.1))).map (·.As.getLast?.getD (zero oK))).Nodup) := fun fr kn =>
  (bytesQuad k tr hB h.split.1 fun nc => ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ m))) h.split.2,
    (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp once_wit)
end LedgerRules.ChainCircuits.FL
#print axioms LedgerRules.ChainCircuits.FL.kind0_back
#print axioms LedgerRules.ChainCircuits.FL.kind0_exact
#print axioms LedgerRules.ChainCircuits.FL.bytes_once
