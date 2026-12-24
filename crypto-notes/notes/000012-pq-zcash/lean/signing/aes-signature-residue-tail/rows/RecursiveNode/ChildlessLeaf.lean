import RecursiveNode.NodeOnBytes
import LedgerRules.GlueRowsToSteps
/-! The hash-signer registry: the S file as a childless leaf. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits CompiledCircuits.FrameRows List
variable {Lg : Leaf.Calls} {I : Inst} {P : Par} {Hs : Hist} {sg lk rr : W4 → W4 → Bool} {d : Nat} {alg : U} {x : Ob}
/-- rows of sig, with sg at its ports (row texts Gs met), give the step and its clause of Files -/
theorem file_app2 (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) (s : x.Sat Lg) {ns r0 Gs j p L gs} (k : Frm x ns) (on : ∀ c, P.off c = false) (l : r0 ≤ 2 ^ d)
    (c : (sR P (quorum r0 d alg)).checkCL I.cv Gs x.1.b x.1.cap j true p L gs = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4) : let i := Tr.sin.ofVars (.blank P (quorum r0 d alg)) (wit L decW x.2); let w := { i.2 with auth := [] }
    App2 I P Hs sg lk rr d alg x [.baseStep (.s i.1 w)] ∧ ((∀ y ∈ SIn.ports (val I.o) P (quorum r0 d alg) i, sg y.1 y.2) → ∃ u, ∀ au, u ∈ au → Files I.o P Hs sg d alg au [.baseStep (.s i.1 w)]) ∧
    Mets realC Gs (((sR P (quorum r0 d alg)).port (val I.o) (wit L decW x.2)).flatMap fun y => (encW y).l) (gs.map fun g i => ev x.2 (g.2.var i)) := by
  intro i w
  obtain ⟨_, _, ⟨a, rfl, rfl⟩, e, m⟩ := leaf_rows hL I.real s.1 s.2.1 s.2.2 (s_nat P (quorum_nat _ _ _)) c
  rw [← take_append_drop 4 (p.port.map _), f, map_append, map_take, k.2.2] at e
  have sh := (SIn.shape_iff P _ _).2 (Tr.sin.unit_ofVars (.blank P (quorum r0 d alg)) (wit L decW x.2)); have ok := (live_ok P).1 a
  have z := (R_s (Hs := Hs) P I.o).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨sh, ok⟩))
  refine ⟨one (cons.inj e).1 fun _ _ => Option.isSome_of_eq_some ((R_s (Hs := Hs) P I.o).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 sh).1, rfl⟩, ?_⟩))), fun g => ?_, m⟩
  · simp only [Par.ok, S, all_append, Bool.and_eq_true] at ok ⊢; exact ⟨ok.1, rfl⟩
  · obtain ⟨hd, rs, ps, h1, h2, -⟩ := own (sg := sg) _ z (by rw [on]; exact g)
    refine ⟨((val I.o).pk (hd.ns.headD 0) (algW alg) (.ofNat d) 0 :: hd.ws, rs), fun au n y v q r b => ?_⟩
    cases mem_singleton.1 q
    exact pad on ⟨hd, rs, ps, h1, h2, mem_flatMap.2 ⟨_, n, .head _⟩, fun _ z => mem_flatMap.2 ⟨_, n, .tail _ z⟩⟩ (Nat.le_trans l b.1) b.2
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.file_app2
