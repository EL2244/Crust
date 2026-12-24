import Join.WeightsToBounds
/-! The proved node tables (Both) feed the branch top. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig.Rig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K' C.K ι} {x : Fin (4 * 31 + 3) ↪ C.K}
  {D : Std C} {Ω : Type} [Fintype Ω] {R0 S : Ω → Kit (bytes C)} {hR : ∀ a, (R0 a).h = hB T.sy T.P.p} {r0 : (bytes C).Rec}
  {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {k2 : C.Ty → ℕ} {kind : Ω → ∀ id, Lf (bytes C) ⊕ Nd (bytes C) 63 (k2 id)}
  {emb : ∀ id, (Fin (63 + 1) × Fin (k2 id + 1) → C.K) → C.Word} {slice : Ω → C.Ty → C.Hd → C.Sl → List (bytes C).Rec → ℕ → C.Word → (bytes C).Body}
  {r : NRow} {π : C.Ty → C.Hd → C.Sl → ℝ} {ap : C.Ty → Prop}
  {Bs Ks Kt Yy J L Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] [Field L]
/-- **branch_spec from the weights**, for any slices that are the parse of the word. -/
theorem both_branch (ν : Law Ω) (row : r ∈ srows)
    (h : ∀ a, Both K1 T x D (hR a) r0 p (framed (sizes (S a) k2 (kind a) emb (S a).slice) D.w) k2 (kind a) emb r π ap)
    (hn : ∀ a id, D.node id = false ↔ (kind a id).isLeft)
    (sl : ∀ a, Parsed K1 T x D (hR a) r0 p (framed (sizes (S a) k2 (kind a) emb (S a).slice) D.w) k2 (kind a) emb (slice a))
    (V : Ω → BranchLedgers.Real.Side L) (G : ∀ _a, _) (X : ∀ a, BranchTops.Told (framed_is (sizes (S a) k2 (kind a) emb (slice a)) D.w) (V a).par (G a))
    (Θ : ∀ a, BranchTops.Closer Bs Ks Kt Yy J (X a).toReads (G a) Bk) (N : ℝ) (n : ℕ) : (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → (∀ a, (X a).Fd ≤ 8 * n) →
    BranchTops.Mean (C := bytes C) (R := fun a => framed (sizes (S a) k2 (kind a) emb (slice a)) D.w) r (r.W r.cm) N n ν
      (fun a => ((X a).bare.reading (Θ a).seals (Θ a).call).game) (fun _ (k : Bool) => bif k then r.W 64 else r.W r.dg) (fun _ => .refl Bool) →
    ν.E (fun a => (X a).p.val (fun _ => (G a).μ) (fun tr o => ind ((X a).bare.Broken tr ((Θ a).seals.v9 (tr ∘ (Θ a).call) id o)))
      fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  BranchTops.spec_mean (fun a => sizes (S a) k2 (kind a) emb (slice a)) V hn G X Θ r π ap N n row
    fun a => (h a).built_of (bytesB T.sy T.P.p D (R0 a) (hR a)) (sl a)
end LoggedLedger.WideNodeRig.Rig
#print axioms LoggedLedger.WideNodeRig.Rig.both_branch
