import Join.MixedNodeSizes
import Join.RaidBytes
import Join.LedgerReading
/-! The bounds in the mean and the bounds on theft, from the merge proofs' weights: Both, with slices that are the parse of the word. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig.Rig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K' C.K ι} {x : Fin (4 * 31 + 3) ↪ C.K}
  {D : Std C} {Ω : Type} [Fintype Ω] {ν : Law Ω} {R0 S : Ω → Kit (bytes C)} {hR : ∀ a, (R0 a).h = hB T.sy T.P.p} {r0 : (bytes C).Rec}
  {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {k2 : C.Ty → ℕ} {kind : Ω → ∀ id, Lf (bytes C) ⊕ Nd (bytes C) 63 (k2 id)}
  {emb : ∀ id, (Fin (63 + 1) × Fin (k2 id + 1) → C.K) → C.Word} {slice : Ω → C.Ty → C.Hd → C.Sl → List (bytes C).Rec → ℕ → C.Word → (bytes C).Body}
  {r : NRow} {π : C.Ty → C.Hd → C.Sl → ℝ} {ap : C.Ty → Prop}
  {Bs Ks Kt Yy J L Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] [Field L]
  (row : r ∈ srows)
  (h : ∀ a, Both K1 T x D (hR a) r0 p (framed (sizes (S a) k2 (kind a) emb (S a).slice) D.w) k2 (kind a) emb r π ap)
  (hn : ∀ a id, D.node id = false ↔ (kind a id).isLeft)
  (sl : ∀ a, Parsed K1 T x D (hR a) r0 p (framed (sizes (S a) k2 (kind a) emb (S a).slice) D.w) k2 (kind a) emb (slice a))
include row h hn sl
section
open WitnessLedger WitnessLedger.Real
/-- **spec_mean from the weights.** -/
theorem both_mean (V : Ω → Side L) (G : ∀ _a, _) (X : ∀ a, Told (framed_is (sizes (S a) k2 (kind a) emb (slice a)) D.w) (V a).par (G a))
    (Θ : ∀ a, Closer Bs Ks Kt Yy J (X a).toReads (G a) Bk) (N : ℝ) (n : ℕ) : (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → (∀ a, (X a).Fd ≤ 8 * n) →
    Mean (C := bytes C) (R := fun a => framed (sizes (S a) k2 (kind a) emb (slice a)) D.w) r (r.W r.cm) N n ν
      (fun a => ((X a).bare.reading (Θ a).seals (Θ a).call).game) (fun _ (k : Bool) => bif k then r.W 64 else r.W r.dg) (fun _ => .refl Bool) →
    ν.E (fun a => (X a).p.val (fun _ => (G a).μ) (fun tr o => ind ((X a).bare.Broken tr ((Θ a).seals.v9 (tr ∘ (Θ a).call) id o)))
      fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  spec_mean (fun a => sizes (S a) k2 (kind a) emb (slice a)) V hn G X Θ r π ap N n row fun a => (h a).built_of (bytesB T.sy T.P.p D (R0 a) (hR a)) (sl a)
/-- **raid_bytes from the weights**, at the widths of the format. -/
theorem both_raid {K0 K0' Us : Type} [Fintype Us] {σ : Ser p} {Z : Circ E C.K (Cs × Bool) Gc 7} {P : Z.Block K0 (Fin 7)} {F : Z.Block K0' (Fin 3)} {wit rd}
    {Q : Ω → p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal} {U : ∀ o, Press σ (Q o) (sizes (S o) k2 (kind o) emb (slice o)) D.w P F wit}
    (V0 : Side C.K) (hm : Ω → Hm C.K) (Tu : ∀ o, Setup (U o) {V0 with hm := hm o} Us rd) (u : Unif ν hm) (hU : Fintype.card Us ≤ 2 ^ 254) (δ n m : Ω → ℕ)
    (G : ∀ a, Spec (framed (sizes (S a) k2 (kind a) emb (slice a)) D.w).sys) (c : C.Cl) : ∀ (d0 : ∀ _o, _) (b0 : ∀ _o, _) (o0 : ∀ _o, _),
    let X := fun o => (Tu o).world (Calls.fl _) 0 (δ o) (d0 o) (b0 o) (o0 o) (fun _ => .done (o0 o)) fun _ => trivial
    ∀ (Θ : ∀ o, Closer Bs Ks Kt Yy J (X o).toReads (G o) Bk) (t : ∀ o Ys, Pw (G o) ((X o).Pv Ys) _)
      (costs : ∀ o Ys, Pw.Costs (t o Ys) (n o) (m o)) (idle : ∀ _o, _),
    let W := fun o => (Θ o).raid (t o) (costs o) (idle o)
    ∀ (N : ℝ) (Tm : ℕ) (prf prp key : ℝ), (Tm : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → (∀ a, m a ≤ 8 * Tm) →
    Mean (C := bytes C) (R := fun a => framed (sizes (S a) k2 (kind a) emb (slice a)) D.w) r (r.W r.cm) N Tm ν (fun a => (W a).world.game)
      (fun _ (k : Bool) => bif k then r.W 64 else r.W r.dg) (fun _ => .refl Bool) →
    ν.E (fun a => (W a).world.salts) ≤ prf → ν.E (fun a => (W a).world.words) ≤ prp →
    ν.E (fun a => (W a).world.Hit (fun Ys => ((W a).world.Pv Ys).kl) fun Ys => ((W a).world.Pv Ys).first) ≤
      ν.E (fun a => (W a).world.Hit (fun _ => Law.uniform (Wd 60)) fun Ys e _ => ((Tu a).on Ys).qf c e) + key →
    ν.E (fun a => (W a).Pr (Raid.Stolen (X a))) + 1 / 2 ^ 69 ≤
      r.level + prf + prp + (2 * (Tm ^ 2 / 2 ^ 480 + key) + Tm ^ 2 / 2 ^ 256) + Fintype.card Us / 2 ^ 119 :=
  fun d0 b0 o0 Θ t costs idle N Tm prf prp key => raid_bytes (Y := fun _ => D.w) V0 hm Tu u hU δ n m row
    (fun a => (h a).built_of (bytesB T.sy T.P.p D (R0 a) (hR a)) (sl a)) G c d0 b0 o0 Θ t costs idle _ N _ _ Tm prf prp key
    fun a => std_widths _ (hn a) r le_rfl ⟨(srows_sealed r row).holds.W0 _, (srows_sealed r row).holds.W0 _⟩
end
open BranchLedgers BranchLedgers.Real in
/-- **The same across branches**, for devices of several approval types. -/
theorem both_theft {K0 K0' Us I : Type} [Fintype Us] {σ : Ser p} {Z : Circ E C.K (Cs × Bool) Gc 7} {P : Z.Block K0 (Fin 7)} {F : Z.Block K0' (Fin 3)} {wit rd}
    {Q : Ω → I → p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal}
    {U : ∀ o j, Press σ (Q o j) (sizes (S o) k2 (kind o) emb (slice o)) D.w P F wit}
    (V0 : Side C.K) (hm : Ω → Hm C.K) (Tu : ∀ o, BranchTops.Setup (U o) {V0 with hm := hm o} Us rd) (u : Unif ν hm) (hU : Fintype.card Us ≤ 2 ^ 254)
    (δ : ∀ o, (Side.par {V0 with hm := hm o}).Sched) (n m : Ω → ℕ)
    (G : ∀ a, Spec (framed (sizes (S a) k2 (kind a) emb (slice a)) D.w).sys) (c : C.Cl) : ∀ (d0 : ∀ _o, _) (b0 : ∀ _o, _) (o0 : ∀ _o, _),
    let X := fun o => (Tu o).world (Calls.fl _) 0 (δ o) (d0 o) (b0 o) (o0 o) (fun _ => .done (o0 o)) fun _ => trivial
    ∀ (Θ : ∀ o, BranchTops.Closer Bs Ks Kt Yy J (X o).toReads (G o) Bk) (t : ∀ o Ys, BranchTops.Pw (G o) ((X o).Pv Ys) _)
      (costs : ∀ o Ys, BranchTops.Pw.Costs (t o Ys) (n o) (m o)) (idle : ∀ _o, _),
    let W := fun o => (Θ o).raid (t o) (costs o) (idle o)
    ∀ (N : ℝ) (Tm : ℕ) (prf prp key : ℝ), (Tm : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → (∀ a, m a ≤ 8 * Tm) →
    BranchTops.Mean (C := bytes C) (R := fun a => framed (sizes (S a) k2 (kind a) emb (slice a)) D.w) r (r.W r.cm) N Tm ν (fun a => (W a).world.game)
      (fun _ (k : Bool) => bif k then r.W 64 else r.W r.dg) (fun _ => .refl Bool) →
    ν.E (fun a => (W a).world.salts) ≤ prf → ν.E (fun a => (W a).world.words) ≤ prp →
    ν.E (fun a => (W a).world.Hit (fun Ys j => (((W a).world.Pv Ys).at j).kl) fun Ys => ((W a).world.Pv Ys).first) ≤
      ν.E (fun a => (W a).world.Hit (fun _ _ => Law.uniform (Wd 60)) fun Ys e _ => ((Tu a).on Ys e.1).qf c e.2) + key →
    ν.E (fun a => (W a).Pr (BranchTops.Raid.Stolen (X a))) + 1 / 2 ^ 69 ≤
      r.level + prf + prp + (2 * (Tm ^ 2 / 2 ^ 480 + key) + Tm ^ 2 / 2 ^ 256) + Fintype.card Us / 2 ^ 119 :=
  fun d0 b0 o0 Θ t costs idle N Tm prf prp key => BranchTops.raid_bytes (Y := fun _ => D.w) V0 hm Tu u hU δ n m row
    (fun a => (h a).built_of (bytesB T.sy T.P.p D (R0 a) (hR a)) (sl a)) G c d0 b0 o0 Θ t costs idle _ N _ _ Tm prf prp key
    fun a => std_widths _ (hn a) r le_rfl ⟨(srows_sealed r row).holds.W0 _, (srows_sealed r row).holds.W0 _⟩
end LoggedLedger.WideNodeRig.Rig
