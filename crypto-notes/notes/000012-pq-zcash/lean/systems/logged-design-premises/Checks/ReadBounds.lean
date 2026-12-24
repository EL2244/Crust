import Join.CellReaders
import Join.MixedNodeSizes
import Join.SheafStubBound
/-! The bounds on supply integrity with the decoders fixed: heads and bodies from cells of the block proof's table, slices from the merge proof's word,
witnesses from fixed forms in the decoded rows, and blank defaults. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par WitnessLedger.Real Frame
namespace Frame
section
variable (s : List ℕ → Byte)
/-- Bytes are addressed by lists of numbers. A word of n bytes, a number of n bytes, a flag, a path with its length. -/
def wdAt (n : ℕ) (a : List ℕ) : Wd n := ⟨List.ofFn fun i : Fin n => s (i :: a), List.length_ofFn⟩
def numAt (n : ℕ) (a : List ℕ) : ℕ := val (wdAt s n a).1
def flagAt (a : List ℕ) : Bool := s a ≠ 0
def pathAt (a : List ℕ) : List (Bool × Wd 64) := (List.range (numAt s 1 (0 :: a))).map fun i => (flagAt s (i :: 1 :: a), wdAt s 64 (i :: 2 :: a))
/-- The witness of a group, field by field. -/
def witAt {L : Type} [Field L] (V : Side L) : V.par.Wit where
  kd := wdAt s 64 [0]
  θ := wdAt s 32 [1]
  θ' := wdAt s 32 [2]
  sm := numAt s 8 [3]
  acc := numAt s 2 [4]
  rem := numAt s 2 [5]
  sm' := numAt s 8 [6]
  acc' := numAt s 2 [7]
  rem' := numAt s 2 [8]
  Ds := wdAt s 64 [9]
  w := numAt s 8 [10]
  cap := numAt s 8 [11]
  lmax := numAt s 8 [12]
  ow j := wdAt s 64 [j, 13]
  v' j := numAt s 8 [j, 14]
  ins j := ⟨flagAt s [0, j, 15], wdAt s 32 [1, j, 15], wdAt s 32 [2, j, 15], wdAt s 32 [3, j, 15], wdAt s 32 [4, j, 15], numAt s 8 [5, j, 15],
    numAt s 1 [6, j, 15], numAt s 8 [7, j, 15], wdAt s 32 [8, j, 15], pathAt s [9, j, 15], fun g => ⟨numAt s 32 [0, g, 10, j, 15],
      numAt s 32 [1, g, 10, j, 15], numAt s 32 [2, g, 10, j, 15], numAt s 32 [3, g, 10, j, 15], pathAt s [4, g, 10, j, 15]⟩⟩
  seat := ⟨wdAt s 64 [0, 16], wdAt s 64 [1, 16], numAt s 2 [2, 16], flagAt s [3, 16], wdAt s 48 [4, 16], wdAt s 64 [5, 16], pathAt s [6, 16],
    wdAt s 32 [7, 16]⟩
end
/-- The format with no node type. -/
abbrev Std.flat {C : Car} (D : Std C) : Std C := {D with node := fun _ => false}
/-- Eight bits as a byte, least significant first. -/
def byteOf (b : Fin 8 → F2) : Byte := Fin.ofNat 256 (∑ u, (b u).val * 2 ^ u.1)
section
variable {X : Type} [AddCommMonoid X] [Module F2 X]
variable (X) in
/-- A polynomial of degree at most 4 in linear forms on X. -/
def Quartic := {p : MvPolynomial (X →ₗ[F2] F2) F2 // p.totalDegree ≤ 4}
noncomputable def Quartic.ev (φ : Quartic X) (x : X) : F2 := MvPolynomial.eval (fun l => l x) φ.1
/-- The bytes that the forms φ read off x. -/
noncomputable def formBytes (φ : List ℕ → Fin 8 → Quartic X) (x : X) (a : List ℕ) : Byte := byteOf fun u => (φ a u).ev x
end
variable {B L : Type} [Field B] [Algebra F2 B] [Fintype B] [Field L] {C : Car} [Algebra F2 C.K] [Algebra B C.K] [IsScalarTower F2 B C.K]
  (sy : Byte × Byte ≃ B) {R : Kit (bytes C)} {w : Wire (bytes C)} {V : Side L}
/-- A group type reads its columns at fixed symbols, and each bit of its witness by a fixed form of degree at most 4 in the decoded rows; no header is read.
The default witness is all zeros and the default head is blank. -/
structure Wits (Z : Reads ((fm R w).heads (framed_is R w)) V.par) (d0 : (fm R w).Head) : Prop where
  wit : ∀ id b l, Z.typed id b l → ∃ (T : Tip (bytes C) F2 B) (spot : T.W → ℕ) (φ : List ℕ → Fin 8 → Quartic T.Rows), R.kind id = .inl T.lf ∧
    (∀ s x, T.col s x = rdS sy s (spot x)) ∧ ∀ hd x, Z.wit (T.wit hd x) = witAt (formBytes φ x) V
  w0 : Z.wit Z.w0 = witAt 0 V
  d0 : d0 = (blank R w).2.2
/-- **What the extractor's decoder gives the ledger** at a group type: the fields read off the rows that the seven-round decoder returns. -/
theorem Wits.dec {Z : Reads ((fm R w).heads (framed_is R w)) V.par} {d0} (h : Wits sy Z d0) {id b l} (t : Z.typed id b l) :
    ∃ (T : Tip (bytes C) F2 B) (φ : List ℕ → Fin 8 → Quartic T.Rows), R.kind id = .inl T.lf ∧ ∀ hd τ past cl ps,
      Z.wit ((framed R w).sys.Dec id hd τ past cl ps) = witAt (formBytes φ (T.dec hd ps τ past)) V := by
  obtain ⟨T, -, φ, k, -, e⟩ := h.wit id b l t
  refine ⟨T, φ, k, fun hd τ past cl ps => Eq.trans (congrArg Z.wit ?_) (e hd _)⟩
  show (R.kind id).elim (fun Z => Z.dec hd ps τ past) _ = _
  rw [k]; rfl
end Frame
variable {C : Car} {B K4 K1 Cp Bs Kt Yy Jb Bk L J I A1 A2 T2 Eq σ Q : Type} [Field B] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K]
  [IsScalarTower F2 B C.K] [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] [Field Bs] [Fintype Bs] [Algebra Bs C.K] [Field Kt] [Fintype Kt]
  [Algebra F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype Jb] [Field L] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2]
  [Fintype Eq] {M : NodeRounds.Sys F2 B C.K J I A1 A2 T2 Eq σ Q}
section
variable {sy : Byte × Byte ≃ B} {p : St B C.K (Fin 68) (Fin 4) → St B C.K (Fin 68) (Fin 4)} (R : Kit (bytes C)) (V : Side L) (D : Std C)
  {R0 : Kit (bytes C)} {Zs : Sponge B C.K Cp} {Y : Bytes R0.sys Zs}
/-- **sealed_spec with the block proof's and the witnesses' decoders fixed.** No hypothesis relates the block proof's rows to the items' tests. -/
theorem sealed_read (hn : ∀ id, D.node id = false ↔ R.leaf id) {G} (X : Told (framed_is R D.w) V.par G) {a : Base Yy p sy X.toReads}
    {t : Cells a M Bs Kt Jb Bk} (u : t.Calls G) (_ : Wits sy X.toReads X.d0.2) {r : NRow} (row : r ∈ srows) {π ap}
    (built : (framed R D.w).Built K4 K1 Y r π ap) {N : ℝ} {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ r.bits) (hN : N ≤ 2 ^ 46) (fields : X.Fd ≤ 8 * T) :
    let Θ := u.closer; let Γ := (X.bare.reading Θ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q T N (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * T / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  sealed_spec R V hn X u.closer row built hT hN fields
/-- **stage1_spec with all decoders fixed**: there are no slices in the first stage. -/
theorem stage1_read {G} (X : Told (framed_is R D.flat.w) V.par G)
    {a : Base (D := D.flat) Yy p sy X.toReads} {t : Cells a M Bs Kt Jb Bk} (u : t.Calls G) (_ : Wits sy X.toReads X.d0.2)
    {r : NRow} (kit : r.Holds) (K0 : r.K = 0) {π ap} (built : (framed R D.flat.w).Built K4 K1 Y r π ap)
    (pay : ∀ id b l, X.typed id b l → ¬ ap id) {c : CRow} (row : c ∈ crows) {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ c.bits) (fields : X.Fd ≤ 8 * T) :
    let Θ := u.closer; let Γ := (X.bare.whole.reading Θ.seals Θ.call).game
    (X.bare.stage1 Θ.seals Θ.call (k := false) (no_node (built.sized kit) K0) fun _ _ _ _ => rfl).flat.Hyp X.Q T (c.W 60) (c.W 62) →
    Γ.M.law.P Γ.ShortCol ≤ c.ch * T / 2 ^ 127 → X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr
      (Θ.seals.v9 (tr ∘ Θ.call) id (X.toReads.whole o)))) (fun _ => none) + 1 / 2 ^ 69 ≤ c.level :=
  stage1_spec R V X u.closer kit K0 built pay row hT fields
end
namespace WideNodeRig.Rig
open ApprovalProof
variable {E Gc Gs Cs Sp Tg : Type} [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs]
  [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K4 C.K Yy} {x : Fin (4 * 31 + 3) ↪ C.K} {D : Std C} {R0 S : Kit (bytes C)}
  {hR : R0.h = hB T.sy T.P.p} {r0 : (bytes C).Rec} {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {k2 kind emb} {r : NRow} {π ap}
/-- **both_spec with all decoders fixed**: slices are the parse of the merge proof's word; the block proof runs the permutation of the merge proofs' gates. -/
theorem both_read (row : r ∈ srows) (h : Both K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb r π ap)
    (hn : ∀ id, D.node id = false ↔ (kind id).isLeft) {slice} (sl : Parsed K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb slice)
    (V : Side L) (G) (X : Told (framed_is (sizes S k2 kind emb slice) D.w) V.par G) {a : Base Yy T.P.p T.sy X.toReads}
    {t : Cells a M Bs Kt Jb Bk} (u : t.Calls G) (_ : Wits T.sy X.toReads X.d0.2) (N : ℝ) (n : ℕ) : (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n →
    let Θ := u.closer; let Γ := (X.bare.reading Θ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  both_parsed row h hn sl V G X u.closer N n
end WideNodeRig.Rig
end LoggedLedger
#print axioms LoggedLedger.Frame.Wits.dec
#print axioms LoggedLedger.sealed_read
#print axioms LoggedLedger.stage1_read
#print axioms LoggedLedger.WideNodeRig.Rig.both_read
