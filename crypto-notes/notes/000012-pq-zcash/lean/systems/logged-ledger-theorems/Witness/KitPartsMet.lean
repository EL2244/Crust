import Join.SealNest
import Join.ClosedNodeType
/-! The parts of a kit exist at the sizes of the rows: signers, sizes, leaf formats, encodings of the leaf protocol, gates and laid slots. -/
open Finset Polynomial Classical Module
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof NarrowNodeRig

/-- A toy third check that reads a gate: the gate j on chosen coefficients of v, weighed by the first coin, plus the constant term of v₀. -/
noncomputable def Gated.gate {K V Gk Gm : Type} [Field K] [Fintype Gm] (ga : Gm → (Gk → K) → K) (j : Gm) (ix : Gk → ℕ) :
    Gated (V' := V) ga (fun _ r v v₀ => v₀.coeff 0 + r.1 * ga j fun n => v.coeff (ix n)) Unit where
  a := 0
  a0 _ _ := lcoeff K 0
  c := 0
  va _ _ _ n := (lcoeff K (ix n), 0)
  g _ r _ i := if i = j then r.1 else 0
  eq := by simp
/-- Over ℚ, with the gate x₀x₁ on the first two coefficients of v, the gate has weight 1 at the coin 1. -/
theorem gated_met : ∃ t : Gated (V' := Unit) (fun (_ : Unit) (x : Fin 2 → ℚ) => x 0 * x 1)
    (fun _ r v v₀ => v₀.coeff 0 + r.1 * (v.coeff 0 * v.coeff 1)) Unit, t.g 0 (1, 0, 0) () () = 1 :=
  ⟨Gated.gate _ () Fin.val, if_pos rfl⟩

section
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
theorem NarrowNodeRig.Full.parts (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) {r : NRow} (k : r.Holds) (K0 : 402 + 1 ≤ r.K) : ∃ Γ sl, let R := T.kit r Γ sl;
    (framed R T.std.w).Built K' K1 (T.Y0 r) r T.wt (· = .app) ∧ (framed R T.std.w).Sized r T.wt (· = .app) ∧
    (∃ A : Signer (bytes T.car) B, (framed R T.std.w).Appr .app A) ∧ (∃ N : LeafFmt (C := T.car) T.sy T.std R .app, Nat.card N.Q = 37) ∧
    ∃ (N : LeafFmt (C := T.car) T.sy T.std R .grp)
      (e : Seven.Enc (C := bytes T.car) (T.tp r).toSeven (gates T.N0) (Option (N.X ⊕ N.Q × (Fin 16 ⊕ Dat N.nS N.zc))) N.Q Unit) (x u ys b : _),
      Nat.card N.Q = 40 ∧ x.id = .grp ∧ (N.lay (p := T.P.p) rfl).Shows x u ys b ∧ (framed R T.std.w).sys.Check x b ∧ e.Reads x (opt _ u) b := by
  obtain ⟨sl, b, -⟩ := T.works r k K0 0 0 (T.Y0 r)
  obtain ⟨⟨_, xh, xs, xn⟩, -, c, -, rfl, -, -, ⟨-, h, u, ys, s⟩, -⟩ := T.pair' r (T.gam r 0 0) sl
  exact ⟨_, sl, b, b.sized k, T.appr r _ sl, ⟨(T.ap r _ sl).toLeafFmt, Nat.card_fin 37⟩,
    Rig.gN (T.isG r _ sl), Rig.gE (T.isG r _ sl), _, u, ys, c, Nat.card_fin 40, rfl, s, h, Rig.gR (T.isG r _ sl) rfl s⟩
end
/-- At the row of 111.1 bits, the kit of four types is built and has the row's sizes, and its approval type has a signer.
Groups and approvals have leaf formats with 40 and 37 columns. The group's seven-round protocol has an encoding, which reads a body in format that passes Check.
The kit is a toy: its group relation has one bit and its approval circuit is not AES. -/
theorem kit_parts_met : ∃ (B K' K1 K E : Type) (_ : Field B) (_ : Field K') (_ : Field K) (_ : Algebra F2 B) (_ : Algebra F2 K) (_ : Algebra B K)
    (_ : Algebra B K') (_ : Algebra K' K) (_ : IsScalarTower B K' K) (_ : IsScalarTower F2 B K) (_ : Fintype B) (_ : Fintype K') (_ : Fintype K)
    (_ : Field K1) (_ : Algebra B K1) (_ : Algebra K1 K) (_ : IsScalarTower B K1 K) (_ : Fintype K1) (_ : Field E) (_ : Algebra E B)
    (_ : Algebra E K) (_ : IsScalarTower E B K) (_ : CharP B 2) (_ : Fintype E)
    (ι : Type) (_ : Fintype ι) (T : Full B K' K1 K ι E (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2)) (r : NRow),
    r ∈ srows ∧ r.bits = 1111 ∧ ∃ Γ sl, let R := T.kit r Γ sl;
    (framed R T.std.w).Built K' K1 (T.Y0 r) r T.wt (· = .app) ∧ (framed R T.std.w).Sized r T.wt (· = .app) ∧
    (∃ A : Signer (bytes T.car) B, (framed R T.std.w).Appr .app A) ∧ (∃ N : LeafFmt (C := T.car) T.sy T.std R .app, Nat.card N.Q = 37) ∧
    ∃ (N : LeafFmt (C := T.car) T.sy T.std R .grp)
      (e : Seven.Enc (C := bytes T.car) (T.tp r).toSeven (gates T.N0) (Option (N.X ⊕ N.Q × (Fin 16 ⊕ Dat N.nS N.zc))) N.Q Unit) (x u ys b : _),
      Nat.card N.Q = 40 ∧ x.id = .grp ∧ (N.lay (p := T.P.p) rfl).Shows x u ys b ∧ (framed R T.std.w).sys.Check x b ∧ e.Reads x (opt _ u) b := by
  obtain ⟨B, K', K1, K, E, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, T, -⟩ := full_exists 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  exact ⟨B, K', K1, K, E, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24,
    _, _, T, s35_60_1a, .head _, rfl, T.parts s35_60_1a_ok (by decide)⟩

theorem NarrowNodeRig.Tow.NNok {B K' K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
    [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι] (T : Tow B K' K ι) (p) :
    (T.NN p).OK := {T.N0ok with}
/-- In the layout on lists of symbols, with a toy permutation, each of the four slots of the four-slot node is laid out over a child of the node's own type. -/
theorem slot_met : ∃ (B K' K : Type) (_ : Field B) (_ : Field K') (_ : Field K) (_ : Algebra F2 B) (_ : Algebra F2 K)
    (_ : Algebra B K) (_ : Algebra B K') (_ : Algebra K' K) (_ : Fintype B) (_ : Fintype K') (_ : Fintype K)
    (_ : IsScalarTower B K' K) (_ : IsScalarTower F2 B K) (ι : Type) (_ : Fintype ι) (T : Tow B K' K ι),
    (T.NN T.p1).OK ∧ (T.NN T.p1).tr = Algebra.trace F2 B ∧ Nonempty (Kids (T.bytes T.p1) (T.NN T.p1) [()] fun _ _ => True) ∧
    ∀ c : Fin 4, ∃ Γ sl, Nonempty (Slot (T.bytes T.p1) (T.NN T.p1) [()] (fun _ _ => True) c Γ sl) := by
  obtain ⟨B, K', K, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, ⟨T⟩⟩ := tow_exists
  exact ⟨B, K', K, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, _, _, T, T.NNok _, rfl, ⟨T.kids _⟩, T.slot⟩
end LoggedLedger
#print axioms LoggedLedger.gated_met
#print axioms LoggedLedger.kit_parts_met
#print axioms LoggedLedger.slot_met
