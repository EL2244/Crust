import Join.WorkingNode
import Join.WideSlotOverFour
import Join.AllPremisesMet
/-! Lemmas for the four-slot node at j = 35: its Check is the same in any two kits that hold it, and its data (`Rig`) exist on any tower of fields. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame WitnessLedger WitnessLedger.Real
theorem WideNodeRig.Rig.IsFour.same {B K' ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
    [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] {T : WideNodeRig.Rig B K' C.K ι}
    {ch sl ev ls D} {R R' : Kit (bytes C)} {x : (bytes C).Rec} {b} (h : T.IsFour ch sl ev ls D R x.id) (h' : T.IsFour ch sl ev ls D R' x.id)
    (en : R.en = R'.en) (c : (framed R D.w).sys.Check x b) : (framed R' D.w).sys.Check x b := by
  obtain ⟨a : ∀ i ≤ R.sys.last _, _ = D.w.D R.h _ _, f : ∀ p ∈ R.sys.pos _ (x.st (R.sys.last _)).ρ, _ = R.depth _ ∧
    climbH R.h _ _ (R.h _) _ _ = R.cap _ _ _, c⟩ := c
  rw [h.last.1, h.h, ← h'.h, ← h'.last.1] at a f
  rw [h.last.2, h.pos, h.cap, ← h'.last.2, ← h'.pos, ← h'.cap] at f
  exact ⟨a, f, (h'.acc x b rfl).mpr (by rw [Kit.dn, ← en]; exact (h.acc x b rfl).mp c)⟩
namespace WideNodeRig.Rig
variable {B K' K1 K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] (T : Rig B K' K ι) (r : NRow)
theorem NNok (p) : (T.NN p).OK := {T.N0ok with}
theorem pk0 (c b) (n : b ∉ Set.range a2) : (rebase T.N0 T.A.1).pk c b = 0 := funext₂ fun i t => (congrArg (dn _ · i)
  (funext fun _ => sum_eq_zero fun z _ => if_neg fun h => n ⟨z.1, h.1.symm⟩)).trans (congrFun (dn_zero _) i)
def Cg := T.Ch
noncomputable instance : Inhabited T.Cg := ⟨(0, 0, 0, (default : T.toTow.Ch).2.2.2.1, default)⟩
end WideNodeRig.Rig
open FlatLedger.Gate in
/-- On any tower there is such a rig, with the permutation, entry 64 (5y + x) + z for a bit of the state, the product
gate 233, and swap lists. -/
theorem WideNodeRig.rig {B K' K1 K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
    [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι] [Field K1] [Algebra K1 K]
    [Fintype K1] (T : NarrowNodeRig.Tow B K' K ι) (c1 : Fintype.card K1 = 2 ^ 64) (A) : ∃ (X : WideNodeRig.Rig B K' K KI) (ρ sg : _), X.P = keccak ρ sg ∧
      X.A = A ∧ X.sy (0, 0) = 0 ∧ X.xg 89 = .X 1622 * .X 1623 ∧ ∀ x, algebraMap K1 K x ≠ X.τ := by
  have := Module.Finite.of_basis T.β
  have v5 := ZMod.val_lt (n := 5)
  have v6 := ZMod.val_lt (n := 64)
  let ρ : (KI × ZMod 5) ⊕ Fin 4 ⊕ Unit ↪ Fin 1640 := ⟨Sum.elim (fun x => ⟨64 * (5 * x.1.1.val + x.2.val) + x.1.2.val, by
      have := v5 x.1.1; have := v5 x.2; have := v6 x.1.2; omega⟩) (Sum.elim (fun o => ⟨1600 + o, by omega⟩) fun _ => 1620), by
    rintro (⟨⟨a, b⟩, c⟩ | a | a) (⟨⟨d, e⟩, f⟩ | d | d) x <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, ← (ZMod.val_injective _).eq_iff, reduceCtorEq] at x ⊢ <;>
      (try have := v5 a; have := v6 b; have := v5 c) <;> (try have := v5 d; have := v6 e; have := v5 f) <;> omega⟩
  obtain ⟨τ, hτ⟩ := not_forall.mp fun x : Function.Surjective (Sum.elim (algebraMap K' K) (algebraMap K1 K)) =>
    absurd (Nat.card_le_card_of_surjective _ x) (by
      rw [T.cK, Nat.card_sum, Module.natCard_eq_pow_finrank (K := B), T.cB, finrank_eq_card_basis T.κ', Nat.card_eq_fintype_card, c1]; norm_num)
  have sy : Byte × Byte ≃ B := Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card (α := B), T.cB]; simp)
  exact ⟨⟨{T with P := keccak ρ (LinearEquiv.ofFinrankEq (R := F2) _ ((Fin 68 → B) × (Fin 4 → K)) (by
      simp [finrank_pi_fintype, finrank_eq_card_basis T.β, T.rK])).toAddEquiv, cι := by simp},
    ⟨fun x => by have := v5 x.1.1; have := v5 x.2; have := v6 x.1.2; show 64 * _ + _ < _; omega, fun _ => rfl, rfl⟩,
    sy.trans (.subRight (sy (0, 0))), fun _ => .X 1622 * .X 1623, fun _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp),
    fun _ v v' h => by simp only [map_mul, MvPolynomial.eval_X, h 1622 (.inr (by decide)), h 1623 (.inr (by decide))], τ,
    fun x e => hτ ⟨.inl x, e⟩, T.βK, T.pts _, T.pts _, T.pts _, T.pt,
    (ClaimLayer.layout_exists T.β (X ^ 2 + X) (by monicity!) (by compute_degree!) (by norm_num)).choose,
    (ClaimLayer.layout_exists T.β X monic_X natDegree_X le_rfl).choose, A, .swap (by decide) (by norm_num), .swap (by decide) (by norm_num)⟩,
    _, _, rfl, rfl, sub_self _, rfl, fun x e => hτ ⟨.inr x, e⟩⟩
end LoggedLedger
