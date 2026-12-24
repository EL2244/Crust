import Vrf.Symmetric.Quantum.Witness.Figures
import Vrf.Symmetric.Quantum.Proof.NamedKeyed
/-! # Named hashes with a key for the coins and no sent salt -/
noncomputable section
namespace Vrf.Symmetric.Quantum
open Classical Vrf.Core Vole Qrom AsconVrf
open Common hiding right
theorem namedKeyed : AsconVrf.NamedKeyed := AsconVrf.namedKeyedHolds Ideal.Main.atAscon Ideal.Main.asconTelling Ideal.Main.asconTelling128
  Vole.leanSalted Ideal.Main.thin
namespace Witness
/-- **Named hashes,** with a key of 256 bits for the coins and a salt of 256 bits that is not sent. -/
def NamedKeyedAt : Prop := EachSet fun Γ b => let N := AsconVrf.namedKeyed In Γ 136 (sizesAt b) (.keyed () 0)
  ∀ μ (A : Calling (N.outputs Cipher.Dg)) q d h n, A.Meets q d h n → Within q d h n →
    Level Pt.law ((N.simulator _ (unif _) (unif _)).delta (Normal.world (hashWorld In Γ 136 (sizesAt b)) _ μ) (fun _ => μ) A.real)
      (passedKeyed In Γ 136 (sizesAt b) (.keyed () 0) μ A)
theorem namedKeyedAt : NamedKeyedAt := eachSet fun Γ b v => by
  intro N μ A q d h n m w
  have i := (namedKeyed In Γ 136 (sizesAt b) (.keyed () 0) μ).2 A q d h n m
  have s := leanSizes (lean In Γ 136 (sizesAt b) (.keyed () 0) 0) (Fintype.card_fin _) v.trees v.turns (Real.card_bits 256)
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level le_rfl i.1 (i.2 trivial v.exact (finite_at Γ (sizesAt b) (.keyed () 0) .hashed) rfl (by omega) 128) ?_
  refine salted_le card_bits s.1 s.2 (le_of_eq (congrArg (1 / ·) card_bits)) (stuck_nonneg _) (v.stuck (sizesAt b) rfl rfl rfl ..) (sq_nonneg _)
    (w.work (c := h) (by linarith)) n0 w.few ?_
  show 0 + _ / (Fintype.card (Bits (Fin 256)) : ℝ) ≤ _
  rw [card_bits, zero_add]
  exact (square_le (sq_nonneg _) (w.work (by linarith))).trans (by norm_num)
/-- A player that calls the permutation and asks for a proof meets the counts. The verifier is that of AsconVrf.hashed, and the prover's
coins take the owner's key. -/
def KeyedMet : Prop := EachSet fun Γ b => let N := AsconVrf.namedKeyed In Γ 136 (sizesAt b) (.keyed () 0)
  let S := N.outputs Cipher.Dg
  Calling.Meets (S := S) (fun _ => right (call (true, 0)) >>= fun _ =>
    (·.1.isSome) <$> left (right (call (R := S.Reply) (.act (.prove 0 0 ()))))) 0 0 1 1 ∧
  (N.scheme.hashed Cipher.Dg).toVerifier = (hashed In Γ 136 (sizesAt b) (.keyed () 0)).toVerifier ∧
  (∀ κ, (Coins.keyed () 0 : Coins sizes.Key sizes.Sent).rekey κ = .keyed () κ) ∧
  ∀ k s w, N.prove k s w = namedUnder (lean In Γ 136 (sizesAt b) (.keyed () 0) 0) Stmt.name k.2 (s, (), fun _ _ => ()) w
theorem keyedMet : KeyedMet := fun _ _ _ _ => ⟨⟨fun _ => (Counted.classical (by
    exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)).mono zero_le_one le_rfl le_rfl le_rfl,
  fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, rfl, fun _ => rfl, fun _ _ _ => rfl⟩
end Witness
end Vrf.Symmetric.Quantum
