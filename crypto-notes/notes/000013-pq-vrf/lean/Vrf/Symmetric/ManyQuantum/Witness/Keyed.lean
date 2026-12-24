import Vrf.Symmetric.ManyQuantum.Witness.Figures
import Vrf.Symmetric.ManyQuantum.Proof.NamedKeyed
/-! # Named hashes with keyed coins and no sent salt, for many owners -/
noncomputable section
namespace Vrf.Symmetric.ManyQuantum
open Classical Vole Qrom AsconVrf AsconVrf.Many Quantum.Witness
open Vrf.Core hiding Played
open Common hiding right PK Block
theorem namedKeyed : AsconVrf.Many.NamedKeyed := AsconVrf.Many.namedKeyedAny Main.ideal Vole.leanSalted
namespace Witness
/-- **Named hashes,** with a key of 256 bits for the coins of each owner and a salt of 256 bits that is not sent. -/
def NamedKeyedAt : Prop := EachSet fun Γ b =>
  let z := sizesAt b; let N := AsconVrf.namedKeyed Input Γ 136 z (.keyed () 0); let X := (wholeKeyed Input Γ 136 z (.keyed () 0)).tells
  ∀ m μ (A : Calling (N.outputsAny m Cipher.Dg)) q d h n, Many.Meets A q d h n → Within q d h n m →
    Level Pt.law m ((N.simulatorAny X m _ (unif _) (unif _)).delta (Normal.world (hashWorld Input Γ 136 z) _ μ) (fun _ => μ) A.real)
      ((passing _ (X.teller m)).run ((passing _ (N.renamerAny m)).run ((passingLayer _ (Normal.toValues id Normal.named μ)).run A)))
theorem namedKeyedAt : NamedKeyedAt := eachSet fun Γ b v => by
  intro z N X m μ A q d h n hA w
  have s := leanSizes (lean Input Γ 136 z (.keyed () 0) 0) (Fintype.card_fin _) v.trees v.turns (Real.card_bits 256)
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level le_rfl (namedKeyed In Γ 136 z (.keyed () 0) trivial v.exact (finite_at Γ z (.keyed () 0) .hashed) rfl
    (by omega) 128 m μ A q d h n hA) ?_
  refine salted_le card_bits s.1 s.2 (le_of_eq (congrArg (1 / ·) card_bits)) (stuck_nonneg _) (v.stuck z rfl rfl rfl ..) (sq_nonneg _)
    (w.work (c := h) (by linarith)) n0 w.few ?_
  show 0 + _ / (Fintype.card (Bits (Fin 256)) : ℝ) ≤ _
  rw [card_bits, zero_add]
  exact (square_le (sq_nonneg _) (w.work (by linarith))).trans (by norm_num)
end Witness
end Vrf.Symmetric.ManyQuantum
