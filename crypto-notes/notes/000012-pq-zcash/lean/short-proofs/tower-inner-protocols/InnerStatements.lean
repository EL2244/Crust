import CellCircuit.PlaneLayerSoundness
import LedgerRules.ChildStepExtractor
import LedgerRules.ChildStepFromTests
import LedgerRules.MaskedChildStep
import TowerBytes.EndTheorem
import TowerBytes.StepKPlacing
import TowerProofs.BatchRingSwitch
import TowerProofs.Blake3GateRows
import TowerProofs.ChildMcaCertificate
import TowerProofs.IndexedChildLayout
import TowerProofs.KeccakRoundSound
import TowerProofs.MaskedTopTwoLanes
import TowerProofs.NlLeafSoundness
import TowerProofs.SetupSteps
import TowerProofs.TowerLeafRank
/-! Round-by-round soundness and extraction of the four inner protocols of the tower. -/
namespace InnerStatements
open TowerProofs TowerProofs.SliceQuantum TowerProofs.BlakeCipher

/-- Theorem 5 for the wallet proofs, with Keccak-f an ideal permutation. For any family of wallet
formats with distinct first states, `Q` classical calls leave a log from which some accepted proof
does not extract with probability at most `ρ² (Q / 2^132 + (3/4) Q² / 2^256)`, where `ρ = 1 + 2^-256`. -/
theorem wallets_know {ι : Type} {l : ι → Lf} (h : ∀ j, (l j).Ok)
    (ne : Function.Injective fun j => (l j).cid) (Q : ℕ) :
    (FamilyFormats.ideal Lf.κ0 Lf.h0).Rare (fun D => ¬ ∀ j, Lf.KnowU (h j) D) ∅ Q
      (ρ ^ 2 * (Q * (1 / 2 ^ 132) + 3 / 4 * Q ^ 2 / 2 ^ 256)) := by
  have k := Lf.menuC (x := 4) h ne (fun _ => Nat.le_add_right _ _) (by norm_num)
    (S := FamilyFormats.IsStep Lf.κ0) (col := fun z => Fin.ofNat 2 (FamilyFormats.jj Lf.κ0 z))
    (fun _ => id) (fun _ _ a _ => a)
    (fun y z _ _ c => by
      have c : FamilyFormats.jj Lf.κ0 y % 2 = FamilyFormats.jj Lf.κ0 z % 2 := congrArg Fin.val c
      omega)
    ∅ Q (fun _ => 1) ((Ideal.mem_con _).2 fun x m => (Finset.notMem_empty x m).elim)
    (fun x m => (Finset.notMem_empty x m).elim)
  refine fun β A n => (k β A n).trans (le_of_eq ?_)
  simp only [Finset.card_empty, Nat.cast_zero, zero_add, Fintype.card_fin]
  norm_num

section
open TowerProofs.HiddenFolds CompiledCircuits LedgerRules.ChainCircuits
/-- Theorem 4: the history proof at the page's three levels has round error at most 2^-140. -/
theorem history_rounds (pk) :
    (MaskedVerifierText.VH (HiddenChild.RH pk) [s1, s2] s0 64 6 54).Safe (1 / 2 ^ 140)
      (MaskedVerifierText.Near (HiddenChild.RH pk) s0 64 6 54) [] :=
  MaskedVerifierText.VH_safe 64 6 54 (ChildWeights.num HiddenChild.gen (.inl rfl))
    ⟨rfl, rfl, (by decide : 12 ≤ 20)⟩ hcChild mca_hcChild

attribute [local irreducible] HiddenChild.text HiddenChild.zs MaskedVerifierText.go HiddenChild.okS
  HiddenChild.ChildOpening.okH OmPolyForm.omOk HiddenChild.ChildOpening.recOf HiddenChild.DecW in
/-- Theorem 5 for the history proof, with BLAKE3's cipher ideal. After `Q` classical calls, except with the
stated probability, every proof that the verifier's text accepts on the log has a table, the one that
`DecW` decodes from the logged columns, which meets the constraints. -/
theorem history_know {pk} (k : HiddenChild.okAll (HiddenChild.chid pk) = true)
    (o : OmPolyForm.omOk (HiddenChild.SP pk) = true) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131)
    (P : OP _ (Rows.In × ChildLayoutSteps.Cell) γ)
    (hQ : ∀ ω, (P.calls (ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    let t := HiddenChild.text (HiddenChild.SP pk)
    ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ (MaskedVerifierText.hf t).Know
      (MaskedVerifierText.go t (HiddenChild.Ar (HiddenChild.SP pk)) t.sp 0 [])
      (fun U a => ∀ σ, HiddenVerifierText.On σ a ∧ σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧
          HiddenChild.Ar (HiddenChild.SP pk) σ →
        ∃ f, HiddenChild.DecW pk σ U f ∧
          (HiddenChild.RH pk).Rows ((HiddenChild.pc t).map σ) ((HiddenChild.RH pk).W f))
      (ChildLayoutSteps.bun.ideal.log ω P ∅)) ≤ ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  ChildLayoutSteps.knowH (N := MaskedVerifierText.hf (HiddenChild.text (HiddenChild.SP pk)))
    (HiddenChild.know_sound k o) (by norm_num) q P hQ
end

/-- The bounds for the wallet, batch and history proofs are below 1 at 1.11, 1.058 and 1.41 times 2^128
calls, about 2^128.15, 2^128.08 and 2^128.49. -/
theorem bits :
    ρ ^ 2 * (1.11 * 2 ^ 128 * (1 / 2 ^ 132) + 3 / 4 * (1.11 * 2 ^ 128) ^ 2 / 2 ^ 256) < (1 : ℝ) ∧
    ρ ^ 2 * (1.058 * 2 ^ 128 * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (1.058 * 2 ^ 128) ^ 2 / 2 ^ 256) < (1 : ℝ) ∧
    ρ * (1.41 * 2 ^ 128 * (1 / 2 ^ 140) + 1 / 2 * (1.41 * 2 ^ 128) ^ 2 / 2 ^ 256) < (1 : ℝ) := by
  simp only [BlakeCipher.ρ]; refine ⟨?_, ?_, ?_⟩ <;> norm_num
end InnerStatements
