import PlainWords.HistoryLeaves
import RecursiveVerifier.WideShapeCounts
import LedgerRules.ClosedTestsHold
/-! Parts of recAll and svOk that read no circuit file, evaluated by the kernel at the test parameters. -/
set_option maxRecDepth 100000
namespace PlainRecursion
open CompiledCircuits RecursiveGate RecursiveVerifier DerivationTables Kit
/-- Each of the 16 ids has proof parameters with a certificate that every round errs with probability at most 2^-132. -/
theorem shapes : ids.toFinset.card = 16 ∧ ∀ i ∈ ids, ∃ x, code ((Shp.shape i)[6]! / 2 ^ 32) x = (Shp.shape i).toList ∧ x.elim Shp.ok Shw.ok := by
  refine ⟨by decide +kernel, fun i m => ?_⟩
  have e := (by decide +kernel : ∀ i ∈ ids, Shp.shape i = Shp.shape 65 ∨ Shp.shape i = Shp.shape 18 ∨ Shp.shape i = Shp.shape 16 ∨ Shp.shape i = Shp.shape 5) i m
  rcases e with e | e | e | e <;> rw [e]
  exacts [⟨.inl shO, by decide +kernel, shapes_ok.2.2.2⟩, ⟨.inr swD, by decide +kernel, wide_ok.2⟩, ⟨.inr swW, by decide +kernel, wide_ok.1⟩, ⟨.inl shZ, by decide +kernel, shapes_ok.1⟩]
theorem params : testCfg.next testCfg = true := by decide +kernel
theorem fit : fitB = true := by decide +kernel
theorem order : MaskedVerifierText.firstOk (HiddenChild.text (HiddenChild.SP chid)) 62 = true := by decide +kernel
theorem layoutH : HiddenChild.okAll (HiddenChild.chid chid) = true := by decide +kernel
theorem layoutS : ServiceTables.okAll (ServiceTables.chid chid) = true := by decide +kernel
/-- For history proofs, the bound of rare needs no check. -/
theorem rareH {Q : ℕ} (q : Q ≤ 2 ^ 131) : TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ Cfg.AllK chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := chid) (HiddenChild.okAll_chid _) (HiddenChild.omOk_true _) q A b)
#print axioms rareH
#print axioms shapes
#print axioms layoutS
end PlainRecursion
