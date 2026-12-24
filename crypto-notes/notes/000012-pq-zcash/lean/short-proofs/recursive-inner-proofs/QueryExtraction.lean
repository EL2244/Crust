import LedgerRules.ChildStepExtractor
import ServiceChild.StepExtractor
import TowerProofs.TowerLeafRank
/-! Theorem 2 for proofs that are checked by queries, and the sizes of V and S. -/
namespace InnerProofs
open TowerProofs CompiledCircuits

attribute [local irreducible] HiddenChild.text HiddenChild.zs MaskedVerifierText.go HiddenChild.okS
  HiddenChild.ChildOpening.okH OmPolyForm.omOk HiddenChild.ChildOpening.recOf HiddenChild.DecW in
/-- Theorem 2 for H, with BLAKE3's cipher ideal. After `Q` classical calls, except with the
stated probability, every proof that the verifier's text accepts on the log has a table, the one that
`DecW` decodes from the logged columns, which meets the constraints. -/
theorem H_know {pk} (k : HiddenChild.okAll (HiddenChild.chid pk) = true)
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
      (ChildLayoutSteps.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  ChildLayoutSteps.knowH (N := MaskedVerifierText.hf (HiddenChild.text (HiddenChild.SP pk)))
    (HiddenChild.know_sound k o) (by norm_num) q P hQ

attribute [local irreducible] ServiceTables.text ServiceTables.zs IndexedVerifierText.go ServiceTables.okS
  ServiceTables.ServiceOpening.okH ServiceOmPolys.omOk ServiceTables.ServiceOpening.recOf ServiceTables.DecW in
/-- Theorem 2 for Sv, with BLAKE3's cipher ideal. After `Q` classical calls, except with the
stated probability, every proof that the verifier's text accepts on the log has a table, the one that
`DecW` decodes from the logged columns, which meets the constraints. -/
theorem Sv_know {pk} (k : ServiceTables.okAll (ServiceTables.chid pk) = true)
    (o : ServiceOmPolys.omOk (ServiceTables.SP pk) = true) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131)
    (P : OP _ (Rows.In × CellExtract.Cell) γ)
    (hQ : ∀ ω, (P.calls (CellExtract.bun.ideal.ans ω)).length ≤ Q) :
    let t := ServiceTables.text (ServiceTables.SP pk)
    CellExtract.bun.ideal.Pr (fun ω => ¬ (IndexedVerifierText.hf t).Know
      (IndexedVerifierText.go t (ServiceTables.Ar (ServiceTables.SP pk)) t.sp 0 [])
      (fun U a => ∀ σ, HiddenVerifierText.On σ a ∧ σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧
          ServiceTables.Ar (ServiceTables.SP pk) σ →
        ∃ f, ServiceTables.DecW pk σ U f ∧
          (ServiceTables.RH pk).Rows ((ServiceTables.pc t).map σ) ((ServiceTables.RH pk).W f))
      (CellExtract.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  CellExtract.knowH (N := IndexedVerifierText.hf (ServiceTables.text (ServiceTables.SP pk)))
    (ServiceTables.know_sound k o) (by norm_num) q P hQ

/-- At 2^128 calls the bound for Sv, the weaker of the two, is below 1/2 + 2^-11. -/
theorem at_2_128 :
    BlakeCipher.ρ * (2 ^ 128 * (1 / 2 ^ 140) + 1 / 2 * (2 ^ 128) ^ 2 / 2 ^ 256) < (1 / 2 + 1 / 2 ^ 11 : ℝ) := by
  simp only [BlakeCipher.ρ]; norm_num

/-- The shape part of Lf.Ok at the page's sizes, margin 4 (136 bits): V (1584, 644, 26, 2225, 208, 17) and S (1712, 596, 27, 2441, 218, 15) -/
def shp (t nwd NB rho gq xq : ℕ) : ReferenceVerifier.NL := ⟨t, 10, 1, rho, gq, 8, 15, NB, 12, nwd, 0, cbQ, #[], [], fun _ _ _ => 0, fun _ => #[], 1, xq, 8⟩
theorem shape_V : (shp 26 34 3104 209 17 4).Sh ∧ (shp 26 34 3104 209 17 4).kd = 1584 ∧ (shp 26 34 3104 209 17 4).mx = 4 := ⟨⟨rfl, rfl, by decide +kernel, 2225, by simp only [CellTableRel.nlX, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel⟩, by decide +kernel⟩
theorem shape_S : (shp 27 28 3360 219 15 0).Sh ∧ (shp 27 28 3360 219 15 0).kd = 1712 ∧ (shp 27 28 3360 219 15 0).mx = 4 := ⟨⟨rfl, rfl, by decide +kernel, 2441, by simp only [CellTableRel.nlX, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel⟩, by decide +kernel⟩
end InnerProofs
