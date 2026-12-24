import LedgerRules.ClosedTestsHold
import LedgerRules.UniqueRun
/-! Soundness and extraction for the history proof, with okAll and omOk proved. -/
namespace CompiledCircuits.HiddenChild
open TowerField TowerProofs
open ChildLayoutSteps HiddenFolds
attribute [local irreducible] text okAll OmPolyForm.omOk
/-- the verifier that a circuit must contain is sound round by round: each challenge errs with probability at most 2^-140, and the table that erasure decoding gives meets the rows -/
theorem history_sound (pk) : MaskedVerifierText.Sound (text (SP pk)) (Ar (SP pk)) (fun σ U => ∃ f, DecW pk σ U f ∧ (RH pk).Rows ((pc (text (SP pk))).map σ) ((RH pk).W f)) (1 / 2 ^ 140) :=
  know_sound (okAll_chid pk) (omOk_true pk)
/-- extraction from the log of an ideal cipher, for all circuit files that pass checkAsk -/
theorem history_extract (pk) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × Cell) γ) (hQ : ∀ ω, (P.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.Pr (fun ω => ¬ DownX pk (bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  child_extract (okAll_chid pk) (omOk_true pk) q P hQ
/-- the game allows both directions of the cipher: under every key k, one query shows the image of x, and one query shows the preimage of y -/
theorem both_ways (k : Rows.D × Rows.D) (x y : Rows.Out) : (∃ q j, ∀ ω, (bun.ideal.ans ω q).2 j = ω (.inl k) x) ∧
    ∃ q, ∀ ω, ∃ j, bun.pt (bun.ideal.ans ω q).1 j = (.inl k, (ω (.inl k))⁻¹ y) :=
  ⟨⟨.inl (bun.own (.inl k, x)).1, (bun.own (.inl k, x)).2, fun ω => congrArg (fun p => ω p.1 p.2) (bun.own_pt (.inl k) x rfl)⟩, .inr (⟨.inl k, rfl⟩, y), fun _ => ⟨_, bun.own_pt (.inl k) _ rfl⟩⟩
#print axioms history_sound
#print axioms history_extract
end CompiledCircuits.HiddenChild
