import SuperlinearShares.Basic.Schemes

/-!
# A step of one secret's length

Lemma 9.6. The bounds for graphs and for the Latin square use correctness and privacy only through this lemma.
-/

namespace SuperlinearShares.Scheme

open Finset

variable {P K : Type} {σ : Scheme P K} {Γ : AccessStructure P} {η₁ η₂ : ℝ}

theorem IsPerfectFor.nearly (h : σ.IsPerfectFor Γ) : σ.IsNearlyPerfectFor Γ 0 0 :=
  ⟨fun A hA => by rw [h.correctness A hA, zero_mul], fun A hA => by rw [h.privacy A hA, zero_mul]⟩

/-- If two parties complete the set `F` together but not individually, then given `F` and the secret, their shares have
a secret's length of information in common. -/
theorem IsNearlyPerfectFor.step [DecidableEq P] (h : σ.IsNearlyPerfectFor Γ η₁ η₂) {v w : P} {F : Finset P}
    (hv : ¬Γ.Authorized (insert v F)) (hw : ¬Γ.Authorized (insert w F)) (both : Γ.Authorized (insert v (insert w F))) :
    (1 - η₁ - 2 * η₂) * σ.secretEntropy ≤
      (σ.entropyGiven σ.secret).cond v F - (σ.entropyGiven σ.secret).cond v (insert w F) := by
  have given (A) : (σ.entropyGiven σ.secret).joint A =
      (σ.entropyGiven fun _ => ()).joint A - σ.law.mutualInfo σ.secret (σ.view A) := by
    rw [Law.mutualInfo_comm]
    simp [entropyGiven, Law.mutualInfo]
  have together : σ.law.mutualInfo σ.secret (σ.view (insert v (insert w F))) =
      σ.secretEntropy - σ.law.condEntropy σ.secret (σ.view (insert v (insert w F))) := rfl
  simp only [Polymatroid.cond, given]
  linarith [(σ.entropyGiven fun _ => ()).diminishing v (subset_insert w F), h.privacy _ hv, h.privacy _ hw,
    h.correctness _ both, σ.law.mutualInfo_nonneg σ.secret (σ.view F)]

end SuperlinearShares.Scheme
