import CircuitMinimization.Basic.Learner
import CircuitMinimization.Definitions
import BlockCiphers.Standard.Translation.Foundations
import BlockCiphers.Standard.Translation.Learning
import Bridges.ThreeXors.Conclusions
import Shared.Cryptography.Monotonic

/-! # From the working vocabulary to the definitions

The heart of the proof stands on *Three XORs* and speaks its language (see Basic.lean). It produces a scheme, and from an attack on that
scheme a learner. These are a scheme and a learner in the sense of the statements. -/

noncomputable section
namespace CircuitMinimization
open Complexity BlockCiphers.Standard

theorem HasLearner.learnable {n s T : ℕ} (h : HasLearner n s T) : Learnable n s T := by
  obtain ⟨R, A, size, learns⟩ := h
  refine CanLearn.of_rational (.of_coins A (fun r => hasCirc_iff.1 (size r)) ?_)
  rintro f _ ⟨small, m, x, rfl⟩
  have rare := learns f (hasCirc_iff.2 small) (.of (Fin (m + 1))) x
  simp only [error, ex_unif_eq, pr_unif_eq_pr] at rare
  simpa only [predictionError_law] using rare

/-- Translating the attacker costs two bits of security. -/
theorem exists_polyTimeScheme {E : ℕ → ThreeXors.Scheme} (key : ThreeXors.PolyTime _ _ fun t => (E t).key)
    (encrypt : ThreeXors.PolyTime _ _ fun t => (E t).enc) (decrypt : ThreeXors.PolyTime _ _ fun t => (E t).dec) :
    ∃ E' : PolyTimeScheme, ∀ {t β}, (E t).CCA (2 ^ (β + 2)) → E'.CcaSecure t (2 ^ β) :=
  ⟨⟨_, _, _, _, Bridges.isEfficient_toEncryption key encrypt decrypt .self⟩,
    fun secure => Bridges.secure_of_cca secure (Nat.two_pow_pos _) (by rw [pow_add]; omega)⟩

theorem PolyTimeScheme.CcaSecure.mono {E : PolyTimeScheme} {t S T : ℕ} (h : E.CcaSecure t T) (pos : 0 < S) (le : S ≤ T) :
    E.CcaSecure t S :=
  have laxer : (1 / T : ℝ) ≤ 1 / S := by gcongr
  ⟨h.1.mono laxer, h.2.mono le laxer⟩

end CircuitMinimization
