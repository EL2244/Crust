import Shared.Probability.Entropy.Families
import SuperlinearShares.Definitions

/-!
# Shannon's inequalities

A polymatroid is a set function that satisfies Shannon's inequalities. The parts of the paper that use nothing else
about entropy, which are the staircases and the sweeps, are proved for every polymatroid.
-/

noncomputable section

namespace SuperlinearShares

open Finset

/-- `joint A` is the entropy of the shares of `A`. The more has been revealed, the less one more share adds. -/
structure Polymatroid (P : Type) [DecidableEq P] where
  joint : Finset P → ℝ
  joint_empty : joint ∅ = 0
  diminishing : ∀ v {A B}, A ⊆ B → joint (insert v B) - joint B ≤ joint (insert v A) - joint A

variable {P K T β : Type} [DecidableEq P]

namespace Polymatroid

variable (H : Polymatroid P)

/-- `H(v | A)`, what is left of the share of `v` once the shares of `A` have been revealed. -/
def cond (v : P) (A : Finset P) : ℝ := H.joint (insert v A) - H.joint A

theorem cond_anti (v : P) {A B : Finset P} (h : A ⊆ B) : H.cond v B ≤ H.cond v A := H.diminishing v h

theorem cond_nonneg (v : P) (A : Finset P) : 0 ≤ H.cond v A :=
  le_trans (by simp [cond]) (H.cond_anti v (subset_insert v A))

/-- Mutual information is symmetric. -/
theorem cond_sub_cond_comm (v w : P) (A : Finset P) :
    H.cond v A - H.cond v (insert w A) = H.cond w A - H.cond w (insert v A) := by
  simp only [cond, insert_comm v w]
  ring

/-- The total correlation of the shares of the parties `c t`, given those of `A`. -/
def dependence [Fintype T] (c : T → P) (A : Finset P) : ℝ :=
  ∑ t, H.cond (c t) A - (H.joint (univ.image c ∪ A) - H.joint A)

end Polymatroid

namespace Scheme

variable (σ : Scheme P K) (W : σ.Ω → β)

omit [DecidableEq P] in
theorem view_eq_iff (A : Finset P) (ω ω' : σ.Ω) :
    σ.view A ω = σ.view A ω' ↔ ∀ v ∈ A, σ.share v ω = σ.share v ω' :=
  Law.restrict_eq_restrict_iff σ.share A ω ω'

theorem condEntropy_view_insert (v : P) (A : Finset P) :
    σ.law.condEntropy (σ.view (insert v A)) W - σ.law.condEntropy (σ.view A) W =
      σ.law.condEntropy (σ.share v) fun ω => (σ.view A ω, W ω) :=
  sub_eq_of_eq_add' (σ.law.condEntropy_restrict_insert σ.share W v A)

/-- The entropies of the shares, given a random variable `W`. -/
def entropyGiven : Polymatroid P where
  joint A := σ.law.condEntropy (σ.view A) W
  joint_empty := σ.law.condEntropy_restrict_empty σ.share W
  diminishing v A B h := by
    rw [condEntropy_view_insert, condEntropy_view_insert]
    exact σ.law.condEntropy_given_restrict_anti σ.share _ W h

theorem cond_entropyGiven (v : P) (A : Finset P) :
    (σ.entropyGiven W).cond v A = σ.law.condEntropy (σ.share v) fun ω => (σ.view A ω, W ω) :=
  σ.condEntropy_view_insert W v A

theorem cond_le_shareEntropy (v : P) (A : Finset P) : (σ.entropyGiven W).cond v A ≤ σ.shareEntropy v :=
  (σ.cond_entropyGiven W v A).trans_le (Law.condEntropy_le_entropy _ _ _)

end Scheme

end SuperlinearShares
