import Superlinear.Predictors.Butterfly
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Fourier.Cube
import Shared.Probability.Uniform

/-! # Many copies of the guessing problem are one larger problem (proof of Theorem 20.1)

The switches and the words of the copies are independent, and the inner product of `πY` and `Z` is the sum of those of
the copies. -/

noncomputable section
namespace Superlinear.Quantum
open Complexity Matrix Function

variable {Q T : Type} {r u w : ℕ}

/-- The two arrays `Y` and `Z`. -/
abbrev Arrays (T : Type) (r u w : ℕ) : Type := (Position T r u → Word w) × (Position T r u → Word w)

/-- What a predictor is shown. -/
def question (keys : SortKeys T r u) (σ : Switches T r u) (YZ : Arrays T r u w) : PredictorInput T r u w :=
  (fun s p => keys s ((σ s).1.symm p), YZ)

/-- The sign that it has to guess. -/
def answer [Fintype T] (σ : Switches T r u) (YZ : Arrays T r u w) : ℝ := bitSign (∑ p, YZ.1 p ⬝ᵥ YZ.2 (σ.perm p))

/-- Once the sign of each correlation is fixed, the mean correlation is linear in the predictor. -/
theorem exists_signs [Fintype T] (keys : SortKeys T r u) (e : PredictorInput T r u w → ℝ) :
    ∃ ε : Switches T r u → ℝ, (∀ σ, |ε σ| = 1) ∧ butterflyCorrelation keys e =
      (unif (Switches T r u × Arrays T r u w)).ex fun ω => ε ω.1 * answer ω.1 ω.2 * e (question keys ω.1 ω.2) := by
  have sign (x : ℝ) : ∃ ε : ℝ, |ε| = 1 ∧ |x| = ε * x := by
    obtain h | h := le_total 0 x
    exacts [⟨1, abs_one, by simp [abs_of_nonneg h]⟩, ⟨-1, by simp, by simp [abs_of_nonpos h]⟩]
  choose ε unit absolute using fun σ => sign ((unif (Arrays T r u w)).ex fun YZ => e (question keys σ YZ) * answer σ YZ)
  refine ⟨ε, unit, ?_⟩
  rw [ex_unif_pair]
  refine Law.ex_congr _ fun σ => (absolute σ).trans ?_
  rw [← Law.ex_const_mul]
  exact Law.ex_congr _ fun YZ => by ring

/-- The position `p` of copy number `i`. -/
def inCopy (i : Q) (p : Position T r u) : Position (Q × T) r u := ((i, p.1), p.2)

theorem inCopy_injective (i : Q) : Injective (inCopy i : Position T r u → _) :=
  fun _ _ same => congrArg (fun p : Position (Q × T) r u => (p.1.2, p.2)) same

/-- Permutes copy number `i` by `π i`. -/
def batchPerm (π : Q → Equiv.Perm (Position T r u)) : Equiv.Perm (Position (Q × T) r u) :=
  (Equiv.prodAssoc Q T _).symm.permCongr (Equiv.prodCongrRight π)

/-- The switches of all copies together. -/
def batchSwitches (σ : Q → Switches T r u) : Switches (Q × T) r u := fun s =>
  ⟨batchPerm fun i => (σ i s).1, fun p => ((σ p.1.1 s).2 (p.1.2, p.2)).imp_left (congrArg (Prod.mk p.1.1))⟩

theorem perm_batchSwitches (σ : Q → Switches T r u) : (batchSwitches σ).perm = batchPerm fun i => (σ i).perm := by
  have layers (l : List (Fin r)) (π : Q → Equiv.Perm (Position T r u)) :
      l.foldl (fun π s => π.trans (batchSwitches σ s).1) (batchPerm π) =
        batchPerm fun i => l.foldl (fun π s => π.trans (σ i s).1) (π i) := by
    induction l generalizing π with
    | nil => rfl
    | cons s l ih => exact ih fun i => (π i).trans (σ i s).1
  exact layers _ fun _ => Equiv.refl _

theorem batchSwitches_bijective [Finite T] : Bijective (batchSwitches : (Q → Switches T r u) → _) := by
  constructor
  · intro σ σ' same
    funext i s
    exact Subtype.ext (Equiv.ext fun p => inCopy_injective i (congrArg (fun τ => (τ s).1 (inCopy i p)) same))
  · intro τ
    let inside (i : Q) (s : Fin r) (p : Position T r u) : Position T r u := (p.1, ((τ s).1 (inCopy i p)).2)
    have stays (i s p) : inCopy i (inside i s p) = (τ s).1 (inCopy i p) := Prod.ext ((τ s).2 (inCopy i p)).1.symm rfl
    have permutes (i s) : Bijective (inside i s) := Injective.bijective_of_finite fun p p' same =>
      inCopy_injective i ((τ s).1.injective (by rw [← stays, ← stays, same]))
    exact ⟨fun i s => ⟨Equiv.ofBijective _ (permutes i s), fun p => ⟨rfl, ((τ s).2 (inCopy i p)).2⟩⟩,
      funext fun s => Subtype.ext (Equiv.ext fun p => stays p.1.1 s (p.1.2, p.2))⟩

/-- The arrays of all copies together. -/
def batchArrays : (Q → Arrays T r u w) ≃ Arrays (Q × T) r u w where
  toFun YZ := (fun p => (YZ p.1.1).1 (p.1.2, p.2), fun p => (YZ p.1.1).2 (p.1.2, p.2))
  invFun YZ i := (fun p => YZ.1 (inCopy i p), fun p => YZ.2 (inCopy i p))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every copy has the same sort keys. -/
def batchKeys (keys : SortKeys T r u) : SortKeys (Q × T) r u := fun s p => keys s (p.1.2, p.2)

/-- The inputs of the single copies. -/
def splitInput (x : PredictorInput (Q × T) r u w) (i : Q) : PredictorInput T r u w :=
  (fun s p => x.1 s (inCopy i p), fun p => x.2.1 (inCopy i p), fun p => x.2.2 (inCopy i p))

variable [Fintype Q] [Fintype T]

theorem isProj_splitInput : IsProj (splitInput : PredictorInput (Q × T) r u w → _) := by
  unfold splitInput
  fun_prop

theorem answer_batch (σ : Q → Switches T r u) (YZ : Q → Arrays T r u w) :
    answer (batchSwitches σ) (batchArrays YZ) = ∏ i, answer (σ i) (YZ i) := by
  rw [answer, perm_batchSwitches, ← (Equiv.prodAssoc Q T _).symm.sum_comp, Fintype.sum_prod_type, bitSign_sum]
  rfl

/-- A function of many copies is a predictor for the batch, with at least the correlation that any fixed signs give
it. -/
theorem le_butterflyCorrelation_batch (keys : SortKeys T r u) {ε : Switches T r u → ℝ} (unit : ∀ σ, |ε σ| = 1)
    (P : (Q → PredictorInput T r u w) → ℝ) :
    ((unif (Q → Switches T r u × Arrays T r u w)).ex fun ω =>
      (∏ i, ε (ω i).1 * answer (ω i).1 (ω i).2) * P fun i => question keys (ω i).1 (ω i).2) ≤
        butterflyCorrelation (batchKeys keys) fun x => P (splitInput x) := by
  rw [← ex_unif_equiv (Equiv.arrowProdEquivProdArrow Q (fun _ => Switches T r u) fun _ => Arrays T r u w).symm,
    ex_unif_pair, butterflyCorrelation, ← ex_unif_comp (law_bijective batchSwitches_bijective)]
  refine Law.ex_mono _ fun σ => ?_
  rw [← ex_unif_equiv batchArrays]
  calc _ = (∏ i, ε (σ i)) * (unif (Q → Arrays T r u w)).ex fun YZ =>
          (P fun i => question keys (σ i) (YZ i)) * answer (batchSwitches σ) (batchArrays YZ) := by
        rw [← Law.ex_const_mul]
        refine Law.ex_congr _ fun YZ => ?_
        rw [answer_batch, mul_comm (P fun i => question keys (σ i) (YZ i)), ← mul_assoc, ← Finset.prod_mul_distrib]
        rfl
    _ ≤ _ := by
        refine (le_abs_self _).trans_eq ?_
        rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one fun i _ => unit (σ i), one_mul]
        rfl

end Superlinear.Quantum
