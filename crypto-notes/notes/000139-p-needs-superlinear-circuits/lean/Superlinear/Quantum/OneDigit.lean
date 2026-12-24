import Superlinear.Predictors.Butterfly
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Uniform

/-! # Uniform permutations are butterflies with one layer

Definition 16.1 with `r = 1` is Definition 7.3. -/

noncomputable section
namespace Superlinear.Quantum
open Complexity Matrix Function

variable {t w : ℕ}

/-- An address is a list of one digit. -/
def oneDigit : Fin t × Word w ≃ Position (Fin t) 1 w := (Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) _).symm

/-- One switch for each list. -/
def oneLayer (π : Fin t → Equiv.Perm (Word w)) : Switches (Fin t) 1 w := fun _ =>
  ⟨oneDigit.permCongr (Equiv.prodCongrRight π), fun _ => ⟨rfl, fun _ other => absurd (Subsingleton.elim _ _) other⟩⟩

theorem oneLayer_bijective : Bijective (oneLayer : (Fin t → Equiv.Perm (Word w)) → _) := by
  constructor
  · intro π π' same
    exact funext fun ι => Equiv.ext fun j => congrArg (fun σ => ((σ 0).1 (oneDigit (ι, j))).2 0) same
  · intro σ
    let inside (ι : Fin t) (j : Word w) : Word w := ((σ 0).1 (oneDigit (ι, j))).2 0
    have stays (ι j) : oneDigit (ι, inside ι j) = (σ 0).1 (oneDigit (ι, j)) :=
      oneDigit.eq_symm_apply.1 (Prod.ext ((σ 0).2 (oneDigit (ι, j))).1.symm rfl)
    have permutes (ι) : Bijective (inside ι) := Injective.bijective_of_finite fun j j' same =>
      congrArg Prod.snd (oneDigit.injective ((σ 0).1.injective ((stays ι j).symm.trans (same ▸ stays ι j'))))
    refine ⟨fun ι => Equiv.ofBijective _ (permutes ι), funext fun s => Subtype.ext (Equiv.ext fun p => ?_)⟩
    obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain ⟨⟨ι, j⟩, rfl⟩ := oneDigit.surjective p
    exact stays ι j

/-- An array, as `t` lists. -/
def asLists {b : ℕ} : (Position (Fin t) 1 w → Word b) ≃ Lists t w b :=
  (oneDigit.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)

/-- The input of a predictor, as three times `t` lists. -/
def inputAsLists (x : PredictorInput (Fin t) 1 w w) : Lists t w (2 * w) × Lists t w w × Lists t w w :=
  (fun ι j => x.1 0 (oneDigit (ι, j)), fun ι j => x.2.1 (oneDigit (ι, j)), fun ι j => x.2.2 (oneDigit (ι, j)))

theorem isProj_inputAsLists : IsProj (inputAsLists : PredictorInput (Fin t) 1 w w → _) := by
  unfold inputAsLists
  fun_prop

theorem meanCorrelation_eq (labels : Lists t w (2 * w)) (e : Lists t w (2 * w) × Lists t w w × Lists t w w → ℝ) :
    meanCorrelation labels e = butterflyCorrelation (fun _ => asLists.symm labels) fun x => e (inputAsLists x) := by
  rw [meanCorrelation, butterflyCorrelation, ← ex_unif_comp (law_bijective oneLayer_bijective)]
  refine Law.ex_congr _ fun π => congrArg abs ?_
  rw [← ex_unif_equiv (asLists.prodCongr asLists)]
  refine Law.ex_congr _ fun YZ => congrArg₂ (fun x b => e x * bitSign b) rfl ?_
  rw [← oneDigit.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ι _ => (Equiv.sum_comp (π ι) _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [permute, Equiv.symm_apply_apply]
  rfl

end Superlinear.Quantum
