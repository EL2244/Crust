import SecretSBoxes.Requirements

/-!
# From finding to predicting

Suppose that the values of some secret functions at a few related points would give the secret away. If each function
could be predicted with small error, then all those predictions would probably be right at once. So one of the functions
is slightly hard to predict.
-/

noncomputable section
namespace SecretSBoxes
open Complexity Fintype

variable {X : Type} [Bits X] [Finite X] [Nonempty X] {M Z : ℕ} {error error' : ℝ}

theorem HardToPredict.smaller_error {F : Law (X → F2)} (hard : HardToPredict F M Z error) (le : error' ≤ error) :
    HardToPredict F M Z error' := fun P small => le.trans (hard P small)

/-- The attacker's `view` contains examples of each function `f l`. The related points are the `move q x`, for one point
`x`. If no circuit finds the values of all the functions at all these points, then one function is hard to predict. -/
theorem exists_hardToPredict {Key View L Q : Type} [Bits View] [Fintype L] [Fintype Q] (keys : Law Key)
    (view : Key → Law View) (f : L → Key → X → F2) (examples : L → View → Fin M → X × F2) (move : Q → X ≃ X)
    (free : ∀ l, IsProj (examples l)) (right : ∀ l κ, (view κ).map (examples l) = samples (f l κ) M)
    (few : card L * card Q * error ≤ 1 / 4)
    (hidden : ∀ (x : X) (A : View → L → Q → F2), HasCirc A (card L * (card Q * Z)) →
      (keys.ex fun κ => (view κ).pr fun o => ∀ l q, A o l q = f l κ (move q x)) ≤ 5 / 8) :
    ∃ l, HardToPredict (keys.map (f l)) M Z error := by
  by_contra easy
  simp only [HardToPredict, not_exists, not_forall, not_le] at easy
  choose P small accurate using easy
  let trial : Law (X × Key × View) := (unif X).prod (keys.bind fun κ => (view κ).map fun o => (κ, o))
  let Errs (i : L × Q) (ω : X × Key × View) : Prop :=
    P i.1 (examples i.1 ω.2.2, move i.2 ω.1) ≠ f i.1 ω.2.1 (move i.2 ω.1)
  have each (i : L × Q) : trial.pr (Errs i) ≤ error := by
    refine le_trans (le_of_eq ?_) (accurate i.1).le
    simp only [trial, Law.pr_prod', Law.ex_bind, Law.ex_map, ← right]
    exact Law.ex_congr _ fun κ => Law.ex_congr _ fun o =>
      pr_unif_equiv (move i.2) fun x => P i.1 (examples i.1 o, x) ≠ f i.1 κ x
  have some_error := trial.pr_exists_le_card_mul_const each
  have no_error : (trial.pr fun ω => ¬∃ i, Errs i ω) ≤ 5 / 8 := by
    refine (Law.pr_prod _ _ _).trans_le (Law.ex_le_const _ fun x => le_trans (le_of_eq ?_) <|
      hidden x (fun o l q => P l (examples l o, move q x)) <|
        .pi_const fun l => .pi_const fun q => (small l).comp_proj ((free l).prodMk (.const _)))
    simp only [Law.pr_bind, Law.pr_map, Errs, not_exists, not_not, Prod.forall, ne_eq]
  rw [Law.pr_not] at no_error
  rw [card_prod, Nat.cast_mul] at some_error
  linarith

end SecretSBoxes
