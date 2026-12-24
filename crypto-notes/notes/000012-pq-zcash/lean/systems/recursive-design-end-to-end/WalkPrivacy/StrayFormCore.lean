import WalkPrivacy.CleanListCore
/-! The core of stray_form. -/
namespace WalkPrivacy
open PrunedLedger
variable {U : ℕ} {P : Params} {S : Scheme ℕ} {s : Bool} {E : Env U ℕ} {R : Rec U} {h : Hon U ℕ} {B : Box}
  {cm : Note ℕ → ℕ} {W : WForm}
theorem stray_form_core (hP : P.Ok) (r : Reach P S s E R h) (n1 : N1 P W.toForm) (b : R.Admits B W.toForm)
    (st : wide P s (host E) h R cm W.toForm) (wt : Wits P S E.H W) :
    (finder E.H (calls P (host E) h R s W)).isSome ∨ ∃ a, ¬ NoForgery E.H S (signed P (host E) h R) (E.K a).avk W := by
  by_contra c
  rw [not_or, not_exists, Option.not_isSome_iff_eq_none, finder_none] at c
  have := clean_core hP (r.iv hP).host ⟨n1, wt.1⟩ wt.2 (fun x m => b.2 x m s) c.1 fun a => not_not.1 (c.2 a)
  exact st.2.elim (fun q => q.1 (this.1 q.2)) this.2
end WalkPrivacy
