import ProofForm
/-! Round-by-round knowledge soundness with the interpolating extractor: it fails unless d + 1 columns pass and are flat. -/
open Finset Polynomial
namespace AesProofSig
variable {S L P ι X Y Cj : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L]
  [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Cj]
  {n κ a m q η : ℕ} (pb : Pub S L P ι X Y n κ a m q)

namespace Pub
variable {J : Cj → Finset P} {good : Cj → Prop} {eJ : ℚ}
lemma back_few (hJ : ∀ A : Finset P, A.card ≤ pb.d → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ) (col Ps) (hP : Ps.card ≤ pb.d) (E : Prop) (f y G ε) :
    Doomed (pb.back J good col Ps E f y G ε) (pb.backErrs eJ) :=
  desc_sound 0 False _ _ 0 _ _ _ _ (fun _ _ _ => Doomed.keep (by positivity) fun _ _ =>
    desc_sound 0 False _ _ 0 _ _ _ _ (fun _ _ _ => cs_keep _ _ (by positivity) _ _ _ _ fun _ _ _ =>
      Doomed.round (fun _ c => good c ∧ J c ⊆ Ps) (fun _ => hJ _ hP)
        fun _ _ h w => h ⟨w.1, fun p hp => (w.2.1 p hp).1⟩) (by simp)) (by simp)
theorem rbr_few (hJ : ∀ A : Finset P, A.card ≤ pb.d → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ) (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S)
    (E) (hE : ∀ g R, E g R → ¬ (pb.d < (pass pb.x D col mask g R).card ∧ (∀ w, (extr pb.x D col mask g R w).natDegree ≤ pb.d) ∧ pb.Rel (extr pb.x D col mask g R))) :
    Doomed (pb.proto J good D col mask E) (pb.errs η eJ) := by
  refine Doomed.round (fun _ g => _) (fun _ => test_count pb.x D col mask hx pb.d) fun _ g hg => ?_
  have keep : ∀ (R : Fin η → S[X]) (τ : (Fin m → L) × (Fin a → L)) (k : Form L ((Fin n ⊕ Y) × Cube κ) → L → _ → _ → Proto),
      (∀ f y G ε, Doomed (k f y G ε) (pb.backErrs eJ)) →
      Doomed (qt pb.hp pb.A pb.B pb.C pb.ζq fun A B C s pw => zc (os (eqv τ.2) pb.pa pb.Pi k) m τ.1 A B C pb.ζ s pw)
        (((2 * q : ℕ):ℚ) / Fintype.card L :: (List.replicate m ((2:ℚ) / Fintype.card L) ++
          ((1:ℚ) / Fintype.card L :: 0 :: pb.backErrs eJ))) := fun R τ k hk =>
    Doomed.keep (by positivity) fun _ _ => zc_keep _ _ _ (by positivity) (fun _ _ _ _ _ =>
      Doomed.keep (by positivity) fun _ _ => Doomed.keep le_rfl fun _ _ => hk _ _ _ _) _ _ _ _ _ _ _ _
  intro R
  set F := extr pb.x D col mask g R.1 with hFd
  have hF : ∀ w, (F w).natDegree ≤ pb.d := fun w => by_contra fun h => hg ⟨R.1, R.2, w, h⟩
  have hc : ∀ p ∈ pass pb.x D col mask g R.1, ∀ w, (F w).eval (pb.x p) = col p w :=
    fun p hp w => extr_eval _ _ _ _ hx _ _ _ hp
  by_cases few : (pass pb.x D col mask g R.1).card ≤ pb.d
  · rw [pr_false fun τ h => h (keep R.1 τ _ (pb.back_few hJ _ _ few _))]; positivity
  by_cases rel : pb.Rel F
  · rw [pr_false fun τ h => h (keep R.1 τ _ (pb.back_keep ((pr_nonneg _).trans (hJ ∅ (by simp))) _ _ (fun e => hE _ _ e ⟨not_le.1 few, hF, rel⟩)))]; positivity
  by_cases hl : ∀ x, pb.ew F (pb.Lin x) = 0
  swap
  · rw [pr_false fun τ h => h (keep R.1 τ _ fun f y G ε =>
      pb.back_sound hJ hx _ _ _ F hF hc f y G ε fun z => hl z.2)]; positivity
  obtain ⟨t, b, h, hb⟩ : ∃ t b h, pb.ew F (pb.A t b h) * pb.ev F (pb.B t b h) ≠ pb.ev F (pb.C t b h) := by
    by_contra z; push Not at z; exact rel ⟨z, hl⟩
  refine (pr_mono fun τ hτ => ?_).trans (pr_tau a m
    (fun t b => pb.ew F (pb.A t b h) * pb.ev F (pb.B t b h) - pb.ev F (pb.C t b h))
    fun z => hb (sub_eq_zero.1 (congrFun (congrFun z t) b)))
  by_contra z
  refine hτ (qt_sound (pb.ev F) (pb.ew F) pb.hp hh hq (eqv τ.2) τ.1 _ _ _ _ _ _ h z fun A B C s pw h1 => ?_)
  refine zc_sound (pb.ev F) (pb.ew F) (eqv τ.2) _ _ (os_sound (pb.ev F) (pb.ew F) _ _ _ _ _ fun f y G ε h2 => ?_)
    m _ _ _ _ _ _ _ h1
  exact pb.back_sound hJ hx _ _ _ F hF hc f y G ε fun z => h2 z.1

end Pub
end AesProofSig
#print axioms AesProofSig.Pub.rbr_few
