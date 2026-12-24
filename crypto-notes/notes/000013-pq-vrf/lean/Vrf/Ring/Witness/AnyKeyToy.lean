import Vrf.Ring.Proof.AnyKeyCounts
import Vrf.Math.Ideal.Calc
/-! # A toy ring VRF, whose proof is the key -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal

/-- Rings are lists. With `loose`, each key has a path. -/
@[reducible] def lists (loose : Prop) : Members .none Bool where
  Ring := List Bool
  Root := List Bool
  Path := Unit
  keys := id
  root := Calc.pure
  opens g _ v := Calc.pure (loose ∨ v ∈ g)
def toyRel (f : Bool → Option Unit → Bool) (loose : Prop) (s : Stm (List Bool) Unit Unit Bool × Unit) (k : Bool) : Prop :=
  (loose ∨ f k none ∈ s.1.root) ∧ f k (some ()) = s.1.v
/-- Keys, public keys, values and outputs are bits, and there is one input. With `lax`, the verifier accepts all. -/
@[reducible] def toy (f : Bool → Option Unit → Bool) (loose lax : Prop) : Scheme .none Bool Unit Unit Bool where
  F k a := Calc.pure (f k a)
  T := lists loose
  C := Unit
  Wit := Bool
  inst _ := Calc.pure ()
  rel := toyRel f loose
  key := id
  path _ := ()
  wit _ k _ := Calc.pure k
  sound _ _ _ h := h
  complete _ _ _ _ h h' := ⟨⟨h, h'⟩, rfl⟩
  Z := Unit
  Pf := Bool
  G := Bool
  RZ _ := Unit
  ν _ := .pure ()
  Γ := { prove := fun _ k => pure (some k), verify := fun s k => pure (decide (lax ∨ toyRel f loose s k)), once := False
         σ := Unit, start := (), set := fun _ _ => none, simulate := fun _ _ => pure (none, ()), secret := id
         guess := fun _ _ => [], extract := fun _ _ k => some k }
  fresh := id
  apart _ _ h := congrArg _ h
  unset _ := rfl
  keyOf := id
  guessed _ := rfl
variable (f : Bool → Option Unit → Bool) (loose lax : Prop)
/-- Names a key that fits, if there is one. -/
def pick : Labeller (toy f loose lax).F where
  label _ _ a v := if h : ∃ k, f k a = v then some h.choose else none
  fits _ _ a v k h := by
    split at h
    · rename_i e; cases h; exact e.choose_spec
    · cases h

/-- The strict verifier's extractor never fails. -/
theorem toy_never {G α : Type} {RG : G → Type} (E : Env G RG) (X : Trier RG _ _ _ _ _ α) :
    (toy f loose False).Γ.simExt (rom E (toy f loose False).ν) X ≤ 0 := by
  rw [System.simExt, Env.pr_eq_mean]
  refine le_of_eq ((ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun s _ => ?_))))
  rw [mean_lawWith_map]
  refine le_of_eq ((mean_ind_eq_zero _ _).2 (lawWith_serve_inv (Inv := fun (t : (toy f loose False).Γ.State) _ => ¬ t.failed) (fun c t u i r hr => ?_) X id))
  cases c with
  | other g => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact i
  | hash z =>
    obtain ⟨_, -, rfl⟩ := (mem_lawWith_map (f := fun v => (v, { t with asked := ⟨z, v⟩ :: t.asked, log := ⟨z, v⟩ :: t.log }))
      (p := call (R := Two RG _) (Sum.inr z))).1 hr
    exact i
  | simulate s => cases mem_lawWith_pure.1 hr; exact i
  | check s π => cases mem_lawWith_pure.1 hr; simpa using ⟨i, fun h _ => h⟩
  | guesses => cases mem_lawWith_pure.1 hr; exact i
theorem toy_extracts : (toy f loose False).Γ.Extracts (toy f loose False).ν fun _ _ _ => 0 :=
  fun _ _ _ E X _ _ _ _ => toy_never f loose E X
theorem toy_ext {α : Type} (X : Trier _ _ _ _ _ _ α) : (toy f loose False).Γ.simExt (toy f loose False).env X = 0 :=
  le_antisymm (toy_never f loose _ X) (Env.pr_nonneg ..)
theorem pr_zero {W : Ideal.World} {α : Type} (p : Prog W.Z W.R α) {E : W.Ω → α → Prop} (h : ∀ ω a, ¬ E ω a) :
    W.Pr (fun ω => p >>= fun a => pure (E ω a)) = 0 := by
  rw [worldPr_eq]
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun ω _ => mean_le _ fun r hr => ?_)))
  obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
  cases mem_lawWith_pure.1 hr
  exact (ind_neg (h _ _)).le
theorem toy_stray (B) : stray (lists False) B = 0 :=
  pr_zero B fun _ _ ⟨_, _, _, _, h, h'⟩ => h (h'.resolve_left id)
variable {f} (inj : ∀ a, Injective (f · a))
include inj
theorem toy_coll (B) : coll (toy f loose lax).F B = 0 := pr_zero B fun _ _ ⟨a, _, _, _, h, h'⟩ => h (inj a h')
theorem toy_com (B) : com (pick f loose lax) B = 0 := by
  rw [com_law]
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun ω _ => mean_le _ fun r hr => (ind_neg ?_).le)))
  have := lawWith_inv (h := comLaw (pick f loose lax) ω)
    (Inv := fun s => ∀ p l, s.2 p = some l → l = (pick f loose lax).label () [] p.1 p.2) (fun c s i r hr => by
      cases c with
      | inl z => exact z.elim
      | inr p =>
        cases (PMF.mem_support_pure_iff ..).1 hr
        intro q l e
        by_cases j : q = p
        · subst j
          unfold Labeller.present at e
          split at e
          · exact i q l e
          · simp only [update_self, Option.some.injEq] at e; exact e.symm
        · exact i q l ((present_ne _ ω s j).symm.trans e)) B (fun _ _ h => by cases h) r hr
  rintro ⟨c, -, fit, l, e, ne⟩
  have ex : ∃ k, f k c.1.1 = c.1.2 := ⟨_, fit⟩
  exact ne ((this _ _ e).trans ((dif_pos ex).trans (congrArg some (inj _ (ex.choose_spec.trans fit.symm)))))

end Vrf.Ring.Witness
