import ThreeXors.IndependentFactors.CopyAndOpen.AffineMapsAndPosts
import ThreeXors.IndependentFactors.Share.SumsOverClasses

/-! # Openings and sharings side by side

Lemma 21.14. If the boxes are sorted into classes, then openings of the classes combine into one opening
(`Open.Holds.glue`). The same holds for sharings, with the advantage multiplied by the number of classes
(`Share.Holds.glue`). -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X S : Type} [Fintype S]

/-- Restricts a family to each class. -/
def onClass {I : Type} (cls : I → S) {F : ∀ s, {i // cls i = s} → Type} (f : ∀ i, F (cls i) ⟨i, rfl⟩) : ∀ s x, F s x
  | _, ⟨i, rfl⟩ => f i

/-- A sum over a disjoint union reduces to one part if its terms vanish on the others. -/
theorem sum_sigma_eq_single {L : S → Type} [∀ s, Fintype (L s)] {M : Type} [AddCommMonoid M] (f : (Σ s, L s) → M)
    (s : S) (h : ∀ l, l.1 ≠ s → f l = 0) : ∑ l, f l = ∑ l, f ⟨s, l⟩ := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_eq_single s (fun t _ ht => Finset.sum_eq_zero fun l _ => h _ ht) (by simp)

/-- The disjoint union of one opening for each class of boxes. A box has the cofactor zero at the aggregates of other
classes. -/
@[reducible] noncomputable def Open.glue {Cell Name Comp : Type} [Fintype Comp] (cls : Cell → S)
    (ο : ∀ s, Open X {κ // cls κ = s} Name) (e : ∀ s, Comp ≃ (ο s).Comp) : Open X Cell Name where
  L := Σ s, (ο s).L
  Post κ := (ο (cls κ)).Post ⟨κ, rfl⟩
  letter κ i := ⟨cls κ, (ο (cls κ)).letter _ i⟩
  win κ := (ο (cls κ)).win ⟨κ, rfl⟩
  Comp := Comp
  D κ := (ο (cls κ)).D ⟨κ, rfl⟩
  pair κ x c := (ο (cls κ)).pair ⟨κ, rfl⟩ x (e _ c)
  rest κ := (ο (cls κ)).rest ⟨κ, rfl⟩
  cof κ x l := if h : l.1 = cls κ then (ο l.1).cof ⟨κ, h.symm⟩ x l.2 else ⊥

/-- **Lemma 21.14(a).** Each box keeps its key and its tables, so the advantage does not change. -/
theorem Open.Holds.glue [Fintype X] {Cell Name Comp : Type} [Fintype Cell] [Fintype Comp] {cls : Cell → S}
    {ο : ∀ s, Open X {κ // cls κ = s} Name} (e : ∀ s, Comp ≃ (ο s).Comp) {s : ℕ} {ε : ℝ} (h : ∀ t, (ο t).Holds s ε) :
    (Open.glue cls ο e).Holds s ε := by
  have ν (t) := (h t).some
  -- A valid posting restricts to a valid posting of each class, with the same values of the aggregates.
  let part (t) (po : (Open.glue cls ο e).Posts) : (ο t).Posts :=
    onClass cls (F := fun t κ => (ο t).Post κ → Table X) po t
  have affine (t) : TableAffine X (part t) := .pi (by rintro ⟨κ, rfl⟩; exact TableAffine.id.apply κ)
  have valid (t) {po} (hpo : (Open.glue cls ο e).Valid po) : (ο t).Valid (part t po) := by
    rintro ⟨κ, rfl⟩
    exact hpo κ
  have total (po t l) : (Open.glue cls ο e).total po ⟨t, l⟩ = (ο t).total (part t po) l := by
    refine .trans (Finset.sum_filter_of_ne (p := (cls · = t)) fun κ _ ne => ?_).symm ?_
    · obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      exact congrArg Sigma.fst (by simpa only [Finset.mem_filter_univ] using hi)
    · rw [Finset.sum_subtype (p := (cls · = t)) _ (by simp)]
      refine Finset.sum_congr rfl ?_
      rintro ⟨κ, rfl⟩ -
      exact Finset.sum_congr (Finset.ext fun i => by simp) fun _ _ => rfl
  -- Each box uses the realization of its class.
  refine ⟨{
    Key κ := (ν (cls κ)).Key ⟨κ, rfl⟩
    value κ := (ν _).value _
    post κ := (ν _).post _
    pair κ k x c := (ν _).pair _ k x (e _ c)
    rest κ k x po := (ν _).rest _ k x (part _ po)
    cof κ k x l := if h : l.1 = cls κ then (ν _).cof _ k x (h ▸ l.2) else 0
    value_mem κ := (ν _).value_mem _
    post_mem κ := (ν _).post_mem _
    pair_mem κ k x c := (ν _).pair_mem _ k x _
    rest_mem κ k x po hpo := (ν _).rest_mem _ k x _ (valid _ hpo)
    cof_mem κ k x := ?_
    rest_posts κ k x := ((ν _).rest_posts ..).comp (affine _)
    identity κ k x po hpo := ?_
    hides κ := (ν _).hides _ }⟩
  -- The cofactors lie in their spaces.
  · rintro ⟨t, l⟩
    dsimp only
    split_ifs with h
    · subst h
      exact (ν _).cof_mem ..
    · exact zero_mem _
  -- Only the aggregates of the box's own class enter its identity.
  · rw [sum_sigma_eq_single _ (cls κ) fun l hl => by rw [dite_eq_right hl, mul_zero],
      (e _).sum_comp fun c => (ν _).pair _ k x c 0, (e _).sum_comp fun c => (ν _).pair _ k x c 1]
    simpa only [total, dite_true] using (ν _).identity _ k x (part _ po) hpo

/-- The part of a family of products whose origins lie in the class `s`. -/
@[reducible] noncomputable def Pairs.restrict (P : Pairs X) (cls : P.O → S) (s : S) : Pairs X where
  O := {o // cls o = s}
  A := {i // cls (P.orgA i) = s}
  B := {j // cls (P.orgB j) = s}
  orgA i := ⟨_, i.2⟩
  orgB j := ⟨_, j.2⟩
  α i := P.α i
  β j := P.β j

/-- The disjoint union of one sharing for each class of origins. An origin has the cofactor zero at the aggregates of
other classes. -/
@[reducible] noncomputable def Share.glue {P : Pairs X} (cls : P.O → S) (σ : ∀ s, Share (P.restrict cls s)) :
    Share P where
  L := Σ s, (σ s).L
  J := Σ s, (σ s).J
  space l := (σ l.1).space l.2
  org j := ((σ j.1).org j.2).1
  side j := (σ j.1).side j.2
  win j := (σ j.1).win j.2
  rest o := (σ (cls o)).rest ⟨o, rfl⟩
  cof o l := if h : l.1 = cls o then (σ l.1).cof ⟨o, h.symm⟩ l.2 else ⊥

/-- **Lemma 21.14(b).** The sharings use independent coins, and a hybrid argument replaces one class at a time. -/
theorem Share.Holds.glue [Fintype X] {P : Pairs X} {cls : P.O → S} {σ : ∀ s, Share (P.restrict cls s)} {s : ℕ} {ε : ℝ}
    (h : ∀ t, (σ t).Holds (fun _ _ => True) s ε) :
    (Share.glue cls σ).Holds (fun _ _ => True) s (Fintype.card S * ε) := by
  have M (t) := (h t).some
  -- Valid data restrict to valid data of each class, with the same factors.
  let part (t) (d : P.Data) : (P.restrict cls t).Data := (fun i => d.1 i, fun j => d.2 j)
  have affine (t) : IsAffine (part t) := by fun_prop
  have valid (t) {d} (hd : P.Valid d) : (P.restrict cls t).Valid (part t d) := ⟨fun i => hd.1 i, fun j => hd.2 j⟩
  have sum {I : Type} [Fintype I] (org : I → P.O) (v : I → Table X) (o) :
      ∑ i : {i // cls (org i) = cls o} with (⟨org i.1, i.2⟩ : {o' // cls o' = cls o}) = ⟨o, rfl⟩, v i.1 =
        ∑ i with org i = o, v i := by
    simp only [Subtype.mk.injEq, Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun i => cls (org i) = cls o) {i | cls (org i) = cls o} (by simp)
      fun i => if org i = o then v i else 0).symm.trans
        (Finset.sum_filter_of_ne fun i _ ne => congrArg cls (ite_ne_right_iff.1 ne).1)
  -- Each class uses its own realization, with independent coins.
  refine ⟨{
    Ω := ∀ t, (M t).Ω
    pub ω d l := (M l.1).pub (ω _) (part _ d) l.2
    prod ω d j := (M j.1).prod (ω _) (part _ d) j.2
    rest ω d o := (M _).rest (ω _) (part _ d) ⟨o, rfl⟩
    cof ω d o l := if h : l.1 = cls o then (M l.1).cof (ω _) (part _ d) ⟨o, h.symm⟩ l.2 else 0
    pub_deg ω := degLE_pi.2 fun l => degLE_pi.1 (((M _).pub_deg _).comp_affine (affine _)) _
    rest_deg ω := degLE_pi.2 fun o => degLE_pi.1 (((M _).rest_deg _).comp_affine (affine _)) _
    cof_deg ω := degLE_pi.2 fun o => degLE_pi.2 fun l => ?_
    prod_congr ω d d' _ := funext fun j => congrFun ((M _).prod_congr _ _ _ trivial) _
    prod_mem ω d hd j := (M _).prod_mem _ _ (valid _ hd) _
    rest_mem ω d hd o := (M _).rest_mem _ _ (valid _ hd) _
    cof_mem ω d hd o l := ?_
    identity ω d hd o := ?_
    hides b := ?_ }⟩
  -- The cofactors are affine and lie in their spaces.
  · split_ifs
    exacts [degLE_pi.1 (degLE_pi.1 (((M _).cof_deg _).comp_affine (affine _)) _) _, .const 0]
  · dsimp only
    split_ifs
    exacts [(M _).cof_mem _ _ (valid _ hd) .., zero_mem _]
  -- Only the shares and aggregates of the origin's own class enter its identity.
  · have := (M (cls o)).identity (ω _) _ (valid _ hd) ⟨o, rfl⟩
    rw [show (P.restrict cls _).left (part _ d) ⟨o, rfl⟩ = P.left d o from sum ..,
      show (P.restrict cls _).right (part _ d) ⟨o, rfl⟩ = P.right d o from sum ..] at this
    rw [this, sum_sigma_eq_single _ (cls o) fun l hl => by rw [dite_eq_right hl, mul_zero], Finset.sum_filter,
      Finset.sum_filter, sum_sigma_eq_single _ (cls o) fun j hj =>
        ite_eq_right fun e => hj (((σ j.1).org j.2).2.symm.trans (congrArg cls e))]
    simp only [dite_true, Subtype.ext_iff]
  -- Replace the views of the classes one at a time.
  · choose Ξ _ _ U hU H using fun t => (M t).hides fun o => b o
    refine ⟨∀ t, Ξ t, inferInstance, inferInstance, fun ξ j => U j.1 (ξ _) j.2, fun ξ j => hU _ _ _, fun d hd => ?_⟩
    have := Indist.pi_shift (fun t => H t _ (valid t hd))
      (Φ := fun w => (fun l : Σ t, (σ t).L => (w l.1).1 l.2, fun j : Σ t, (σ t).J => (w j.1).2 j.2))
      fun w t => IsProj.isShift (by fun_prop)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [← law_equiv ((Equiv.arrowProdEquivProdArrow _ _ Ξ).trans
      ((Equiv.piCurry fun t l => (σ t).space l).symm.prodCongr (.refl _)))]
    exact this

end Pke.IndependentFactors
