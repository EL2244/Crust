import NoAdvice.Tools.Masks

/-! # The tables of several openings, or several sharings, side by side -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Classical

variable {X S : Type} [Fintype X] [Fintype S]

/-- Every cell is opened by the opening of its class. -/
def glueOpenMaps {Cell Name Comp : Type} [Fintype Cell] [Fintype Comp] {cls : Cell → S}
    {ο : ∀ s, Open X {κ // cls κ = s} Name} (e : ∀ s, Comp ≃ (ο s).Comp) (ν : ∀ t, (ο t).Maps 0 1) :
    (Open.glue cls ο e).Maps 0 1 := by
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
  refine {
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
    hides _ := indist_one }
  · rintro ⟨t, l⟩
    dsimp only
    split_ifs with h
    · subst h
      exact (ν _).cof_mem ..
    · exact zero_mem _
  · rw [sum_sigma_eq_single _ (cls κ) fun l hl => by rw [dite_eq_right hl, mul_zero],
      (e _).sum_comp fun c => (ν _).pair _ k x c 0, (e _).sum_comp fun c => (ν _).pair _ k x c 1]
    simpa only [total, dite_true] using (ν _).identity _ k x (part _ po) hpo

/-- Every product is shared by the sharing of its class. -/
def glueShareMaps {P : Pairs X} {cls : P.O → S} {σ : ∀ s, Share (P.restrict cls s)}
    (M : ∀ t, (σ t).Maps (fun _ _ => True) 0 1) : (Share.glue cls σ).Maps (fun _ _ => True) 0 1 := by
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
  refine {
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
    hides _ := ⟨Unit, inferInstance, inferInstance, 0, fun _ _ _ => zero_mem _, fun _ _ => indist_one⟩ }
  · split_ifs
    exacts [degLE_pi.1 (degLE_pi.1 (((M _).cof_deg _).comp_affine (affine _)) _) _, .const 0]
  · dsimp only
    split_ifs
    exacts [(M _).cof_mem _ _ (valid _ hd) .., zero_mem _]
  · have := (M (cls o)).identity (ω _) _ (valid _ hd) ⟨o, rfl⟩
    rw [show (P.restrict cls _).left (part _ d) ⟨o, rfl⟩ = P.left d o from sum ..,
      show (P.restrict cls _).right (part _ d) ⟨o, rfl⟩ = P.right d o from sum ..] at this
    rw [this, sum_sigma_eq_single _ (cls o) fun l hl => by rw [dite_eq_right hl, mul_zero], Finset.sum_filter,
      Finset.sum_filter, sum_sigma_eq_single _ (cls o) fun j hj =>
        ite_eq_right fun e => hj (((σ j.1).org j.2).2.symm.trans (congrArg cls e))]
    simp only [dite_true, Subtype.ext_iff]

end NoAdvice
