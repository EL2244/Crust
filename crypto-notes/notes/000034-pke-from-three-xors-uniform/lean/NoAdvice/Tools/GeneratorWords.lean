import NoAdvice.Tools.Masks

/-! # From uniform words to uniform components

The reduction treats the generator whose words are uniform in given spaces. The scheme uses the generator with one
uniform component for each window. The two have the same distribution. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

section
variable {X Pr Pr' Co : Type} [Fintype X] [Fintype Pr] [Fintype Pr'] (W : Option (Pr × Fin 2) → Keys.Sub X)

/-- The first word plus the products of the other words, in pairs. -/
def wordsLaw : Law (Table X) :=
  law fun t : ∀ o, W o => (t none : Table X) + ∑ π, (t (some (π, 0)) : Table X) * t (some (π, 1))

theorem wordsLaw_reindex (f : Pr' ≃ Pr) : (wordsLaw fun o => W (o.map (Prod.map f id))) = wordsLaw W :=
  (law_equiv (Equiv.piCongrLeft (fun o => W o) (f.prodCongr (.refl (Fin 2))).optionCongr).symm _).symm.trans
    (law_congr fun t =>
      congrArg ((t none : Table X) + ·) (f.sum_comp fun π => (t (some (π, 0)) : Table X) * t (some (π, 1))))

/-- Constants may be added to the factors, if the first word absorbs the factors. -/
theorem wordsLaw_sup_const (top : ∀ o, W o ⊔ Bl Finset.univ ≤ W none) :
    (wordsLaw fun o => W o ⊔ Bl Finset.univ) = wordsLaw W := by
  have split := law_of_surjective (AddMonoidHom.mk'
    (fun (p : (Option (Pr × Fin 2) → Bl (Finset.univ : Finset X)) × ∀ o, W o) o =>
      (⟨p.2 o + p.1 o, Submodule.add_mem_sup (p.2 o).2 (p.1 o).2⟩ : ↥(W o ⊔ Bl Finset.univ)))
    fun _ _ => funext fun o => Subtype.ext (add_add_add_comm ..)) fun y => by
      choose t ht c hc sum using fun o => Submodule.mem_sup.1 (y o).2
      exact ⟨(fun o => ⟨c o, hc o⟩, fun o => ⟨t o, ht o⟩), funext fun o => Subtype.ext (sum o)⟩
  rw [wordsLaw, wordsLaw, ← law_comp split]
  refine law_prod_const fun c => ?_
  have const (o) : (c o : Table X) ∈ W none := top none (Submodule.mem_sup_right (c o).2)
  have cross (o p) (u : W p) : (c o : Table X) * u ∈ W none :=
    mul_mem_of_Bl_univ (c o).2 (top p (Submodule.mem_sup_left u.2))
  let shift (u : ∀ p, W (some p)) : W none :=
    ⟨c none + ∑ π, ((c (some (π, 1)) : Table X) * u (π, 0) + (c (some (π, 0)) : Table X) * u (π, 1) +
        (c (some (π, 0)) : Table X) * c (some (π, 1))),
      add_mem (const _) (sum_mem fun π _ =>
        add_mem (add_mem (cross ..) (cross ..)) (mul_mem_of_Bl_univ (c _).2 (const _)))⟩
  let join := (Equiv.piOptionEquivProd (β := fun o => W o)).symm
  refine (law_equiv join _).symm.trans (.trans ?_ (law_equiv join _))
  refine .trans (law_congr fun p => ?_) (law_comp_fst (fun u => law_add_right (shift u)) _)
  simp only [shift, join, Equiv.piOptionEquivProd_symm_apply, AddMonoidHom.mk'_apply, Submodule.coe_add, mul_add,
    Finset.sum_add_distrib, mul_comm]
  abel

theorem law_value_eq [DecidableEq X] [Fintype Co] (q : Quadratic X Pr Co)
    (eq : ∀ o, W o = ⨆ (γ) (_ : q.word γ = o), Bl (q.win γ)) :
    (law fun t : ∀ γ, Bl (∅ ∪ q.win γ) => Quadratic.value q.word fun γ => (t γ : Table X)) = wordsLaw W := by
  have mem (t : ∀ γ, Bl (∅ ∪ q.win γ)) (o) : Quadratic.total q.word (fun γ => (t γ : Table X)) o ∈ W o :=
    eq o ▸ sum_mem fun γ hγ => Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hγ).2
      (Bl.mono (t γ).2 Finset.subset_union_right))
  have onto := law_of_surjective (AddMonoidHom.mk' (fun t o => (⟨_, mem t o⟩ : W o)) fun t t' =>
    funext fun o => Subtype.ext (Quadratic.total_add _ _ _ o)) fun y => by
      obtain ⟨t, ht, sum⟩ := exists_sum_fiber (y := fun o => (y o : Table X)) fun o => (eq o).le (y o).2
      exact ⟨fun γ => ⟨t γ, by simpa using ht γ⟩, funext fun o => Subtype.ext (sum o)⟩
  rw [wordsLaw, ← law_comp onto]
  rfl

end

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X Pr Co : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Fintype (Pr a)] [∀ a, Fintype (Co a)] {q : ∀ a, Quadratic (X a) (Pr a) (Co a)}

/-- A generator stays pseudorandom when everything is made blind to a computed set. -/
theorem SecureQuadratic.of_empty (h : SecureQuadratic e q fun _ => ∅) (hZ : Unif.Listed e fun a => X a → F2)
    {D : ∀ a, Finset (X a)} (hD : PTime e D) : SecureQuadratic e q D := by
  have twice (a) (U : Finset (X a)) (x) : zeroOn (∅ ∪ U) (zeroOn (D a) x) = zeroOn (D a ∪ U) x := funext fun c => by
    by_cases c ∈ U <;> by_cases c ∈ D a <;> simp [zeroOn, *]
  refine (Secure.map h fun a (t : Table (X a)) x => t (zeroOn (D a) x)).congr (fun a => ?_) fun a => ?_
  · rw [Quadratic.law_windows, Quadratic.law_windows, law_map]
    exact law_congr fun t => funext fun x => by simp only [Quadratic.value_apply, twice]
  · rw [← law_comp_zeroOn, ← law_comp_zeroOn, law_map]
    exact law_congr fun t => funext fun x => by simp [zeroOn]

end NoAdvice
