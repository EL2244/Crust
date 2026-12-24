import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorOnSpaces
import ThreeXors.IndependentFactors.Share.ConditionsOnWindows
import ThreeXors.ThinTables.Tables.ScalingAndMixing
import ThreeXors.ThinTables.Windows.DimensionBound

/-! # Indexing components by names

All generators of a family must have the same components. So Theorem 21.32 gives each window of a role a name of a fixed
length (`Listing`), and has one component for every possible name. A name that is not used gets the window of all
coordinates, and contributes a constant table. Such constants do no harm, by Lemma 21.20(c). -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

/-- A family of windows with distinct names, which are strings of length `l` over `H`. -/
structure Listing (X H : Type) (l : ℕ) : Type 1 where
  Idx : Type
  win : Idx → Finset X
  name : Naming Idx H l

namespace Listing
variable {X H : Type} {l : ℕ} (Γ : Listing X H l)

/-- The space of the sums of tables blind to the listed windows. -/
def space : Keys.Sub X := ⨆ γ, Bl (Γ.win γ)

/-- Every window of the list satisfies `p`. -/
def All (p : Finset X → Prop) : Prop := ∀ γ, p (Γ.win γ)

/-- The listing of the windows `win i` whose indices satisfy `p`. Their names are filled up to length `l` with the
symbol `h`. -/
def filter {I : Type} {l' : ℕ} (win : I → Finset X) (name : Naming I H l') (p : I → Prop) (h : H) (hl : l' ≤ l) :
    Listing X H l :=
  ⟨{i // p i}, fun i => win i, (name.subtype p).pad h hl⟩

theorem space_filter {I : Type} {l' : ℕ} (win : I → Finset X) (name : Naming I H l') (p : I → Prop) (h : H)
    (hl : l' ≤ l) : (filter win name p h hl).space = ⨆ (i) (_ : p i), Bl (win i) := iSup_subtype

variable [Fintype X]

/-- The window with the name `c`, or the set of all coordinates if that name is not used. -/
noncomputable def window (c : Fin l → H) : Finset X :=
  if h : ∃ γ, Γ.name.f γ = List.ofFn c then Γ.win h.choose else Finset.univ

/-- A property of the listed windows and of the set of all coordinates holds at every name. -/
theorem All.window {Γ : Listing X H l} {p : Finset X → Prop} (h : Γ.All p) (top : p Finset.univ) (c : Fin l → H) :
    p (Γ.window c) := by
  unfold Listing.window
  split_ifs
  exacts [h _, top]

/-- The windows at all names span the listed space together with the constants. -/
theorem iSup_window [Nonempty H] : ⨆ c, Bl (Γ.window c) = Γ.space ⊔ Bl Finset.univ := by
  refine le_antisymm (iSup_le (All.window (p := fun W => Bl W ≤ _) (fun γ => ?_) le_sup_right)) (sup_le ?_ ?_)
  · exact le_sup_of_le_left (le_iSup (fun γ => Bl (Γ.win γ)) γ)
  · refine iSup_le fun γ => le_iSup_of_le (fun i => (Γ.name.f γ)[i.1]'(i.2.trans_eq (Γ.name.length γ).symm)) ?_
    have e : Γ.name.f γ = List.ofFn fun i : Fin l => (Γ.name.f γ)[i.1]'(i.2.trans_eq (Γ.name.length γ).symm) :=
      List.ext_getElem (by simp [Γ.name.length]) (by simp)
    have ex : ∃ γ', Γ.name.f γ' = _ := ⟨γ, e⟩
    rw [window, dite_eq_left ex, Γ.name.inj (ex.choose_spec.trans e.symm)]
  · exact le_iSup_of_le (Classical.arbitrary _) (Bl_antitone (Finset.subset_univ _))

variable {Nd : Type} {C : Codes} [DecidableEq X]

/-- The listing of the sets of all consistent terms of at most `c` literals, each a node or from the pool `own`. A term
is named by its literals. -/
noncomputable def terms (σ : System Nd C X) (own : Lit Nd C → Prop) (c : ℕ) {m : ℕ} (tag : Bool ↪ H)
    (name : Naming (Lit Nd C) H m) (hl : c * (m + 1) ≤ l) : Listing X H l :=
  filter (fun w : {w : List (Lit Nd C) // w.length ≤ c} => σ.meet w.1.toFinset) (name.list tag c)
    (fun w => Fresh own c w.1.toFinset) (tag false) hl

variable {σ : System Nd C X} {own : Lit Nd C → Prop} {c m : ℕ} {tag : Bool ↪ H} {name : Naming (Lit Nd C) H m}
  {hl : c * (m + 1) ≤ l}

/-- The set of each listed term is (`own`, `c`)-large. -/
theorem all_terms : (terms σ own c tag name hl).All (Inside σ own c .univ) :=
  fun w => ⟨_, w.2, Finset.inter_subset_right⟩

/-- The listed terms span the same space as all (`own`, `c`)-large windows. -/
theorem space_terms : (terms σ own c tag name hl).space = span (Inside σ own c .univ) := by
  refine le_antisymm (iSup_le fun w => Bl_le_span (all_terms w)) (iSup₂_le fun W ⟨L, hL, sub⟩ => ?_)
  refine le_iSup_of_le ⟨⟨L.toList, by simpa using hL.card_le⟩, by simpa using hL⟩ (Bl_antitone ?_)
  simpa [terms, filter] using sub

end Listing

variable {X Pr Pr' : Type} [Fintype X] [Fintype Pr] [Fintype Pr'] {s : ℕ} {ε : ℝ}

/-- Security does not depend on how the products are indexed. -/
theorem QuadraticOn.reindex {W : Option (Pr × Fin 2) → Keys.Sub X} (h : QuadraticOn W s ε) (e : Pr' ≃ Pr) :
    QuadraticOn (fun o => W (o.map (Prod.map e id))) s ε := by
  let pull := (Equiv.piCongrLeft (fun o => W o) (e.prodCongr (.refl (Fin 2))).optionCongr).symm
  refine (congrArg (· ≈[s, ε] _) ((law_equiv pull _).symm.trans (law_congr fun t => ?_))).mpr h
  exact congrArg ((t none : Table X) + ·) (e.sum_comp fun π => (t (some (π, 0)) : Table X) * t (some (π, 1)))

/-- A form of **Lemma 21.20(c).** If the space of Y₀ contains the constants and all other spaces, then the generator
stays secure when the constants are added to every space. The new terms are absorbed by Y₀. -/
theorem QuadraticOn.sup_const {W : Option (Pr × Fin 2) → Keys.Sub X} (h : QuadraticOn W s ε)
    (top : ∀ o, W o ⊔ Bl Finset.univ ≤ W none) : QuadraticOn (fun o => W o ⊔ Bl Finset.univ) s ε := by
  -- Draw each table as a uniform element of the old space plus a uniform constant, and fix the constants.
  have split := law_of_surjective (AddMonoidHom.mk'
    (fun (p : (Option (Pr × Fin 2) → Bl (Finset.univ : Finset X)) × ∀ o, W o) o =>
      (⟨p.2 o + p.1 o, Submodule.add_mem_sup (p.2 o).2 (p.1 o).2⟩ : ↥(W o ⊔ Bl Finset.univ)))
    fun _ _ => funext fun o => Subtype.ext (add_add_add_comm ..)) fun y => by
      choose t ht c hc sum using fun o => Submodule.mem_sup.1 (y o).2
      exact ⟨(fun o => ⟨c o, hc o⟩, fun o => ⟨t o, ht o⟩), funext fun o => Subtype.ext (sum o)⟩
  rw [QuadraticOn, Pseudorandom, ← law_comp split]
  refine (congrArg (· ≈[s, ε] _) (law_prod_const fun c => ?_)).mpr h
  -- The new terms `shift` lie in the space of Y₀ and do not depend on Y₀.
  have const (o) : (c o : Table X) ∈ W none := top none (Submodule.mem_sup_right (c o).2)
  have cross (o p) (u : W p) : (c o : Table X) * u ∈ W none :=
    mul_mem_of_Bl_univ (c o).2 (top p (Submodule.mem_sup_left u.2))
  let shift (u : ∀ p, W (some p)) : W none :=
    ⟨c none + ∑ π, ((c (some (π, 1)) : Table X) * u (π, 0) + (c (some (π, 0)) : Table X) * u (π, 1) +
        (c (some (π, 0)) : Table X) * c (some (π, 1))),
      add_mem (const _) (sum_mem fun π _ =>
        add_mem (add_mem (cross ..) (cross ..)) (mul_mem_of_Bl_univ (c _).2 (const _)))⟩
  -- So Y₀ absorbs them.
  let join := (Equiv.piOptionEquivProd (β := fun o => W o)).symm
  refine (law_equiv join _).symm.trans (.trans ?_ (law_equiv join _))
  refine .trans (law_congr fun p => ?_) (law_comp_fst (fun u => law_add_right (shift u)) _)
  simp only [shift, join, Equiv.piOptionEquivProd_symm_apply, AddMonoidHom.mk'_apply, Submodule.coe_add, mul_add,
    Finset.sum_add_distrib, mul_comm]
  abel

/-- A generator that is secure on listed spaces is secure with one component for each role and name, if the space of Y₀
contains the constants and all other spaces. -/
theorem QuadraticOn.holdsOn_window [DecidableEq X] {H : Type} [Fintype H] [Nonempty H] {l : ℕ}
    {Γ : Option (Pr × Fin 2) → Listing X H l} (h : QuadraticOn (fun o => (Γ o).space) s ε)
    (top : ∀ o, (Γ o).space ⊔ Bl Finset.univ ≤ (Γ none).space) :
    Quadratic.HoldsOn (Pr := Pr) (Co := Option (Pr × Fin 2) × (Fin l → H)) ⟨Prod.fst, fun c => (Γ c.1).window c.2⟩
      ∅ s ε :=
  (h.sup_const top).holdsOn _ fun o => by
    rw [← Listing.iSup_window, iSup_prod]
    simp only [iSup_comm (ι' := _ = o), iSup_iSup_eq_left]

end Pke.IndependentFactors
