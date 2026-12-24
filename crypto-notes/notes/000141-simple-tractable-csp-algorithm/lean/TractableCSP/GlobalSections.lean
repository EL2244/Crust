import TractableCSP.Main

/-!
# Corollary 11.1 in Ó Conghaile's terms

Ó Conghaile tests a partial solution by a global section of the presheaf of formal sums, which is a pseudodistribution in
the sense of Definition 4.1, and asks the question for languages with a weak near-unanimity polymorphism.
-/

noncomputable section
namespace TractableCSP
open Finset Function Classical

variable {D V Λ : Type} [Fintype D] [Fintype V] [DecidableEq V] [CommRing Λ] {k ℓ : ℕ} {Z : Set (Partial V D)}
  {y z : Partial V D} {v : V} {Γ : ConstraintLanguage D}

/-- Each set U of at most k variables has a formal sum r U of members of Z on U. The sums restrict to each other, and the
sum on the variables of z is z. -/
def HasSectionThrough (Λ : Type) [CommRing Λ] (k : ℕ) (Z : Set (Partial V D)) (z : Partial V D) : Prop :=
  ∃ r : Finset V → Partial V D →₀ Λ, (∀ U, #U ≤ k → ∀ y ∈ (r U).support, y ∈ Z ∧ vars y = U) ∧
    (∀ U, #U ≤ k → ∀ W ⊆ U, (r U).mapDomain (restrict · W) = r W) ∧ r (vars z) = .single z 1

/-- The value does not change when the one exceptional argument moves. -/
def IsWeakNearUnanimity (w : (Fin ℓ → D) → D) : Prop :=
  2 ≤ ℓ ∧ ∀ i j x y, w (update (fun _ => x) i y) = w (update (fun _ => x) j y)

omit [Fintype D] in
theorem IsWeakNearUnanimity.isTaylor {w : (Fin ℓ → D) → D} (h : IsWeakNearUnanimity w) : IsTaylor w := by
  refine ⟨h.1, fun i => ?_⟩
  have := Fin.nontrivial_iff_two_le.2 h.1
  obtain ⟨j, other⟩ := exists_ne i
  refine ⟨(· ≠ j), (· ≠ i), by simpa using other.symm, by simp, fun x y => ?_⟩
  convert h.2 j i x y using 2 <;> ext <;> simp [update_apply]

omit [Fintype D] in
theorem vars_restrict (y : Partial V D) (U : Finset V) : vars (restrict y U) = vars y ∩ U := by
  ext v
  by_cases h : v ∈ U <;> simp [restrict, h]

theorem mapDomain_restrict_apply (r : Partial V D →₀ Λ) (W : Finset V) (y : Partial V D) :
    r.mapDomain (restrict · W) y = ∑ x with restrict x W = y, r x := by
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, sum_filter]

/-- The extensions of y to one more variable v are the assignments y ∪ {v ↦ a}. -/
theorem sum_assign (free : y v = none) {f : Partial V D → Λ} (supported : ∀ x, vars x ≠ insert v (vars y) → f x = 0) :
    ∑ a, f (assign y v a) = ∑ x with restrict x (vars y) = y, f x := by
  refine sum_of_injOn (assign y v) (fun a _ b _ same => by simpa [assign] using congrFun same v) (fun a _ => ?_)
    (fun x mem outside => supported x fun vars_x => outside ?_) fun _ _ => rfl
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    funext u
    by_cases h : u = v
    · simp [restrict, h, free]
    · by_cases h' : y u = none <;> simp [restrict, assign, h, h']
  · obtain ⟨a, value⟩ := Option.ne_none_iff_exists'.1 (mem_vars.1 (vars_x ▸ mem_insert_self v _))
    refine ⟨a, mem_univ a, funext fun u => ?_⟩
    have part := congrFun (mem_filter.1 mem).2 u
    have inside := Finset.ext_iff.1 vars_x u
    by_cases h : u = v
    · simp [assign, h, value]
    · by_cases h' : y u = none
      · simpa [assign, h, h', eq_comm] using inside
      · simpa [assign, restrict, h, h', eq_comm] using part

/-- **Section 4.** The linear system is solvable exactly when a global section passes through z. -/
theorem extendable_iff_section (size : #(vars z) ≤ k) : Extendable Λ k Z z ↔ HasSectionThrough Λ k Z z := by
  constructor
  · intro ⟨μ, marginal, support, one, others⟩
    let r (U : Finset V) : Partial V D →₀ Λ := Finsupp.equivFunOnFinite.symm fun y => if vars y = U then μ y else 0
    have step {U : Finset V} {v : V} (new : v ∉ U) (room : #U < k) : (r (insert v U)).mapDomain (restrict · U) = r U := by
      ext y
      rw [mapDomain_restrict_apply]
      by_cases h : vars y = U
      · subst h
        have free : y v = none := by simpa using new
        rw [← sum_assign free fun x other => by simp [r, other]]
        simp [r, vars_assign, marginal y v room free]
      · refine (sum_eq_zero fun x mem => ite_eq_right fun vars_x => h ?_).trans (ite_eq_right h).symm
        rw [← (mem_filter.1 mem).2, vars_restrict, vars_x, inter_eq_right.2 (subset_insert v U)]
    refine ⟨r, fun U size y mem => ?_, fun U size W sub => ?_, ?_⟩
    · obtain ⟨rfl, nonzero⟩ : vars y = U ∧ μ y ≠ 0 := by simpa [r] using mem
      exact ⟨by_contra fun outside => nonzero (support y size outside), rfl⟩
    · obtain ⟨S, rfl⟩ : ∃ S, U = W ∪ S := ⟨U, (union_eq_right.2 sub).symm⟩
      clear sub
      induction S using Finset.induction_on with
      | empty =>
        rw [union_empty]
        refine (Finsupp.mapDomain_congr fun x mem => ?_).trans Finsupp.mapDomain_id
        obtain ⟨rfl, -⟩ : vars x = W ∧ μ x ≠ 0 := by simpa [r] using mem
        funext u
        by_cases h : x u = none <;> simp [restrict, h]
      | insert v S _ ih =>
        rw [union_insert] at size ⊢
        by_cases old : v ∈ W ∪ S
        · rw [insert_eq_of_mem old] at size ⊢
          exact ih size
        rw [card_insert_of_notMem old] at size
        rw [← ih (by omega), ← step old size, ← Finsupp.mapDomain_comp]
        refine congrArg (Finsupp.mapDomain · _) (funext fun x => funext fun u => ?_)
        by_cases h : u ∈ W <;> simp [restrict, h]
    · ext y
      by_cases same : y = z
      · simp [r, same, one]
      · simpa [r, Finsupp.single_apply, Ne.symm same] using fun h => others y h same
  · intro ⟨r, supported, compatible, through⟩
    refine ⟨fun y => r (vars y) y, fun y v room free => ?_, fun y size outside => ?_, by simp [through], fun y same other => ?_⟩
    · have size : #(insert v (vars y)) ≤ k := (card_insert_le _ _).trans room
      simp only [vars_assign]
      rw [← compatible _ size _ (subset_insert v _), mapDomain_restrict_apply]
      exact sum_assign free fun x other => Finsupp.notMem_support_iff.1 fun mem => other (supported _ size x mem).2
    · exact Finsupp.notMem_support_iff.1 fun mem => outside (supported _ size y mem).1
    · simp [same, through, Finsupp.single_apply, other.symm]

/-- The rule over a ring subsumes the two rules of k-consistency. -/
theorem Extendable.consistent [Nontrivial Λ] (h : Extendable Λ k Z z) (size : #(vars z) ≤ k) : Consistent k Z z := by
  refine ⟨fun U => ?_, fun room v free => ?_⟩
  · obtain ⟨r, supported, compatible, through⟩ := (extendable_iff_section size).1 h
    have same : restrict z (vars z ∩ U) = restrict z U := funext fun u => by by_cases h : z u = none <;> simp [restrict, h]
    refine (supported (vars z ∩ U) ((card_le_card inter_subset_left).trans size) _ ?_).1
    simp [← compatible _ size _ inter_subset_left, through, same]
  · obtain ⟨μ, marginal, support, one, -⟩ := h
    obtain ⟨a, -, nonzero⟩ := exists_ne_zero_of_sum_ne_zero (((marginal z v room free).trans one).trans_ne one_ne_zero)
    exact ⟨a, by_contra fun outside => nonzero (support _ (card_vars_assign room v a) outside)⟩

/-- Cohomological k-consistency accepts exactly when some partial solutions all have global sections over the integers
through them. -/
theorem cohomologicalAccepts_iff_sections {I : Instance Γ V} : CohomologicalAccepts k I ↔
    ∃ S ⊆ partialSolutions k I, S.Nonempty ∧ ∀ s ∈ S, HasSectionThrough ℤ k S s := by
  refine cohomologicalAccepts_iff_exists_family.trans (exists_congr fun S => and_congr_right fun sub => ?_)
  refine and_congr_right fun _ => forall₂_congr fun s mem => ?_
  rw [← extendable_iff_section (sub mem).1]
  exact and_iff_right_of_imp (·.consistent (sub mem).1)

/-- **Ó Conghaile's question.** With a weak near-unanimity polymorphism, some level decides the problem. -/
theorem sections_decide [Nonempty D] {w : (Fin ℓ → D) → D} (polymorphism : IsPolymorphism Γ w)
    (symmetric : IsWeakNearUnanimity w) : ∃ k, ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V),
      HasSolution I ↔ ∃ S ⊆ partialSolutions k I, S.Nonempty ∧ ∀ s ∈ S, HasSectionThrough ℤ k S s := by
  obtain ⟨k, d, correct⟩ := Tractable.exists_level ⟨ℓ, w, polymorphism, symmetric.isTaylor⟩
  refine ⟨k, fun V _ _ I => .trans ?_ cohomologicalAccepts_iff_sections⟩
  exact ⟨(·.cohomologicalAccepts k), fun accepts => (correct V I).1 (accepts.accepts d)⟩

end TractableCSP
