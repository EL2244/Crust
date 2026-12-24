import DecodingHard.Sets

/-!
# Spurious sets survive a test (Section 4)

Lemma 4.2 is proved here in the way that Section 2 tells it. We overwrite the members of the set so that the functional stays
the same and few different members remain, and then recall that a spurious set has to be a crowd. No change of variables is
needed.
-/

noncomputable section

namespace DecodingHard

open Complexity Finset Matrix Module

variable {n j : ℕ}

/-- The codimension of a space of tests. -/
def codim (U : Submodule F2 (Test n)) : ℕ := n + 1 - finrank F2 U

theorem codim_anti {U U' : Submodule F2 (Test n)} (h : U ≤ U') : codim U' ≤ codim U :=
  Nat.sub_le_sub_left (Submodule.finrank_mono h) _

/-- The members of `T` that pass a test, as a linear function of the test. -/
def survivors (T : Assignments n) : Test n →ₗ[F2] Assignments n where
  toFun a := T * test a
  map_add' a b := funext fun z => by simp [mul_add]
  map_smul' c a := funext fun z => by simp [mul_left_comm]

/-- The tests whose survivors cancel in degree `j`. For a functional of degree `j + 1`, this is the paper's `Ann`. -/
def cancelling (T : Assignments n) (j : ℕ) : Submodule F2 (Test n) := (invisible n j).comap (survivors T)

theorem mem_cancelling {T : Assignments n} {a : Test n} :
    a ∈ cancelling T j ↔ ∀ f, HasDegreeLE f j → T ⬝ᵥ (test a * f) = 0 := by
  simp only [← mul_dotProduct]
  exact mem_invisible

/-! ## Overwriting the members -/

/-- Adding a cancelling test to each variable of each member does not affect the functional. -/
theorem sum_overwrite {T : Assignments n} {u : Fin n → Test n} (hu : ∀ i, u i ∈ cancelling T j) {f : Word n → F2}
    (hf : HasDegreeLE f (j + 1)) : (T ⬝ᵥ fun z => f fun i => z i - test (u i) z) = T ⬝ᵥ f := by
  let ρ (z : Word n) : Word n := fun i => z i - test (u i) z
  -- The variables of a monomial are overwritten one at a time, and `g` collects the others.
  have step {d f} (hf : HasDegreeLE f d) : ∀ {e g}, HasDegreeLE g e → d + e ≤ j + 1 →
      ∑ z, T z * (f (ρ z) * g z) = ∑ z, T z * (f z * g z) := by
    induction hf using HasDegreeLEIn.induction with
    | const => exact fun _ _ => rfl
    | add f f' d _ _ ih ih' => exact fun hg le => by simp only [add_mul, mul_add, sum_add_distrib, ih hg le, ih' hg le]
    | mul_coord f d i hf ih =>
      intro e g hg le
      have moved : HasDegreeLE (fun z => f (ρ z)) d := hf.comp_affine fun i => (hasDegreeLE_apply i).sub (degree_test (u i))
      have cancel := mem_cancelling.1 (hu i) _ ((moved.mul hg).mono (by omega))
      calc ∑ z, T z * (f (ρ z) * (z i - test (u i) z) * g z)
          = ∑ z, T z * (f (ρ z) * (z i * g z)) - T ⬝ᵥ (test (u i) * fun z => f (ρ z) * g z) := by
            rw [dotProduct, ← sum_sub_distrib]
            exact sum_congr rfl fun z _ => by simp only [Pi.mul_apply]; ring
        _ = ∑ z, T z * (f z * z i * g z) := by
            simp only [cancel, ih ((hasDegreeLE_apply i).mul hg) (by omega), sub_zero, mul_assoc]
  simpa only [mul_one, dotProduct] using step hf (e := 0) (.const 1) le_rfl

/-- Suppose that the cancelling tests and the constant 1 span a space of codimension `s`. Then `T` is a set of at most `2 ^ s`
members in disguise. -/
theorem exists_small_disguise (T : Assignments n) (j : ℕ) : ∃ T' : Assignments n, T - T' ∈ invisible n (j + 1) ∧
    hammingNorm T' ≤ 2 ^ codim (cancelling T j ⊔ Submodule.span F2 {Test.one}) := by
  classical
  set U := cancelling T j ⊔ Submodule.span F2 {Test.one}
  obtain ⟨W, complement⟩ := U.exists_isCompl
  have dim : finrank F2 W = codim U := by
    have := Submodule.finrank_add_eq_of_isCompl complement
    simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    unfold codim
    omega
  obtain ⟨b, -, rfl⟩ := W.exists_linearIndependent_span_eq dim
  -- Up to a cancelling test, each variable is a function of the outcomes of the `s` tests `b`.
  have express (i : Fin n) : ∃ u ∈ cancelling T j, ∃ σ : (Fin (codim U) → F2) → F2,
      ∀ z, z i - test u z = σ fun k => test (b k) z := by
    obtain ⟨a, ha, w, hw, eq⟩ := Submodule.mem_sup.1 (complement.sup_eq_top.ge (Submodule.mem_top (x := Test.var i)))
    obtain ⟨u, hu, o, ho, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.1 ho
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hw
    refine ⟨u, hu, fun t => c₀ + ∑ k, c k * t k, fun z => ?_⟩
    have sum : test (∑ k, c k • b k) z = ∑ k, test (c k • b k) z := sum_dotProduct ..
    simp only [← test_var i z, ← eq, test_add, sum, test_smul, test_one]
    ring
  choose u hu σ hσ using express
  let point (t : Fin (codim U) → F2) : Word n := fun i => σ i t
  refine ⟨∑ z, T z • only (point fun k => test (b k) z), mem_invisible.2 fun f hf => ?_, ?_⟩
  · rw [sub_dotProduct, sub_eq_zero, ← sum_overwrite hu hf, sum_dotProduct]
    simp only [hσ, smul_dotProduct, only_dotProduct]
    rfl
  · refine (hammingNorm_le_card (s := univ.image point) fun x hx => ?_).trans (card_image_le.trans (by simp))
    have other (t) : x ≠ point t := fun h => hx (h ▸ mem_image_of_mem _ (mem_univ t))
    simp [only, other]

/-! ## Few tests spoil a spurious set -/

variable {Q : QuadraticSystem} {T : Assignments Q.n}

/-- The sets of solutions in disguise (the paper's `E_j`). -/
def honest (Q : QuadraticSystem) (j : ℕ) : Submodule F2 (Assignments Q.n) :=
  Submodule.span F2 (only '' Q.solutions) ⊔ invisible Q.n j

/-- **Definition 4.1.** A set is *spurious* if it is plausible, and yet is not a set of solutions in disguise. -/
def Spurious (Q : QuadraticSystem) (j : ℕ) (T : Assignments Q.n) : Prop := T ∈ plausible Q j ∧ T ∉ honest Q j

theorem only_mem_honest {z : Word Q.n} (hz : z ∈ Q.solutions) : only z ∈ honest Q j :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨z, hz, rfl⟩)

theorem invisible_le_honest : invisible Q.n j ≤ honest Q j := le_sup_right

theorem honest_le_plausible : honest Q j ≤ plausible Q j :=
  sup_le (Submodule.span_le.2 fun _ ⟨_, hz, eq⟩ => eq ▸ only_mem_plausible hz) invisible_le_plausible

/-- With at most one solution, an honest set is the empty set in disguise or the solution in disguise. -/
theorem honest_cases (unique : Q.solutions.Subsingleton) (h : T ∈ honest Q j) :
    T ∈ invisible Q.n j ∨ ∃ z ∈ Q.solutions, T - only z ∈ invisible Q.n j := by
  rcases unique.eq_empty_or_singleton with none | ⟨z, one⟩
  · exact .inl (by simpa [honest, none] using h)
  obtain ⟨S, hS, D, hD, rfl⟩ := Submodule.mem_sup.1 h
  rw [one, Set.image_singleton] at hS
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hS
  rcases F2.eq_zero_or_one c with rfl | rfl
  · exact .inl (by simpa using hD)
  · exact .inr ⟨z, by simp [one], by simpa using hD⟩

theorem Spurious.sub (h : Spurious Q j T) {S : Assignments Q.n} (hS : S ∈ honest Q j) : Spurious Q j (T - S) :=
  ⟨Submodule.sub_mem _ h.1 (honest_le_plausible hS), fun k => h.2 (by simpa using Submodule.add_mem _ k hS)⟩

/-- A spurious set has a wrong assignment among its members. -/
theorem Spurious.exists_wrong (h : Spurious Q j T) : ∃ z, T z ≠ 0 ∧ z ∉ Q.solutions := by
  by_contra! right
  have members : ∑ z, T z • only z = T := funext fun x => by simp [only, Pi.single_apply]
  refine h.2 (members ▸ Submodule.sum_mem _ fun z _ => ?_)
  by_cases absent : T z = 0
  · simp [absent]
  · exact Submodule.smul_mem _ _ (only_mem_honest (right z absent))

/-- **Lemma 4.2.** Few tests make the survivors of a spurious set cancel. -/
theorem Spurious.codim_cancelling (h : Spurious Q (j + 2) T) : j + 2 ≤ codim (cancelling T (j + 1)) := by
  obtain ⟨T', same, small⟩ := exists_small_disguise T (j + 1)
  have h' : Spurious Q (j + 2) T' := sub_sub_cancel T T' ▸ h.sub (invisible_le_honest same)
  obtain ⟨z, member, wrong⟩ := h'.exists_wrong
  by_cases one : Test.one ∈ cancelling T (j + 1)
  · -- The whole set cancels in degree `j + 1`, which takes `2 ^ (j + 2)` members.
    have cancels : T' ∈ invisible Q.n (j + 1) := mem_invisible.2 fun f hf => by
      rw [← sub_eq_zero.1 ((sub_dotProduct ..).symm.trans (mem_invisible.1 same f (hf.mono (by omega))))]
      simpa [dotProduct] using mem_cancelling.1 one f hf
    rw [sup_eq_left.2 (Submodule.span_le.2 (Set.singleton_subset_iff.2 one))] at small
    exact (Nat.pow_le_pow_iff_right one_lt_two).1
      ((le_card_of_invisible cancels fun empty => member (congrFun empty z)).trans small)
  · -- The crowd has `2 ^ (j + 1)` members, and the constant 1 adds one to the codimension.
    have := (Nat.pow_le_pow_iff_right one_lt_two).1 ((crowd h'.1 member wrong).trans small)
    rw [codim, Submodule.finrank_sup_span_singleton one] at this
    unfold codim
    omega

/-- If the survivors of a test are `z` in disguise, then `z` passes the test, because passing it twice is the same as passing it
once. So the survivors of `T` and of `z` cancel each other. -/
theorem cancelling_of_survivors_only {T : Assignments n} {a : Test n} {z : Word n}
    (h : T * test a - only z ∈ invisible n (j + 1)) : a ∈ cancelling (T - only z) (j + 1) := by
  simp only [mem_invisible, sub_dotProduct, sub_eq_zero, mul_dotProduct, only_dotProduct] at h
  have passes : test a z = 1 := calc
    test a z = T ⬝ᵥ (test a * test a) := (h _ ((degree_test a).mono (by omega))).symm
    _ = T ⬝ᵥ (test a * 1) := congrArg _ (funext fun x => (F2.mul_self _).trans (mul_one _).symm)
    _ = 1 := h 1 (.const 1)
  exact mem_cancelling.2 fun f hf => by rw [sub_dotProduct, h f hf, only_dotProduct, Pi.mul_apply, passes, one_mul, sub_self]

/-- **Lemma 4.3.** If there is at most one solution, then few tests leave survivors that are no longer spurious. -/
theorem Spurious.codim_spoiling (unique : Q.solutions.Subsingleton) (h : Spurious Q (j + 2) T) :
    j + 2 ≤ codim ((honest Q (j + 1)).comap (survivors T)) := by
  rcases Q.solutions.eq_empty_or_nonempty with none | ⟨z, hz⟩
  · exact h.codim_cancelling.trans (codim_anti fun a ha => (honest_cases unique ha).resolve_right (by simp [none]))
  have cover (a) (ha : a ∈ (honest Q (j + 1)).comap (survivors T)) :
      a ∈ cancelling T (j + 1) ∨ a ∈ cancelling (T - only z) (j + 1) :=
    (honest_cases unique ha).imp_right fun ⟨z', hz', disguise⟩ => unique hz' hz ▸ cancelling_of_survivors_only disguise
  -- A vector space is never the union of two proper subspaces.
  rcases AddSubgroupClass.subset_union.1 cover with le | le
  · exact h.codim_cancelling.trans (codim_anti le)
  · exact (h.sub (only_mem_honest hz)).codim_cancelling.trans (codim_anti le)

end DecodingHard
