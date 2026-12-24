import DegreeFalls.Regularity.Minors

/-!
# Curves, generic points and flat limits

All the algebraic geometry that Section 10 needs happens along polynomial curves with one parameter `ζ`. There, "for
generic `ζ`" means for all but finitely many, which is written `∀ᶠ ζ in cofinite`.
-/

namespace DegreeFalls.SecondExample
noncomputable section
open Finset Module Filter

variable {k E ι ν : Type} [Field k] [AddCommGroup E] [Module k E]

/-! ## Polynomial curves -/

/-- The vector `a ζ` depends polynomially on `ζ`. -/
def IsCurve (a : k → E) : Prop := ∃ e, IsPolynomialIn (fun ζ (_ : Unit) => ζ) a e

theorem isCurve_iff {c : k → k} : IsCurve c ↔ ∃ e, HasDegreeLEIn (fun ζ (_ : Unit) => ζ) c e :=
  exists_congr fun _ => ⟨fun h => h LinearMap.id, fun h => by simpa using IsPolynomialIn.smul h (1 : k)⟩

theorem isCurve_id : IsCurve fun ζ : k => ζ := isCurve_iff.2 ⟨1, HasDegreeLEIn.coord (v := fun ζ (_ : Unit) => ζ) ()⟩

namespace IsCurve
variable {a b : k → E} {c : k → k}

theorem const (a : E) : IsCurve fun _ : k => a := ⟨0, .const a⟩

theorem add : IsCurve a → IsCurve b → IsCurve fun ζ => a ζ + b ζ
  | ⟨e, ha⟩, ⟨e', hb⟩ => ⟨max e e', (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩

theorem smul (hc : IsCurve c) (a : E) : IsCurve fun ζ => c ζ • a := (isCurve_iff.1 hc).imp fun _ h => .smul h a

theorem pow (hc : IsCurve c) (n : ℕ) : IsCurve fun ζ => c ζ ^ n :=
  have ⟨_, h⟩ := isCurve_iff.1 hc
  isCurve_iff.2 ⟨_, h.pow n⟩

theorem common_degree {a : ι → k → E} (h : ∀ i, IsCurve (a i)) (S : Finset ι) :
    ∃ e, ∀ i ∈ S, IsPolynomialIn (fun ζ (_ : Unit) => ζ) (a i) e := by
  choose e he using h
  exact ⟨S.sup e, fun i hi => (he i).mono (le_sup hi)⟩

theorem sum {a : ι → k → E} (h : ∀ i, IsCurve (a i)) (S : Finset ι) : IsCurve fun ζ => ∑ i ∈ S, a i ζ :=
  (common_degree h S).imp fun _ => .sum

theorem eventually_ne_zero (hc : IsCurve c) {ζ₀ : k} (nonzero : c ζ₀ ≠ 0) : ∀ᶠ ζ in cofinite, c ζ ≠ 0 := by
  obtain ⟨e, p, -, hp⟩ := isCurve_iff.1 hc
  obtain rfl : c = (MvPolynomial.uniqueAlgEquiv k Unit p).eval :=
    funext fun ζ => (hp ζ).trans MvPolynomial.eval₂_const_uniqueAlgEquiv.symm
  exact Polynomial.eventually_cofinite_not_isRoot fun zero => nonzero (by simp only [zero, Polynomial.eval_zero])

end IsCurve

section
variable {V G : Type} [Fintype V] [AddCommMonoid G] [DecidableEq G] {w : V → G} {δ : ι → G} {I : Ideal (Λ k V)}
  {f : k → ι → Λ k V}

/-- The quotient by a list of forms is smallest at the generic point of a curve. -/
theorem eventually_hilbert_le (h : ∀ ζ, Graded w δ I (f ζ)) (curve : ∀ i, IsCurve (f · i)) (S : Finset ι) (ζ₀ : k) :
    ∀ᶠ ζ in cofinite, ∀ T, hilbert w (I ⊔ idealOf (f ζ) S) T ≤ hilbert w (I ⊔ idealOf (f ζ₀) S) T := by
  obtain ⟨e, he⟩ := IsCurve.common_degree curve S
  obtain ⟨P, deg, nonzero, hP⟩ := exists_minor_hilbert_le (T := Set.univ) h he univ (fun _ _ _ _ => mem_univ _) ζ₀
  exact ((isCurve_iff.2 ⟨_, deg⟩).eventually_ne_zero nonzero).mono fun ζ hζ T => hP ζ hζ T T.subset_univ

/-- A list that is regular at one point of a curve is regular at its generic point. -/
theorem eventually_regular [CharP k 2] [PartialOrder G] [CanonicallyOrderedAdd G] {T : Set G} {S : Finset ι}
    (h : ∀ ζ, Graded w δ I (f ζ)) (hT : IsLowerSet T) (curve : ∀ i, IsCurve (f · i)) {ζ₀ : k}
    (reg : Regular w δ T I (f ζ₀) S) : ∀ᶠ ζ in cofinite, Regular w δ T I (f ζ) S :=
  (eventually_hilbert_le h curve S ζ₀).mono fun ζ le => reg.of_hilbert_le (h ζ₀) hT (h ζ).form fun T' _ => le T'

end

/-! ## Open properties -/

/-- A property of vectors is *open* if, whenever it holds at one point of a curve, it holds at its generic point. -/
def IsOpenProperty (P : (ν → k) → Prop) : Prop :=
  ∀ g : k → ν → k, (∀ j, IsCurve (g · j)) → ∀ ζ₀, P (g ζ₀) → ∀ᶠ ζ in cofinite, P (g ζ)

/-- Two open properties with an example each have a common example on the line through the two. -/
theorem IsOpenProperty.exists_and [Infinite k] {P Q : (ν → k) → Prop} (hP : IsOpenProperty P) (hQ : IsOpenProperty Q)
    {g₀ g₁ : ν → k} (h₀ : P g₀) (h₁ : Q g₁) : ∃ g, P g ∧ Q g ∧ ∀ j, g₀ j = 0 → g₁ j = 0 → g j = 0 := by
  let line (ζ : k) (j : ν) : k := g₀ j + ζ • (g₁ j - g₀ j)
  have curve (j : ν) : IsCurve (line · j) := (IsCurve.const _).add (isCurve_id.smul _)
  obtain ⟨ζ, p, q⟩ :=
    ((hP line curve 0 (by simpa [line] using h₀)).and (hQ line curve 1 (by simpa [line] using h₁))).exists
  exact ⟨line ζ, p, q, fun j z₀ z₁ => by simp [line, z₀, z₁]⟩

theorem IsOpenProperty.forall {P : ι → (ν → k) → Prop} (hP : ∀ i, IsOpenProperty (P i)) (S : Finset ι) :
    IsOpenProperty fun g => ∀ i ∈ S, P i g :=
  fun g curve ζ₀ h => (eventually_all_finset S).2 fun i hi => hP i g curve ζ₀ (h i hi)

theorem IsOpenProperty.exists_forall [Infinite k] {P : ι → (ν → k) → Prop} (hP : ∀ i, IsOpenProperty (P i))
    (each : ∀ i, ∃ g, P i g) (S : Finset ι) : ∃ g, ∀ i ∈ S, P i g := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i S _ ih =>
    obtain ⟨g, first, rest, -⟩ := (hP i).exists_and (.forall hP S) (each i).choose_spec ih.choose_spec
    exact ⟨g, by simpa using ⟨first, rest⟩⟩

/-! ## Flat limits -/

/-- The flat limit of the subspaces `L ζ` for `ζ → 0`. -/
def limit (L : k → Submodule k E) : Submodule k E where
  carrier := {x | ∃ a : k → E, IsCurve a ∧ a 0 = x ∧ ∀ ζ, ζ ≠ 0 → a ζ ∈ L ζ}
  zero_mem' := ⟨_, .const 0, rfl, fun _ _ => zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl, ma⟩ ⟨b, hb, rfl, mb⟩
    exact ⟨_, ha.add hb, rfl, fun ζ h => add_mem (ma ζ h) (mb ζ h)⟩
  smul_mem' := by
    rintro c _ ⟨a, ⟨e, ha⟩, rfl, ma⟩
    refine ⟨fun ζ => c • a ζ, ⟨e, fun ℓ => ?_⟩, rfl, fun ζ h => (L ζ).smul_mem c (ma ζ h)⟩
    simpa only [map_smul, smul_eq_mul] using (ha ℓ).const_mul c

variable [FiniteDimensional k E]

theorem eventually_finrank_limit_le (L : k → Submodule k E) :
    ∀ᶠ ζ in cofinite, finrank k (limit L) ≤ finrank k (L ζ) := by
  obtain ⟨b, independent, spans⟩ := (limit L).exists_linearIndependent_span_eq rfl
  have mem (i) : ∃ a : k → E, IsCurve a ∧ a 0 = b i ∧ ∀ ζ, ζ ≠ 0 → a ζ ∈ L ζ :=
    spans.le (Submodule.subset_span ⟨i, rfl⟩)
  choose a curve start mem using mem
  obtain ⟨e, he⟩ := IsCurve.common_degree curve univ
  obtain ⟨P, deg, nonzero, hP⟩ := exists_minor (a := fun ζ i => a i ζ) (x₀ := 0) (fun i => he i (mem_univ i))
    (by simpa only [start] using independent)
  filter_upwards [(isCurve_iff.2 ⟨_, deg⟩).eventually_ne_zero nonzero, eventually_cofinite_ne 0] with ζ hζ ne
  refine ((finrank_span_eq_card (hP ζ hζ)).trans (Fintype.card_fin _)).ge.trans (Submodule.finrank_mono ?_)
  exact Submodule.span_le.2 (Set.range_subset_iff.2 fun i => mem i ζ ne)

/-! ## Initial forms -/

/-- The terms of weight below `n`. -/
def termsBelow (weight : ι → ℕ) (n : ℕ) : (ι → E) →ₗ[k] ι → E where
  toFun P i := if weight i < n then P i else 0
  map_add' P Q := by funext i; by_cases h : weight i < n <;> simp [h]
  map_smul' c P := by funext i; by_cases h : weight i < n <;> simp [h]

omit [FiniteDimensional k E] in
theorem termsBelow_apply (weight : ι → ℕ) (n : ℕ) (P : ι → E) (i : ι) :
    termsBelow (k := k) weight n P i = if weight i < n then P i else 0 := rfl

/-- The initial forms of a space, that is, the parts of least weight of its elements, span a space that is as large. -/
theorem finrank_le_of_initial_mem [Fintype ι] (weight : ι → ℕ) {Z Z₀ : Submodule k (ι → E)}
    (initial : ∀ P ∈ Z, ∀ n, (∀ i, weight i < n → P i = 0) → termsBelow (k := k) weight (n + 1) P ∈ Z₀) :
    finrank k Z ≤ finrank k Z₀ := by
  let cut : ℕ → (ι → E) →ₗ[k] ι → E := termsBelow weight
  have cut_cut {m n : ℕ} (le : m ≤ n) (P : ι → E) : cut m (cut n P) = cut m P := by
    funext i
    simp only [cut, termsBelow_apply]
    grind
  have step (n : ℕ) (U : Submodule k (ι → E)) : finrank k (U.map (cut (n + 1))) =
      finrank k (U.map (cut n)) + finrank k (U.map (cut (n + 1)) ⊓ LinearMap.ker (cut n) : Submodule k (ι → E)) := by
    rw [← Submodule.finrank_map_add_finrank_inf_ker (cut n) (U.map (cut (n + 1))), ← Submodule.map_comp,
      show cut n ∘ₗ cut (n + 1) = cut n from LinearMap.ext (cut_cut n.le_succ)]
  have each (n : ℕ) : finrank k (Z.map (cut n)) ≤ finrank k (Z₀.map (cut n)) := by
    induction n with
    | zero => exact Submodule.finrank_mono (by rintro _ ⟨P, -, rfl⟩; exact ⟨0, zero_mem _, rfl⟩)
    | succ n ih =>
      rw [step, step]
      refine Nat.add_le_add ih (Submodule.finrank_mono ?_)
      rintro _ ⟨⟨P, hP, rfl⟩, zero⟩
      have least : cut n P = 0 := (cut_cut n.le_succ P).symm.trans zero
      exact ⟨⟨_, initial P hP n fun i hi => (ite_eq_left hi).symm.trans (congrFun least i), cut_cut le_rfl P⟩, zero⟩
  have all : cut (univ.sup weight + 1) = LinearMap.id :=
    LinearMap.ext fun P => funext fun i => ite_eq_left (Nat.lt_succ_of_le (le_sup (mem_univ i)))
  have := each (univ.sup weight + 1)
  rwa [all, Submodule.map_id, Submodule.map_id] at this

end
end DegreeFalls.SecondExample
