import FourSphere.Surgery.Double

/-!
# Surgery is effective (Section 7.3)

A surgery is certified by finitely many semilinear sets and maps, and the conditions on them are first-order. So an
algorithm finds it by exhaustive search.
-/
noncomputable section

namespace FourSphere

open Set Complexity

variable {α ι E F : Type} [Coded α] [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] {p q : ℕ}

/-- The family of maps that a list of formulas names. -/
def mapsOf (l : List Formula) (i : ι) : E → F := (l.getD (Finite.equivFin ι i) []).toMap

theorem effective_mapsOf (i : ι) : EffectiveMap fun l => (mapsOf l i : E → F) := by
  have : TuringComputable fun l : List Formula => l.getD (Finite.equivFin ι i) [] := by computable
  semilinear

theorem exists_mapsOf {f : ι → E → F} (h : ∀ i, IsSemilinearMap (f i)) : ∃ l, f = mapsOf l := by
  choose φ hφ using fun i => (h i).exists_formula
  exact ⟨List.ofFn (φ ∘ (Finite.equivFin ι).symm), funext fun i => by simp [mapsOf, hφ]⟩

/-- The formulas in `code` name the old and the new tubes of a surgery. -/
def Certifies (code : List Formula × List Formula) (N : Set E) (S : ι → R p × R q → E) (P : Set F) (C : Set E)
    (φ : E → F) : Prop :=
  SameGerm S (mapsOf code.1) ∧ Gluing (ι := ι) (p := p) (q := q) N (mapsOf code.1) P (mapsOf code.2) φ ∧
    C ⊆ N \ region (mapsOf code.1 : ι → R p × R q → E) (closedTube (5 / 4))

theorem Surgery.exists_code {N C : Set E} {S : ι → R p × R q → E} {P : Set F} {φ : E → F} (h : Surgery N S P C φ) :
    ∃ (code : _) (space map : Formula), P = space.toSet ∧ φ = map.toMap ∧ Certifies code N S P C φ := by
  obtain ⟨space, hP⟩ := h.isSemilinear.exists_formula
  obtain ⟨S₁, T, same, glue, clear⟩ := h
  obtain ⟨map, hφ⟩ := glue.equiv.isSemilinear.exists_formula
  obtain ⟨old, rfl⟩ := exists_mapsOf fun i => (glue.source.emb i).isSemilinear
  obtain ⟨new, rfl⟩ := exists_mapsOf fun i => (glue.target.emb i).isSemilinear
  exact ⟨(old, new), space, map, hP, hφ, same, glue, clear⟩

theorem isDecidable_certifies {code : α → List Formula × List Formula} {N C : α → Set E} {S : α → ι → R p × R q → E}
    {P : α → Set F} {φ : α → E → F} (hcode : TuringComputable code) (hN : Effective N) (hS : ∀ i, EffectiveMap fun a => S a i)
    (hP : Effective P) (hC : Effective C) (hφ : EffectiveMap φ) :
    IsDecidable {a | Certifies (code a) (N a) (S a) (P a) (C a) (φ a)} := by
  semilinear [effective_mapsOf]

theorem isDecidable_and {A B : α → Prop} (hA : IsDecidable {a | A a}) (hB : IsDecidable {a | B a}) :
    IsDecidable {a | A a ∧ B a} := by computable

variable {N C : Set E} {S : ι → R 3 × R 2 → E} {T : α → ι → R 2 × R 3 → E}

/-- If the surgeries on a computable family of circles can be done, then an algorithm does them. -/
theorem exists_effective_doubleSurgery (hN : IsSemilinear N) (hC : IsSemilinear C) (hS : ∀ i, IsSemilinearMap (S i))
    (hT : ∀ i, EffectiveMap fun a => T a i) (h : ∀ a, ∃ (M : Set F) (φ : _), DoubleSurgery N S (T a) M C φ) :
    ∃ (M : α → Set F) (φ : α → E → F), Effective M ∧ EffectiveMap φ ∧ ∀ a, DoubleSurgery N S (T a) (M a) C (φ a) := by
  obtain ⟨b, hb, found⟩ := search (β := ((List Formula × List Formula) × Formula × Formula) × _ × Formula × Formula)
    (fun a b => Certifies b.1.1 N S (b.1.2.1.toSet : Set (Roomier E 3 2)) (C ∪ core (T a)) b.1.2.2.toMap ∧
      Certifies b.2.1 (b.1.2.1.toSet : Set (Roomier E 3 2)) (fun i => b.1.2.2.toMap ∘ T a i) (b.2.2.1.toSet : Set F)
        (b.1.2.2.toMap '' C) b.2.2.2.toMap)
    (by apply isDecidable_and <;> refine isDecidable_certifies (by computable) ?_ ?_ ?_ ?_ ?_ <;> semilinear) fun a => by
      obtain ⟨M, _, -, P, φ₁, φ₂, first, second, -⟩ := h a
      obtain ⟨code₁, space₁, map₁, rfl, rfl, first⟩ := first.exists_code
      obtain ⟨code₂, space₂, map₂, rfl, rfl, second⟩ := second.exists_code
      exact ⟨((code₁, space₁, map₁), code₂, space₂, map₂), first, second⟩
  exact ⟨fun a => (b a).2.2.1.toSet, fun a => (b a).2.2.2.toMap ∘ ((b a).1.2.2.toMap : E → Roomier E 3 2),
    by semilinear, by semilinear, fun a =>
      ⟨(h a).choose_spec.choose_spec.1, _, _, _, ⟨_, _, (found a).1⟩, ⟨_, _, (found a).2⟩, rfl⟩⟩

/-- If the result is always the same space, then the algorithm also finds the identification with it. -/
theorem exists_effective_doubleSurgery_to {M : Set F} (hN : IsSemilinear N) (hM : IsSemilinear M) (hC : IsSemilinear C)
    (hS : ∀ i, IsSemilinearMap (S i)) (hT : ∀ i, EffectiveMap fun a => T a i)
    (h : ∀ a, ∃ φ, DoubleSurgery N S (T a) M C φ) :
    ∃ φ : α → E → F, EffectiveMap φ ∧ ∀ a, DoubleSurgery N S (T a) M C (φ a) := by
  obtain ⟨M', φ, hM', hφ, done⟩ := exists_effective_doubleSurgery hN hC hS hT fun a => ⟨M, h a⟩
  obtain ⟨g, hg, equiv⟩ := search_map (fun a g => IsPLEquiv g (M' a) M) (by semilinear) fun a => by
    obtain ⟨g, hg, -⟩ := (done a).unique (h a).choose_spec (.refl hN) (.refl _) (.refl _)
    exact ⟨g, hg.isSemilinear, hg⟩
  exact ⟨fun a => g a ∘ φ a, by semilinear, fun a => (done a).map (equiv a)⟩

end FourSphere
