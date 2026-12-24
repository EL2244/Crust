import Shared.ProofSystems.Algebraic.NormalForms
import Shared.ProofSystems.Algebraic.DerivedRules
/-!
# Boundary expansion forces a large degree in polynomial calculus

The theorem of Alekhnovich and Razborov for CNFs, over any field, in the form given by Mikša and Nordström. Reduce each
monomial modulo its own closure, and extend this linearly. The resulting map sends every line of a derivation of low degree
to 0, and it sends 1 to 1.

The theorems are `not_derives_one` and `linear_degree`. `Algebraic/Formal` restates them for formal polynomials.
-/
noncomputable section
namespace ProofSystems.PolynomialCalculus
variable {V : Type} [Fintype V] [DecidableEq V] {K : Type} [Field K] {Φ : CNF V} {r c : ℝ} {d : ℕ}
  {R : ((V → Bool) → K) →ₗ[K] (V → Bool) → K} {f : (V → Bool) → K}

/-- `R` sends each monomial to its normal form modulo its closure. -/
structure IsReduction (Φ : CNF V) (r : ℝ) (R : ((V → Bool) → K) →ₗ[K] (V → Bool) → K) : Prop where
  normal (T : Finset V) : R (term K T) ∈ spanOf K fun U =>
    U ⊆ T ∪ (closure Φ r T).biUnion Clause.vars ∧ U.card ≤ T.card ∧ ¬Reducible K (closure Φ r T) U
  equal (T : Finset V) : term K T - R (term K T) ∈ ideal K (closure Φ r T)

theorem exists_reduction (K : Type) [Field K] (Φ : CNF V) (r : ℝ) : ∃ R, IsReduction (K := K) Φ r R := by
  have (T : Finset V) := exists_normalForm (K := K) (S := closure Φ r T) (A := T ∪ (closure Φ r T).biUnion Clause.vars)
    (fun C hC v hv => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨C, hC, hv⟩)) Finset.subset_union_left le_rfl
  choose g normal equal using this
  obtain ⟨R, hR⟩ := exists_linearMap g
  exact ⟨R, fun T => hR T ▸ normal T, fun T => hR T ▸ equal T⟩

namespace IsReduction
variable (hR : IsReduction Φ r R) (hΦ : Φ.BoundaryExpands r c) (hc : 0 < c)
include hR hΦ hc

theorem one_ne_zero : R 1 ≠ 0 := fun h => by
  have := hR.equal ∅ (fun _ => true) (by simp [closure_empty hΦ hc])
  simp [term_empty, h] at this

variable (hd : ∀ T : Finset V, T.card ≤ d + 1 → 2 * (T.card : ℝ) ≤ c * r)
include hd

/-- On monomials whose closures lie in one small set of clauses, `R` is the normal form modulo that set. So it sends the
consequences of the set to 0. -/
theorem eq_zero {S : Finset (Clause V)} (hS : Few Φ r S)
    (hf : f ∈ spanOf K fun T => T.card ≤ d + 1 ∧ closure Φ r T ⊆ S) (h : f ∈ ideal K S) : R f = 0 := by
  have normal : R f ∈ spanOf K (¬Reducible K S ·) := map_mem_of_mem_spanOf R hf fun T hT =>
    spanOf_mono (hR.normal T) fun U ⟨vars, card, irreducible⟩ reducible =>
      irreducible ((reducible.closure hS).mono (closure_subset hΦ hc (hd T hT.1) (hd U (card.trans hT.1)) vars))
  have equal : f - R f ∈ ideal K S :=
    map_mem_of_mem_spanOf (LinearMap.id - R) hf fun T hT => ideal_mono (hR.equal T) hT.2
  exact eq_zero_of_irreducible normal (by simpa using Submodule.sub_mem _ h equal)

/-- A clause belongs to the closure of its own variables. -/
theorem clause (hr : 1 ≤ r) {C : Clause V} (hC : C ∈ Φ) (degree : HasCubeDegreeLE (C.falsity K) d) :
    R (C.falsity K) = 0 := by
  rcases falsity_cases degree with zero | ⟨card, mem⟩
  · rw [zero, map_zero]
  have card := Nat.le_succ_of_le card
  have own : C ∈ closure Φ r C.vars :=
    subset_closure (S := {C}) ⟨by simpa using hC, by simpa using hr⟩ (by simp +contextual [Enclosed]) (by simp)
  exact hR.eq_zero hΦ hc hd (few_closure hΦ hc (hd _ card)).of_half
    (spanOf_mono mem fun T hT => ⟨(Finset.card_le_card hT).trans card, closure_mono hT⟩)
    fun x hx => ite_eq_left (hx C own)

/-- Reducing before a multiplication by a variable makes no difference. -/
theorem multiply (v : V) (degree : f ∈ spanOf K fun T => T.card ≤ d) : R (coordinate K v * (f - R f)) = 0 := by
  obtain ⟨L, linear⟩ : ∃ L : ((V → Bool) → K) →ₗ[K] (V → Bool) → K, ∀ g, L g = R (coordinate K v * (g - R g)) :=
    ⟨⟨⟨fun g => R (coordinate K v * (g - R g)), fun g h => by simp only [map_add, add_sub_add_comm, mul_add]⟩,
      fun a g => by simp only [map_smul, ← smul_sub, mul_smul_comm, RingHom.id_apply]⟩, fun _ => rfl⟩
  rw [← linear, ← Submodule.mem_bot K]
  refine map_mem_of_mem_spanOf L degree fun T hT => ?_
  rw [Submodule.mem_bot, linear]
  have card {U : Finset V} (hU : U.card ≤ T.card) : (insert v U).card ≤ d + 1 :=
    (Finset.card_insert_le v U).trans (Nat.succ_le_succ (hU.trans hT))
  have grows : closure Φ r T ⊆ closure Φ r (insert v T) := closure_mono (Finset.subset_insert v T)
  have monomials : term K T - R (term K T) ∈
      spanOf K fun U => U ⊆ T ∪ (closure Φ r T).biUnion Clause.vars ∧ U.card ≤ T.card :=
    Submodule.sub_mem _ (term_mem ⟨Finset.subset_union_left, le_rfl⟩) (spanOf_mono (hR.normal T) fun _ h => ⟨h.1, h.2.1⟩)
  refine hR.eq_zero hΦ hc hd (few_closure hΦ hc (hd _ (card le_rfl))).of_half
    (coordinate_mul_mem v monomials fun U hU => ⟨card hU.2, ?_⟩) fun x hx => ?_
  · refine closure_subset hΦ hc (hd _ (card le_rfl)) (hd _ (card hU.2)) ?_
    rw [Finset.insert_union]
    exact Finset.insert_subset_insert v
      (hU.1.trans (Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ grows)))
  · rw [Pi.mul_apply, ideal_mono (hR.equal T) grows x hx, mul_zero]

end IsReduction

/-- **Alekhnovich and Razborov.** If any `s ≤ r` clauses have at least `c s` boundary variables, then there is no refutation
of degree at most `c r / 2 - 1`. -/
theorem not_derives_one (hΦ : Φ.BoundaryExpands r c) (hr : 1 ≤ r) (hd : (d : ℝ) + 1 ≤ c * r / 2) :
    ¬Derives K Φ d 1 := by
  have hc : 0 < c := lt_of_not_ge fun hc => by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ _)]
  have small (T : Finset V) (hT : T.card ≤ d + 1) : 2 * (T.card : ℝ) ≤ c * r := by
    have : (T.card : ℝ) ≤ d + 1 := by exact_mod_cast hT
    linarith
  obtain ⟨R, hR⟩ := exists_reduction K Φ r
  suffices ∀ f, Derives K Φ d f → R f = 0 from fun h => hR.one_ne_zero hΦ hc (this 1 h)
  intro f h
  induction h with
  | zero => exact map_zero R
  | clause hC degree => exact hR.clause hΦ hc small hr hC degree
  | combine a b _ _ hf hg => simp [hf, hg]
  | multiply v h _ ih => simpa [ih] using hR.multiply hΦ hc small v (mem_spanOf_of_degree h.degree)

/-- If any `s ≤ α n` clauses have at least `c s` boundary variables, then refutations need degree `Ω(n)`. -/
theorem linear_degree (K : Type) [Field K] {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Φ : CNF (Fin n), Φ.BoundaryExpands (α * n) c →
      ∀ d : ℕ, (d : ℝ) ≤ γ * n → ¬Derives K Φ d 1 := by
  obtain ⟨n₀, large⟩ := exists_nat_ge (max (1 / α) (4 / (c * α)))
  refine ⟨c * α / 4, by positivity, n₀, fun n hn Φ hΦ d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 (large.trans (Nat.cast_le.2 hn))
  rw [div_le_iff₀ (by positivity)] at h₁ h₂
  exact not_derives_one hΦ (by linarith) (by linarith)

end ProofSystems.PolynomialCalculus
