import CircuitBounds.Algebraic.Characters
import CircuitBounds.Algebraic.Monomials
/-!
# Bluffing with linear equations

This is the argument of Grigoriev and Schoenebeck (Steps 3 and 4 in the proof of Proposition 13.5). The variables of `Φ` are
functions of a vector `x`, and each clause follows from one linear equation in `x`. The equations need not have a common
solution, but a functional `E` behaves like the average over the solutions on all the linear forms that two monomials of the
refutation can see. This fools sum-of-squares and polynomial calculus.
-/
noncomputable section
namespace CircuitBounds.Algebraic
open ProofSystems
variable {V F K ι : Type} [Field F] [Fintype F] [Field K] [Fintype ι]

structure LinearBluff (ψ : AddChar F K) (ι : Type) [Fintype ι] (Φ : CNF V) (𝓜 : Finset (Monomial V)) where
  separates : Separates ψ
  assignment : (ι → F) → V → Bool
  /-- The linear forms that a monomial depends on. -/
  reads : Monomial V → Submodule F (ι → F)
  depends : ∀ m ∈ 𝓜, ∀ x x', (∀ u ∈ reads m, u ⬝ᵥ x = u ⬝ᵥ x') → (m.Holds (assignment x) ↔ m.Holds (assignment x'))
  /-- The forms that two monomials can see. -/
  forms : Set (ι → F)
  zero_mem : 0 ∈ forms
  add_mem : ∀ m ∈ 𝓜, ∀ m' ∈ 𝓜, ∀ u ∈ reads m, ∀ u' ∈ reads m', u + u' ∈ forms
  E : ((ι → F) → K) →ₗ[K] K
  one : E 1 = 1
  /-- A form whose character has a nonzero average behaves like a constant. -/
  mul : ∀ u ∈ forms, ∀ v ∈ forms, ∀ v' ∈ forms, E (χ ψ (v - v')) ≠ 0 →
    E (χ ψ (u - v')) = E (χ ψ (u - v)) * E (χ ψ (v - v'))
  /-- A monomial that contradicts a clause also contradicts an equation `⟨a, x⟩ = t` that `E` takes for true. -/
  clause : ∀ m ∈ 𝓜, m.Contradicts Φ → ∃ a ∈ reads m, ∃ t,
    (∀ c, E (χ ψ (c • a)) = ψ (c * t)) ∧ ∀ x, a ⬝ᵥ x = t → ¬m.Holds (assignment x)

namespace LinearBluff
variable {ψ : AddChar F K} {Φ : CNF V} {𝓜 : Finset (Monomial V)} (B : LinearBluff ψ ι Φ 𝓜) {m : Monomial V}

/-! ## Polynomials as functions of the vector -/

/-- The map `P ↦ P*` of the paper. -/
def star : ((V → Bool) → K) →ₗ[K] (ι → F) → K := LinearMap.funLeft K K B.assignment

/-- The forms that one monomial can see. -/
def seen : Set (ι → F) := {u | ∃ m ∈ 𝓜, u ∈ B.reads m}

theorem seen_subset : B.seen ⊆ B.forms :=
  fun u ⟨m, mem, hu⟩ => add_zero u ▸ B.add_mem m mem m mem u hu 0 (Submodule.zero_mem _)

theorem star_monomial (mem : m ∈ 𝓜) : B.star (m.value K) ∈ fourierSpan ψ (B.reads m) :=
  B.separates.mem_fourierSpan fun x x' same => by
    classical
    exact if_congr (B.depends m mem x x' same) rfl rfl

theorem star_combination {P} (h : P ∈ combinations K 𝓜) : B.star P ∈ fourierSpan ψ B.seen := by
  refine (Submodule.span_le (p := (fourierSpan ψ B.seen).comap B.star)).2 ?_ h
  rintro _ ⟨m, mem, rfl⟩
  exact fourierSpan_mono (fun u hu => ⟨m, mem, hu⟩) (B.star_monomial mem)

/-! ## The functions that look like zero -/

/-- The functions that `E` cannot tell from 0, even with the help of a character. -/
def null : Submodule K ((ι → F) → K) where
  carrier := {P | ∀ v ∈ B.forms, B.E (P * χ ψ (-v)) = 0}
  zero_mem' := by simp
  add_mem' hP hQ v hv := by rw [add_mul, map_add, hP v hv, hQ v hv, add_zero]
  smul_mem' c P hP v hv := by rw [smul_mul_assoc, map_smul, hP v hv, smul_zero]

/-- **Equation (13.3).** The monomial of a clause looks like zero. Multiplying it by the indicator of its equation gives 0,
but `E` does not notice the factor. -/
theorem clause_null (mem : m ∈ 𝓜) (contradicts : m.Contradicts Φ) : B.star (m.value K) ∈ B.null := by
  classical
  obtain ⟨a, ha, t, believed, vanishes⟩ := B.clause m mem contradicts
  intro v hv
  have inverse (c : F) : ψ (-(c * t)) * ψ (c * t) = 1 := ψ.map_neg_mul_self _
  have unnoticed (c : F) :
      B.E (B.star (m.value K) * (χ ψ (c • a) * χ ψ (-v))) = B.E (B.star (m.value K) * χ ψ (-v)) * ψ (c * t) := by
    refine eq_of_eq_on_characters B.E (B.star_monomial mem) fun u hu => ?_
    have hu' : u + c • a ∈ B.forms := B.add_mem m mem m mem u hu _ (Submodule.smul_mem _ c ha)
    replace hu : u ∈ B.forms := B.seen_subset ⟨m, mem, hu⟩
    rw [χ_mul, χ_mul, χ_mul, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
    by_cases zero : B.E (χ ψ (u - v)) = 0
    · by_contra ne
      rw [zero, zero_mul] at ne
      have := B.mul u hu _ hu' v hv ne
      rw [zero, show u - (u + c • a) = (-c) • a by simp, believed, neg_mul] at this
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one (inverse c)) ne this.symm
    · rw [B.mul _ hu' u hu v hv zero, add_sub_cancel_left, believed, mul_comm]
  have product : B.star (m.value K) * ((∑ c, ψ (-(c * t)) • χ ψ (c • a)) * χ ψ (-v)) = 0 := funext fun x => by
    rw [B.separates.sum_χ]
    by_cases e : a ⬝ᵥ x = t
    · exact mul_eq_zero_of_left (ite_eq_right (vanishes x e)) _
    · simp [e]
  have := congrArg B.E product
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, unnoticed] at this
  simpa [mul_left_comm (ψ _), inverse, B.separates.card_ne_zero] using this

/-- **Step 4.** A polynomial of the refutation that looks like zero still does so when it is multiplied by a character that
one monomial can see. -/
theorem shift_null {P} (small : P ∈ fourierSpan ψ B.seen) (isNull : P ∈ B.null) {t} (ht : t ∈ B.seen) :
    χ ψ t * P ∈ B.null := by
  intro v hv
  obtain ⟨m, mem, ht⟩ := ht
  have sum {u} : u ∈ B.seen → u + t ∈ B.forms := fun ⟨m', mem', hu⟩ => B.add_mem m' mem' m mem u hu t ht
  have merge (u) : χ ψ u * (χ ψ t * χ ψ (-v)) = χ ψ (u + t - v) := by rw [χ_mul, χ_mul, ← add_assoc, sub_eq_add_neg]
  rw [mul_comm _ P, mul_assoc]
  by_cases h : ∃ u₀ ∈ B.seen, B.E (χ ψ (u₀ + t - v)) ≠ 0
  · obtain ⟨u₀, seen, ne⟩ := h
    rw [eq_of_eq_on_characters B.E (G' := χ ψ (-u₀)) (c := B.E (χ ψ (u₀ + t - v))) small fun u hu => by
      rw [merge, B.mul _ (sum hu) _ (sum seen) v hv ne, add_sub_add_right_eq_sub, χ_mul, ← sub_eq_add_neg]]
    rw [isNull u₀ (B.seen_subset seen), zero_mul]
  · rw [eq_of_eq_on_characters B.E (G' := 0) (c := 0) small fun u hu => by
      rw [merge, mul_zero]; exact not_not.1 fun ne => h ⟨u, hu, ne⟩]
    exact mul_zero _

/-- **The bluff fools polynomial calculus.** -/
theorem pseudoIdeal : PseudoIdeal Φ 𝓜 (B.null.comap B.star) where
  proper isNull := by
    have : B.E (1 * χ ψ (-0)) = 0 := isNull 0 B.zero_mem
    simp [B.one] at this
  clause _ := B.clause_null
  multiply m mem P small isNull := by
    change B.star (m.value K) * B.star P ∈ B.null
    exact fourierSpan_induction (B.star_monomial mem)
      (fun t ht => B.shift_null (B.star_combination small) isNull ⟨m, mem, ht⟩)
      (by simp) (fun _ _ h h' => by rw [add_mul]; exact Submodule.add_mem _ h h')
      fun c _ h => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

/-! ## Squares -/

/-- Modulo 2, the relation `E χ(u - v) ≠ 0` is an equivalence on the forms. Representatives of its classes write the matrix
`E χ(u - v)` as a Gram matrix. -/
theorem exists_gram (even : ∀ u : ι → F, -u = u) : ∃ reps : Finset (ι → F), ∀ u ∈ B.forms, ∀ v ∈ B.forms,
    B.E (χ ψ (u - v)) = ∑ t ∈ reps, B.E (χ ψ (u - t)) * B.E (χ ψ (v - t)) := by
  classical
  let Linked (u t : ι → F) := t ∈ B.forms ∧ B.E (χ ψ (u - t)) ≠ 0
  have flip (u v : ι → F) : u - v = v - u := by rw [← neg_sub, even]
  have trans {u v t} (hu : u ∈ B.forms) (h : Linked u v) (h' : Linked v t) : Linked u t :=
    ⟨h'.1, B.mul u hu v h.1 t h'.1 h'.2 ▸ mul_ne_zero h.2 h'.2⟩
  let rep (u) := Classical.epsilon (Linked u)
  have linked {u} (hu : u ∈ B.forms) : Linked u (rep u) := Classical.epsilon_spec (p := Linked u) ⟨u, hu, by simp [B.one]⟩
  have same {u v} (hu : u ∈ B.forms) (h : Linked u v) : rep u = rep v :=
    congrArg Classical.epsilon (funext fun t => propext ⟨trans h.1 ⟨hu, flip u v ▸ h.2⟩, trans hu h⟩)
  refine ⟨(Finset.univ.filter (· ∈ B.forms)).image rep, fun u hu v hv => ?_⟩
  rw [Finset.sum_eq_single_of_mem (rep v) (Finset.mem_image_of_mem _ (by simpa using hv))]
  · rw [flip v]
    exact B.mul u hu _ (linked hv).1 v hv (flip v _ ▸ (linked hv).2)
  · refine Finset.forall_mem_image.2 fun t ht other => mul_eq_zero_of_right _ (not_not.1 fun ne => other ?_)
    replace ht : t ∈ B.forms := by simpa using ht
    exact (same ht (linked ht)).trans (same hv ⟨(linked ht).1, ne⟩).symm

/-- **Step 3.** The average of a square is a sum of squares. -/
theorem exists_sum_of_squares (even : ∀ u : ι → F, -u = u) {P} (hP : P ∈ fourierSpan ψ B.forms) :
    ∃ reps : Finset (ι → F), B.E (P * P) = ∑ t ∈ reps, B.E (P * χ ψ t) * B.E (P * χ ψ t) := by
  obtain ⟨reps, gram⟩ := B.exists_gram even
  simp only [sub_eq_add_neg, even, ← χ_mul] at gram
  suffices h : ∀ Q ∈ fourierSpan ψ B.forms, B.E (Q * P) = ∑ t ∈ reps, B.E (Q * χ ψ t) * B.E (P * χ ψ t) from ⟨reps, h P hP⟩
  refine fun Q hQ => fourierSpan_induction hQ (fun u hu => ?_) (by simp)
    (fun _ _ h h' => by simp only [add_mul, map_add, h, h', Finset.sum_add_distrib])
    fun c _ h => by simp only [smul_mul_assoc, map_smul, h, Finset.smul_sum]
  exact fourierSpan_induction hP (gram u hu) (by simp)
    (fun _ _ h h' => by simp only [add_mul, mul_add, map_add, h, h', Finset.sum_add_distrib])
    fun c _ h => by simp only [smul_mul_assoc, mul_smul_comm, map_smul, h, Finset.smul_sum]

/-- **A bluff modulo 2 fools sum-of-squares.** -/
theorem pseudoExpectation {ψ : AddChar (ZMod 2) ℝ} (B : LinearBluff ψ ι Φ 𝓜) : PseudoExpectation Φ 𝓜 (B.E ∘ₗ B.star) := by
  have even (u : ι → ZMod 2) : -u = u := ZModModule.neg_eq_self u
  refine ⟨B.one, fun Q small => ?_, fun m mem contradicts P small => ?_⟩
  · obtain ⟨reps, e⟩ := B.exists_sum_of_squares even (fourierSpan_mono B.seen_subset (B.star_combination small))
    exact (Finset.sum_nonneg fun t _ => mul_self_nonneg _).trans e.ge
  · refine (eq_of_eq_on_characters B.E (G := B.star (m.value ℝ)) (G' := 0) (c := 0) (B.star_combination small)
      fun u hu => ?_).trans (mul_zero _)
    rw [mul_zero, mul_comm, ← even u]
    exact B.clause_null mem contradicts u (B.seen_subset hu)

end LinearBluff
end CircuitBounds.Algebraic
