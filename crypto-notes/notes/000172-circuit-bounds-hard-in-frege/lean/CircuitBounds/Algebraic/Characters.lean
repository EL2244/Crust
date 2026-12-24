import Shared.Probability.Fourier.CharacterSums
/-!
# Functions of a few linear forms

The vectors are over a finite field `F`, and the functions take values in a field `K` of another characteristic. A function
that depends only on the linear forms in a subspace is a combination of the characters of that subspace.
-/
noncomputable section
namespace CircuitBounds.Algebraic
variable {F K ι : Type} [Field F] [Field K] [Fintype ι] (ψ : AddChar F K)

/-- The character `x ↦ ψ ⟨u, x⟩`, as a function. -/
def χ (u : ι → F) : (ι → F) → K := ψ.dot u

@[simp] theorem χ_zero : χ ψ (0 : ι → F) = 1 := funext fun x => by simp [χ]

theorem χ_mul (u v : ι → F) : χ ψ u * χ ψ v = χ ψ (u + v) :=
  funext fun x => by simp [χ, add_dotProduct, AddChar.map_add_eq_mul]

/-- The span of the characters `χ u` with `u ∈ S`. -/
def fourierSpan (S : Set (ι → F)) : Submodule K ((ι → F) → K) := Submodule.span K (χ ψ '' S)

variable {ψ} {S T : Set (ι → F)} {P Q : (ι → F) → K}

theorem χ_mem {u : ι → F} (h : u ∈ S) : χ ψ u ∈ fourierSpan ψ S := Submodule.subset_span ⟨u, h, rfl⟩

theorem fourierSpan_mono (sub : S ⊆ T) (h : P ∈ fourierSpan ψ S) : P ∈ fourierSpan ψ T :=
  Submodule.span_mono (Set.image_mono sub) h

@[elab_as_elim]
theorem fourierSpan_induction {motive : ((ι → F) → K) → Prop} (h : P ∈ fourierSpan ψ S) (character : ∀ u ∈ S, motive (χ ψ u))
    (zero : motive 0) (add : ∀ P Q, motive P → motive Q → motive (P + Q)) (smul : ∀ (c : K) P, motive P → motive (c • P)) :
    motive P := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨u, hu, rfl⟩ := h; exact character u hu
  | zero => exact zero
  | add _ _ _ _ hP hQ => exact add _ _ hP hQ
  | smul c _ _ hP => exact smul c _ hP

/-- A linear identity needs to be checked only on the characters. -/
theorem eq_of_eq_on_characters (E : ((ι → F) → K) →ₗ[K] K) {G G' : (ι → F) → K} {c : K} (h : P ∈ fourierSpan ψ S)
    (same : ∀ u ∈ S, E (χ ψ u * G) = E (χ ψ u * G') * c) : E (P * G) = E (P * G') * c :=
  fourierSpan_induction h same (by simp) (fun P Q hP hQ => by simp only [add_mul, map_add, hP, hQ])
    fun a P hP => by simp only [smul_mul_assoc, map_smul, hP]

theorem mul_mem_fourierSpan {L : Submodule F (ι → F)} (hP : P ∈ fourierSpan ψ L) (hQ : Q ∈ fourierSpan ψ L) :
    P * Q ∈ fourierSpan ψ L := by
  have product := Submodule.mul_mem_mul hP hQ
  rw [fourierSpan, Submodule.span_mul_span] at product
  refine Submodule.span_mono ?_ product
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨u + v, L.add_mem hu hv, (χ_mul ψ u v).symm⟩

variable [Fintype F]

variable (ψ) in
/-- What Fourier analysis needs: the character is not trivial, and one can average over `F` in `K`. -/
structure Separates : Prop where
  ne_one : ψ ≠ 1
  card_ne_zero : (Fintype.card F : K) ≠ 0

namespace Separates

theorem isPrimitive (h : Separates ψ) : ψ.IsPrimitive := .of_ne_one h.ne_one

/-- The indicator of a linear equation, as a sum of characters. -/
theorem sum_χ [DecidableEq F] (h : Separates ψ) (u : ι → F) (t : F) :
    ∑ c, ψ (-(c * t)) • χ ψ (c • u) = fun x => if u ⬝ᵥ x = t then (Fintype.card F : K) else 0 := by
  funext x
  have term (c : F) : (ψ (-(c * t)) • χ ψ (c • u)) x = ψ (c * (u ⬝ᵥ x - t)) := by
    simp [χ, ← AddChar.map_add_eq_mul, mul_sub, neg_add_eq_sub]
  simp only [Finset.sum_apply, term, AddChar.sum_mulShift _ h.isPrimitive, sub_eq_zero, Nat.cast_ite, Nat.cast_zero]

theorem equation_mem [DecidableEq F] (h : Separates ψ) {L : Submodule F (ι → F)} {u : ι → F} (mem : u ∈ L) (t : F) :
    (fun x => if u ⬝ᵥ x = t then (1 : K) else 0) ∈ fourierSpan ψ (L : Set (ι → F)) := by
  have average : (fun x => if u ⬝ᵥ x = t then (1 : K) else 0) =
      (Fintype.card F : K)⁻¹ • ∑ c, ψ (-(c * t)) • χ ψ (c • u) := by
    rw [h.sum_χ]
    exact funext fun x => by simp [h.card_ne_zero]
  rw [average]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (χ_mem (L.smul_mem c mem)))

/-- A function of the forms in `L` is a combination of the characters of `L`. Go through the values of the forms. -/
theorem mem_fourierSpan (h : Separates ψ) {L : Submodule F (ι → F)}
    (depends : ∀ x x', (∀ u ∈ L, u ⬝ᵥ x = u ⬝ᵥ x') → P x = P x') : P ∈ fourierSpan ψ L := by
  classical
  have : Fintype L := Fintype.ofFinite L
  let values (x : ι → F) (u : L) := u.val ⬝ᵥ x
  have system (t : L → F) : (fun x => if values x = t then (1 : K) else 0) ∈ fourierSpan ψ (L : Set (ι → F)) := by
    have product : (fun x => if values x = t then (1 : K) else 0) = ∏ u : L, fun x => if u.val ⬝ᵥ x = t u then 1 else 0 :=
      funext fun x => by simp [Finset.prod_apply, Finset.prod_boole, funext_iff, values]
    rw [product]
    refine Finset.prod_induction _ (· ∈ fourierSpan ψ (L : Set (ι → F))) (fun _ _ => mul_mem_fourierSpan) ?_ fun u _ => ?_
    · simpa using χ_mem (ψ := ψ) (S := (L : Set (ι → F))) L.zero_mem
    · exact h.equation_mem u.2 (t u)
  obtain ⟨φ, factors⟩ : ∃ φ : (L → F) → K, P = φ ∘ values :=
    (Function.factorsThrough_iff P).1 fun x x' same => depends x x' fun u mem => congrFun same ⟨u, mem⟩
  have expand : P = ∑ t : L → F, φ t • fun x => if values x = t then (1 : K) else 0 :=
    funext fun x => by simp [Finset.sum_apply, factors]
  rw [expand]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (system t)

/-- Different vectors have different characters, and these are independent by Dedekind's lemma. -/
theorem linearIndependent_χ (h : Separates ψ) : LinearIndependent K (χ (ι := ι) ψ) := by
  classical
  have distinct : Function.Injective (ψ.dot : (ι → F) → _) := fun u v e => funext fun i =>
    AddChar.to_mulShift_inj_of_isPrimitive h.isPrimitive (by ext c; simpa using congr($e (Pi.single i c)))
  exact (linearIndependent_monoidHom (Multiplicative (ι → F)) K).comp _ (AddChar.toMonoidHomEquiv.injective.comp distinct)

/-- So a linear functional can take any values on them. -/
theorem exists_functional (h : Separates ψ) (e : (ι → F) → K) : ∃ E : ((ι → F) → K) →ₗ[K] K, ∀ u, E (χ ψ u) = e u := by
  obtain ⟨coefficients, inverse⟩ := (Finsupp.linearCombination K (χ (ι := ι) ψ)).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.1 h.linearIndependent_χ)
  refine ⟨Finsupp.linearCombination K e ∘ₗ coefficients, fun u => ?_⟩
  simpa using congr(Finsupp.linearCombination K e ($inverse (.single u 1)))

end Separates

/-! ## Such characters exist -/

/-- Modulo 2, the character `c ↦ (-1) ^ c` has real values. -/
theorem exists_separates_real : ∃ ψ : AddChar (ZMod 2) ℝ, Separates ψ :=
  ⟨.zmodChar 2 neg_one_sq, AddChar.ne_one_iff.2 ⟨1, by norm_num [AddChar.zmodChar_apply, ZMod.val_one]⟩, by simp⟩

/-- Modulo any prime other than the characteristic, there is a character with values in a cyclotomic extension. -/
theorem exists_separates_extension (p : ℕ) [Fact p.Prime] (char : (p : K) ≠ 0) :
    ∃ (K' : Type) (_ : Field K') (_ : K →+* K') (ψ : AddChar (ZMod p) K'), Separates ψ := by
  obtain ⟨k, ψ, primitive⟩ : AddChar.PrimitiveAddChar (ZMod p) K := AddChar.primitiveZModChar ⟨p, NeZero.pos p⟩ K char
  refine ⟨CyclotomicField k K, inferInstance, algebraMap _ _, ψ, by simpa using primitive one_ne_zero, ?_⟩
  simpa using (map_ne_zero (algebraMap K (CyclotomicField k K))).2 char

end CircuitBounds.Algebraic
