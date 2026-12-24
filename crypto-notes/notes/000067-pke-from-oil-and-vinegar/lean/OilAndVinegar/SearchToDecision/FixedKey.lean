import OilAndVinegar.SearchToDecision.Identities
import OilAndVinegar.SearchToDecision.LiftedForms

/-!
# Samples with a fixed key (Section 6.2)

A public key lists inputs and outputs of the secret map. A lifted form vanishes on the columns of `(U; I)`, so its lower
right block is a function of `U` and of its other blocks, and those blocks are uniform. We take the inputs from the
uniform blocks and the outputs from the lower right one. The key is made of columns of `U`, and any one column can be
placed in row `i` of `A₁`.
-/

noncomputable section
namespace OilAndVinegar.Search
open Matrix Submodule

variable {F : Type} [Field F] {n o K t k : ℕ} (type : FormType) (π : Matrix (Fin o) (Fin n) F)
  {U : Matrix (Fin n) (Fin o) F}

/-! ## One sample from two lifts

The sample uses `2 t` distinct columns of `U`. The paper's `z_j` is `place (.inl j)` and its `z'_l` is `place (.inr l)`.
Row `i` of the output comes from the second lift and all other rows from the first, so that row `i` has `Γ₁` to
itself. -/

section OneSample
variable (σ : F) (i : Fin t) (place : Fin t ⊕ Fin t → Fin o)

/-- The input: the upper left blocks of the two lifts, and parts of their off-diagonal blocks. -/
def inputOf (Λ : Bool → Lifted F n o) : Input F (Fin n) (Fin t) :=
  (fun w => of fun a b => Λ w (.inl a) (.inl b),
    fun w => of fun a l => bar σ (Λ w) (.inl a) (.inr (place (.inr l))),
    of fun j a => bar σ (Λ (j = i)) (.inr (place (.inl j))) (.inl a))

/-- The output: a part of the lower right blocks. -/
def outputOf (Λ : Bool → Lifted F n o) : Matrix (Fin t) (Fin t) F :=
  of fun j l => -bar σ (Λ (j = i)) (.inr (place (.inl j))) (.inr (place (.inr l)))

/-- The key, which is made of columns of `U`. -/
def keyOf (U : Matrix (Fin n) (Fin o) F) : Key F (Fin n) (Fin t) :=
  (fun w => of fun j a => if decide (j = i) = w then U a (place (.inl j)) else 0, of fun a l => U a (place (.inr l)))

/-- If the lifts vanish on `(U; I)`, then the output is correct. -/
theorem outputOf_eq {Λ : Bool → Lifted F n o} (vanish : ∀ w, VanishesOnGraph σ U (Λ w)) :
    outputOf σ i place Λ = Φ σ (keyOf i place U) (inputOf σ i place Λ) := by
  ext j l
  have upper_left (w : Bool) (a b : Fin n) :
      bar σ (of fun a b => Λ w (.inl a) (.inl b)) a b = bar σ (Λ w) (.inl a) (.inl b) := rfl
  -- Entry `(j, l)` of the claim is entry `(z_j, z'_l)` of the hypothesis, for the lift that serves row `j`.
  have entry := Matrix.ext_iff.2 (vanish (j = i)) (place (.inl j)) (place (.inr l))
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, fromRows_apply_inl, fromRows_apply_inr,
    Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.zero_apply] at entry
  simp only [outputOf, Φ, keyOf, inputOf, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, of_apply, upper_left]
  rw [Fintype.sum_eq_single (decide (j = i)) fun w other => by simp [other.symm]]
  simp only [ite_true, add_mul, Finset.sum_add_distrib] at entry ⊢
  linear_combination -entry

theorem inputOf_add (Λ Λ' : Bool → Lifted F n o) :
    inputOf σ i place (Λ + Λ') = inputOf σ i place Λ + inputOf σ i place Λ' := by
  ext <;> simp [inputOf, bar_add]

/-- Every input comes from two matrices that vanish on `(U; I)`, since the lower right block can make up for the
others. -/
theorem exists_inputOf_eq (sign : σ * σ = 1) (distinct : Function.Injective place) (U : Matrix (Fin n) (Fin o) F)
    (x : Input F (Fin n) (Fin t)) :
    ∃ Λ : Bool → Lifted F n o, (∀ w, VanishesOnGraph σ U (Λ w)) ∧ inputOf σ i place Λ = x := by
  obtain ⟨L, Γ, H⟩ := x
  let P (w : Bool) : Matrix (Fin n) (Fin o) F :=
    of fun a => Function.extend place (Sum.elim (fun j => σ * H j a) (Γ w a)) 0
  refine ⟨fun w => fromBlocks (L w) (P w) 0 (-(Uᵀ * L w * U + Uᵀ * P w)), fun w => ?_, ?_⟩
  · simp only [VanishesOnGraph, ← bar_conj]
    simp [transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  · ext <;> simp [inputOf, bar, P, distinct.extend_apply, ← mul_assoc, sign]

end OneSample

/-! ## A list of samples from the forms -/

/-- The solver's advice: which parts of the forms go where. -/
structure Layout (o K t k : ℕ) where
  /-- The row `i` in which the distinguisher tells correct from random. -/
  row : Fin t
  /-- Each sample has two forms of its own. -/
  form : Fin k × Bool → Fin K
  /-- The columns of `U` that make up the key while column `z` is sought. -/
  place : Fin o → Fin t ⊕ Fin t → Fin o
  form_injective : Function.Injective form
  place_injective : ∀ z, Function.Injective (place z)
  place_row : ∀ z, place z (.inl row) = z

/-- With enough columns and forms there is a layout for any row. -/
theorem exists_layout (columns : 2 * t ≤ o) (forms : 2 * k ≤ K) (i : Fin t) :
    ∃ layout : Layout o K t k, layout.row = i := by
  obtain ⟨form⟩ : Nonempty (Fin k × Bool ↪ Fin K) := Function.Embedding.nonempty_of_card_le (by simpa [mul_comm k])
  obtain ⟨place⟩ : Nonempty (Fin t ⊕ Fin t ↪ Fin o) := Function.Embedding.nonempty_of_card_le (by simpa [← two_mul])
  exact ⟨⟨i, form, fun z => Equiv.swap (place (.inl i)) z ∘ place, form.injective,
    fun z => (Equiv.injective _).comp place.injective, fun z => Equiv.swap_apply_left ..⟩, rfl⟩

variable (layout : Layout o K t k) (z : Fin o)

/-- The samples that are used to find column `z` of `U`. The coins `r` serve to lift the forms. -/
def samplesOfForms (M : Fin K → Matrix (Fin n) (Fin n) F) (r : Fin K → Lifted F n o) : Samples F n t k := fun u =>
  let Λ (w : Bool) := liftForm type π (M (layout.form (u, w))) (r (layout.form (u, w)))
  (inputOf type.sign layout.row (layout.place z) Λ, outputOf type.sign layout.row (layout.place z) Λ)

variable {type π} [Fintype F]

/-- The inputs are uniform, since they depend additively on the forms and the coins and every list of inputs occurs. -/
theorem law_inputs_eq_unif (inverse : π * U = 1) :
    (law fun (p : vanishingForms type K (span F (Set.range U.col)) × (Fin K → Lifted F n o)) u =>
      (samplesOfForms type π layout z p.1 p.2 u).1) = unif (Inputs F n t k) := by
  refine law_eq_unif_of_additive (fun p p' => funext fun u => ?_) fun d => ?_
  · simp only [samplesOfForms, Pi.add_apply, ← inputOf_add]
    exact congrArg _ (funext fun w => by simp [liftForm_add])
  choose Λ vanish gives using fun u =>
    exists_inputOf_eq type.sign layout.row (layout.place z) type.sign_mul_self (layout.place_injective z) U (d u)
  -- The forms that no sample uses may be zero.
  let lifts : Fin K → Lifted F n o := Function.extend layout.form (fun p => Λ p.1 p.2) 0
  have all_vanish (j : Fin K) : VanishesOnGraph type.sign U (lifts j) := by
    by_cases used : ∃ p, layout.form p = j
    · obtain ⟨p, rfl⟩ := used
      simpa only [lifts, layout.form_injective.extend_apply] using vanish p.1 p.2
    · simp [lifts, Function.extend_apply' _ _ _ used, VanishesOnGraph]
  refine ⟨(⟨fun j => pullBack type π (lifts j), fun j =>
    ⟨isForm_bar type _, (vanishesOn_pullBack_iff type inverse _).2 (all_vanish j)⟩⟩, lifts), funext fun u => ?_⟩
  simpa only [samplesOfForms, liftForm_pullBack, lifts, layout.form_injective.extend_apply] using gives u

/-- The outputs are correct, whatever the coins are. -/
theorem samplesOfForms_eq_labeled (allowed : type.AllowedOver F) (inverse : π * U = 1)
    {M : Fin K → Matrix (Fin n) (Fin n) F} (vanish : M ∈ vanishingForms type K (span F (Set.range U.col)))
    (r : Fin K → Lifted F n o) :
    samplesOfForms type π layout z M r =
      labeled type.sign (keyOf layout.row (layout.place z) U) fun u => (samplesOfForms type π layout z M r u).1 := by
  have lifts_vanish (j : Fin K) : VanishesOnGraph type.sign U (liftForm type π (M j) (r j)) := by
    rw [← vanishesOn_pullBack_iff type inverse, pullBack_liftForm π allowed (vanish j).1]
    exact (vanish j).2
  funext u
  simp only [samplesOfForms, labeled]
  rw [outputOf_eq type.sign layout.row (layout.place z) fun w => lifts_vanish (layout.form (u, w))]

/-- **Forms that vanish on the columns of `U` give uniform inputs with their outputs, under a key made from `U`.** -/
theorem law_samplesOfForms (allowed : type.AllowedOver F) (inverse : π * U = 1) :
    ((unifIn (vanishingForms type K (span F (Set.range U.col)))).bind fun M => law (samplesOfForms type π layout z M)) =
      law (labeled type.sign (keyOf layout.row (layout.place z) U)) := by
  rw [← law_comp (law_inputs_eq_unif (type := type) layout z inverse), law_prod, unifIn_eq_law, law_bind]
  exact Law.bind_congr _ fun M => law_congr (samplesOfForms_eq_labeled layout z allowed inverse M.2)

end OilAndVinegar.Search
