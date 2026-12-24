import Shared.Algebra.Groups.ReducedWords
import TwoRelators.Encoding.TwoLetters

/-!
# The group `G(Q) = ⟨t, ℓ ∣ (tⁿ)^ℓ = tⁿ⁺¹, W = 1⟩` (Proposition 5.1)

Here the long word has nothing in the middle. Its layers come off, so the commutation relations hold in `G(Q)`. Conversely,
`G(Q)` maps to every model. It therefore carries the word problem of `Q`, and contains a central extension of `Q × ℤ`.
-/

namespace TwoRelators

open Function Subgroup Complexity
open FreeGroup hiding map_mul map_inv map_one

variable {G H : Type} [Group G] [Group H] {k : ℕ} {R : List (Word k)} {w : Word k}

/-- The first relator of `G(Q)`, in the letters `t` and `ℓ`. -/
def shortRelator (k : ℕ) : Word 2 := toWord ((of 0 ^ expN k) ^ᶜ of 1 / of 0 ^ (expN k + 1))

/-- The second relator of `G(Q)`. -/
def longRelator (R : List (Word k)) : Word 2 := toWord (encodedWord R 1 (of 0) (of 1))

/-- The group `G(Q)`. -/
abbrev TwoRelatorGroup (R : List (Word k)) : Type := Presented [shortRelator k, longRelator R]

/-- The letters `Aᵢ` and `Bᵢ`, as words in `t = x 0` and `ℓ = x 1`. -/
def lettersAt (k : ℕ) (x : Fin 2 → G) : Letters k G := twoLetters k (x 0 ^ᶜ x 1) (x 0)

theorem lettersAt_comp (φ : G →* H) (x : Fin 2 → G) : (lettersAt k (φ ∘ x)).f = φ ∘ (lettersAt k x).f := by
  rw [← Letters.map_f, lettersAt, lettersAt, ← twoLetters_map, map_conj]
  rfl

namespace TwoRelatorGroup

/-- The elements `f₁, …, f_d` of `G(Q)`. -/
def f (R : List (Word k)) : Fin (k + 3) → TwoRelatorGroup R := (lettersAt k PresentedGroup.of).f

theorem relators_iff (x : Fin 2 → G) : (∀ r ∈ [shortRelator k, longRelator R], evalWord x r = 1) ↔
    BaumslagSolitar (expN k) (x 0) (x 1) ∧ encodedWord R 1 (x 0) (x 1) = 1 := by
  simp only [List.forall_mem_cons, shortRelator, longRelator, ← lift_mk_eq_evalWord, mk_toWord]
  simp [map_encodedWord, BaumslagSolitar, div_eq_one]

/-- The commutation relations hold in `G(Q)`, because `W = 1` commutes with `ℓ`. -/
theorem satisfy (R : List (Word k)) : (lettersAt k (G := TwoRelatorGroup R) PresentedGroup.of).Satisfy R := by
  obtain ⟨bs, long⟩ := (relators_iff (G := TwoRelatorGroup R) PresentedGroup.of).1 fun _ => Presented.relator
  exact bs.satisfy (one_mem _) (by rw [long]; exact .one_left _)

/-- If `w ≠ 1` in `Q`, then `G(Q)` maps to a model, in which `Q'` embeds and `V_w ≠ 1`. -/
theorem exists_hom (hw : w ∉ wordProblem R) :
    ∃ (E : Type) (_ : Group E) (φ : TwoRelatorGroup R →* E), EmbedsProduct R (φ ∘ f R) ∧ testWord w (φ ∘ f R) ≠ 1 := by
  obtain ⟨E, _, t, ℓ, bs, model, -⟩ := exists_model_baumslagSolitar hw
  have holds := (relators_iff (R := R) ![t, ℓ]).2 ⟨bs, model.satisfy.encodedWord_eq 1⟩
  refine ⟨E, _, Presented.toGroup holds, ?_⟩
  rw [f, ← lettersAt_comp, show Presented.toGroup holds ∘ PresentedGroup.of = _ from funext (Presented.toGroup_of holds)]
  exact ⟨model.embeds, fun h => model.infinite (middleWord_eq_one h ▸ .one)⟩

/-- **Proposition 5.1.** `V_w = 1` in `G(Q)` if and only if `w = 1` in `Q`. -/
theorem testWord_eq_one_iff : testWord w (f R) = 1 ↔ w ∈ wordProblem R := by
  refine ⟨fun h => by_contra fun hw => ?_, (satisfy R).testWord_eq_one⟩
  obtain ⟨E, _, φ, -, detects⟩ := exists_hom hw
  exact detects (by rw [testWord_comp, h, map_one])

/-- **Proposition 5.1, second sentence.** If `Q` is nontrivial, the subgroup `⟨f₁, …, f_{d-2}⟩` of `G(Q)` maps onto `Q × ℤ`,
by `fᵢ ↦ fᵢ`, with central kernel. -/
theorem central_extension (R : List (Word k)) [Nontrivial (Presented R)] :
    ∃ π : closure (.range (generators (f R))) →* Product R,
      (∀ i, π ⟨generators (f R) i, subset_closure ⟨i, rfl⟩⟩ = productGenerators R i) ∧ Surjective π ∧ π.ker ≤ center _ := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ wordProblem R :=
    ((PresentedGroup.mk_surjective _).comp mk_surjective).exists.1 (exists_ne (1 : Presented R))
  obtain ⟨E, _, φ, ⟨ι, hι, same⟩, -⟩ := exists_hom hw
  let value := (lift (generators (f R))).codRestrict (closure (.range (generators (f R)))) fun y =>
    range_lift_eq_closure.le ⟨y, rfl⟩
  have onto : Surjective value := fun g => (range_lift_eq_closure.ge g.2).imp fun _ => Subtype.ext
  -- A word that is trivial in `G(Q)` is trivial in the model, and so in `Q'`.
  have kernel : value.ker ≤ (lift (productGenerators R)).ker := fun y (hy : value y = 1) => hι <| calc
    _ = lift (ι ∘ productGenerators R) y := map_lift ι y
    _ = φ (value y) := same ▸ (map_lift φ y).symm
    _ = ι 1 := by simp [hy]
  let π := value.liftOfSurjective onto ⟨_, kernel⟩
  have hπ (y) : π (value y) = lift (productGenerators R) y := value.liftOfRightInverse_comp_apply ..
  refine ⟨π, fun i => ?_, fun q => ?_, onto.forall.2 fun y hy => mem_center_iff.2 fun g => Subtype.ext ?_⟩
  · rw [← lift_apply_of (f := productGenerators R), ← hπ]
    exact congrArg π (Subtype.ext lift_apply_of.symm)
  · obtain ⟨y, rfl⟩ := productGenerators_generate q
    exact ⟨value y, hπ y⟩
  · have central := (satisfy R).central_of_trivial ((hπ y).symm.trans hy)
    exact commute_of_mem_closure (Set.forall_mem_range.2 fun i => (central _).symm) g.2

end TwoRelatorGroup

/-- `V_w`, as a word in `t` and `ℓ`. -/
def translatedWord (w : Word k) : Word 2 := (testWord w (lettersAt k of).f).toWord

/-- The word problem of `Q` is part of the word problem of `G(Q)`. -/
theorem translatedWord_mem : translatedWord w ∈ wordProblem [shortRelator k, longRelator R] ↔ w ∈ wordProblem R := by
  rw [← TwoRelatorGroup.testWord_eq_one_iff (R := R), wordProblem, Set.mem_ofPred_eq, translatedWord, mk_toWord,
    ← testWord_comp, ← lettersAt_comp]
  rfl

end TwoRelators
