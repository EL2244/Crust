import OneHardCode.MoreChecks.Masks

/-!
# The list of the embedding looks uniform

A short uniform instance `E` is stretched to `P * E` by a secret tall matrix `P`. To hide `P`, each block gets a fresh syndrome
of the tall structured matrix `Z`. The blocks of `Z` must then join the list, so that the error can cancel these syndromes, and
each of them is hidden under a mask. This file shows that the list looks uniform once the structured syndromes are, even if a few
of these syndromes and of the errors of the masks are fixed.
-/

noncomputable section
namespace OneHardCode.Embedding
open Complexity Matrix Fintype Function

variable {M R J G Y K B₁ B₂ B₃ Q : Type} [Fintype M] [Fintype R] [Fintype J] [Fintype G] [Fintype Y] [Fintype K]
  [Fintype B₁] [Fintype B₂] [Fintype B₃] [Fintype Q] {δ : ℝ}

/-- The three parts of the list: the matrices of the masks, the masked blocks of `Z`, and the masked blocks of `P * E`. -/
abbrev Parts (M G K Y B₁ B₂ B₃ : Type) : Type := (G → K → Matrix M B₃ F2) × (G → Matrix M B₂ F2) × (Y → Matrix M B₁ F2)

/-- The coins of the list: the secret matrix `P`, the matrices `T` of the masks, and the coefficients `Q` of their noise. -/
abbrev Coins (M R G K B₂ B₃ : Type) : Type := Matrix M R F2 × (G → K → Matrix M B₃ F2) × (G → Matrix R B₂ F2)

variable (π : Law (Matrix M R F2)) (name : G → J) (Z : J → Matrix M B₂ F2)

/-- The list, for the structured syndromes `V` and the errors `S` of the masks. -/
def list (V : Y → Matrix M B₁ F2) (S : G → K → Matrix B₃ B₂ F2) (c : Coins M R G K B₂ B₃) (E : Y → Matrix R B₁ F2) :
    Parts M G K Y B₁ B₂ B₃ :=
  (c.2.1, fun g => c.1 * c.2.2 g + dot (c.2.1 g) (S g) + Z (name g), fun y => V y + c.1 * E y)

/-- The list for uniform `E`, with more columns from the span of `P` in place of a syndrome. -/
def experiment (Q : Type) [Fintype Q] (V : Y → Matrix M B₁ F2) (S : G → K → Matrix B₃ B₂ F2) :
    Law (Parts M G K Y B₁ B₂ B₃ × Matrix M Q F2) :=
  (π.prod (unif ((G → K → Matrix M B₃ F2) × (G → Matrix R B₂ F2)))).bind fun c =>
    law fun x : (Y → Matrix R B₁ F2) × Matrix R Q F2 => (list name Z V S c x.1, c.1 * x.2)

variable {π} {ν : Law (K → Matrix B₃ B₂ F2)} [DecidableEq G] [DecidableEq Y]
  (few : Finset G) (few' : Finset Y) (V₀ : Y → Matrix M B₁ F2) (S₀ : G → K → Matrix B₃ B₂ F2)

/-- The experiment with the errors `S₀` on `few` and the syndromes `V₀` on `few'`, and with `U` in place of the other syndromes.
The coins `c` are `(P, T, S)`. -/
def hybrid (c : Matrix M R F2 × (G → K → Matrix M B₃ F2) × (G → K → Matrix B₃ B₂ F2))
    (U : Y → Matrix M B₁ F2) (x : (G → Matrix R B₂ F2) × (Y → Matrix R B₁ F2) × Matrix R Q F2) :
    Parts M G K Y B₁ B₂ B₃ × Matrix M Q F2 :=
  ((c.2.1, fun g => c.1 * x.1 g + dot (c.2.1 g) (if g ∈ few then S₀ g else c.2.2 g) + Z (name g),
    fun y => (if y ∈ few' then V₀ y else U y) + c.1 * x.2.1 y), c.1 * x.2.2)

/-- Deals the columns of `X` to the blocks in `few` and `few'`, and to the syndrome. -/
def deal {R Q : Type} (X : Matrix R ((few × B₂) ⊕ (few' × B₁) ⊕ Q) F2) (L : G → Matrix R B₂ F2) (U : Y → Matrix R B₁ F2) :
    (G → Matrix R B₂ F2) × (Y → Matrix R B₁ F2) × Matrix R Q F2 :=
  (fill few (X.submatrix id .inl, L), fill few' (X.submatrix id (.inr ∘ .inl), U), X.submatrix id (.inr ∘ .inr))

theorem deal_onto (y : (G → Matrix R B₂ F2) × (Y → Matrix R B₁ F2) × Matrix R Q F2) : ∃ X, deal few few' X y.1 y.2.1 = y :=
  ⟨.of fun r => Sum.elim (fun x => y.1 x.1 r x.2) (Sum.elim (fun x => y.2.1 x.1 r x.2) (y.2.2 r)),
    Prod.ext (funext fun _ => dite_eq_right_iff.2 fun _ => rfl)
      (Prod.ext (funext fun _ => dite_eq_right_iff.2 fun _ => rfl) rfl)⟩

/-- In the hybrid, all that is left of `P` is a few columns from its span, and the masks. -/
theorem hybrid_near (masks : TallMasks G π ν (few.card * card B₂ + (few'.card * card B₁ + card Q)) δ) :
    ((π.prod ((unif (G → K → Matrix M B₃ F2)).prod (ν.iid G))).bind fun c =>
      law fun x : (Y → Matrix M B₁ F2) × (G → Matrix R B₂ F2) × (Y → Matrix R B₁ F2) × Matrix R Q F2 =>
        hybrid name Z few few' V₀ S₀ c x.1 x.2) ∼[δ] unif _ := by
  let A := (few × B₂) ⊕ (few' × B₁) ⊕ Q
  let known (T : G → K → Matrix M B₃ F2) (g : G) := (if g ∈ few then dot (T g) (S₀ g) else 0) + Z (name g)
  let known' (y : Y) := if y ∈ few' then V₀ y else 0
  let post (T) (x : (G → Matrix M B₂ F2) × (Y → Matrix M B₁ F2) × Matrix M Q F2) := ((T, x.1 + known T, x.2.1 + known'), x.2.2)
  refine (Near.onto (Near.congr (masks A (by simp [A])) rfl (by reorder)) (fun x U => post x.1 (deal few few' x.2.1 x.2.2 U))
    (fun y => (deal_onto few few' (y.1.2.1 - known y.1.1, y.1.2.2 - known', y.2)).elim fun X e =>
      ⟨(y.1.1, X, _), _, (congrArg _ e).trans (by simp only [post, sub_add_cancel])⟩)
    (by simp only [post, deal, known]; affine [fill_add, add_dot])).congr
    (each% (π.prod ((unif (G → K → Matrix M B₃ F2)).prod (ν.iid G))) fun c _ => ?_) rfl
  -- Both sides are images of the same uniform coins.
  have left := law_onto (f := fun x : (Matrix R A F2 × (G → Matrix R B₂ F2)) × (Y → Matrix M B₁ F2) × (Y → Matrix R B₁ F2) =>
    (x.1, fun y => x.2.1 y + c.1 * x.2.2 y)) fun y => ⟨(y.1, y.2, 0), by simp⟩
  have right := law_onto (f := fun x : (Matrix R A F2 × (G → Matrix R B₂ F2)) × (Y → Matrix M B₁ F2) × (Y → Matrix R B₁ F2) =>
    (x.2.1, deal few few' x.1.1 x.1.2 x.2.2))
    (fun y => (deal_onto few few' y.2).elim fun X e => ⟨((X, _), y.1, _), Prod.ext rfl e⟩)
    (by simp only [deal]; affine [fill_add])
  refine (law_prod fun x : (Matrix R A F2 × (G → Matrix R B₂ F2)) × (Y → Matrix M B₁ F2) =>
    post c.2.1 (deal few few' (c.1 * x.1.1) (fun g => c.1 * x.1.2 g + dot (c.2.1 g) (c.2.2 g)) x.2)).symm.trans
    ((law_comp left _).symm.trans (Eq.trans (law_congr fun x => ?_) (law_comp right _)))
  refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun g => ?_) (funext fun y => ?_))) rfl <;>
    simp only [post, deal, hybrid, known, known', fill, Pi.add_apply] <;> split_ifs
  exacts [(add_assoc _ _ _).symm, by rw [zero_add], add_comm _ _, add_zero _]

/-- **The list looks uniform,** even if a few of the syndromes and of the errors are fixed. -/
theorem experiment_near (masks : TallMasks G π ν (few.card * card B₂ + (few'.card * card B₁ + card Q)) δ) :
    ((ν.iid G).bind fun S => (unif (Y → Matrix M B₁ F2)).bind fun U => experiment π name Z Q
      (fun y => if y ∈ few' then V₀ y else U y) fun g => if g ∈ few then S₀ g else S g) ∼[δ] unif _ :=
  (hybrid_near name Z few few' V₀ S₀ masks).congr (by unfold experiment; reorder) rfl

end OneHardCode.Embedding
