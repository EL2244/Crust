import SearchToDecision.Solvers.Basic
import SearchToDecision.Codes.ExtraColumns
import SearchToDecision.Circuits.RowReduction

/-!
# Guessing a few columns, and passing to subcodes (Section 2.2)

Guess where the secret sends a few columns and with which scalars, and undo the guess. If it was right, the secret now fixes those
columns. Then it takes each subcode that is defined by equations on them to the subcode with the same equations.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

variable {F G U V ρ ι : Type} [Field F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

/-! ## Guessing -/

/-- The table of a permutation that fixes the guessed columns. -/
def padTable [DecidableEq G] (b : ι → ι → Bool) : G ⊕ ι → G ⊕ ι → Bool
  | .inl e, .inl e' => e' = e
  | .inr i, .inr j => b i j
  | .inl _, .inr _ | .inr _, .inl _ => false

omit [Fintype ι] in
theorem padTable_table [DecidableEq G] (g : MonomialMap F ι) : padTable (table g.perm) = table (g.pad G).perm := by
  ext (i | i) (j | j) <;> simp [padTable, table, MonomialMap.pad]

/-- It suffices to find the permutation of a secret that fixes the columns `G`. The guess is right with probability
`(qn)^(-|G|)`. -/
theorem Machine.finds_of_guess [Fintype F] [Bits F] [Fintype G] [DecidableEq G] [Nonempty ι] {M : Machine F} [M.Fits ρ]
    [M.Fits (G ⊕ ι)] {κ : Matrix ρ (G ⊕ ι) F × Matrix ρ (G ⊕ ι) F → Law (ι → ι → Bool)} {s p μ : ℝ} (hκ : M.Samples κ s)
    (Good : Matrix ρ G F → Matrix ρ ι F → Prop) (share : μ ≤ 𝔼 P, ℙ[Z, Good P Z])
    (works : ∀ P Z, Good P Z → ∀ (g : MonomialMap F ι) (S S' : Matrix ρ ρ F), IsUnit S → IsUnit S' →
      p ≤ (κ (S * fromCols P Z, S' * fromCols P (Z * g.matrix))).pr (· = table g.perm)) :
    M.Finds ρ (G ⊕ ι) (s + 1) (p / (card F * (card G + card ι)) ^ card G) μ := by
  -- A guess describes a monomial map on `G`, and `undo` is some monomial map with that description.
  let describe (h : MonomialMap F (G ⊕ ι)) (e : G) : (G ⊕ ι) × F := (h.perm (.inl e), h.scalar (.inl e))
  obtain ⟨undo, described⟩ : ∃ undo, ∀ h, describe (undo (describe h)) = describe h :=
    ⟨Function.invFun describe, fun h => Function.invFun_eq ⟨h, rfl⟩⟩
  let trial (h : MonomialMap F (G ⊕ ι)) (x : Matrix ρ (G ⊕ ι) F × Matrix ρ (G ⊕ ι) F) :=
    (κ (x.1, x.2 * h.matrix)).map fun b i j => padTable b i (h.perm.symm j)
  have cost (h : MonomialMap F (G ⊕ ι)) : M.Samples (trial h) (s + 1) := by
    have input : M.Computes (fun x : Matrix ρ (G ⊕ ι) F × Matrix ρ (G ⊕ ι) F => x) 0 := .id
    refine ((hκ.comp (input.fst.pair (input.snd.mul (.const h.matrix)))).map (t := 0)
      (fun _ b i j => padTable b i (h.perm.symm j)) (.wiring (.pi fun i => .pi fun j => ?_))).mono (by simp)
    rcases i with e | i <;> rcases h.perm.symm j with e' | j
    exacts [.const (decide (e' = e)), .const false, .const false, by dsimp only [padTable]; fun_prop]
  refine ⟨_, Samples.mix (unif _) fun guess => cost (undo guess), share.trans ?_⟩
  refine le_trans (Law.ex_mono _ fun P => ?_) (mean_fromCols _).ge
  refine Law.pr_mono _ (E' := fun Z => WorksOn _ _ (fromCols P Z)) fun Z good g S S' hS hS' => ?_
  obtain ⟨g', fixed⟩ : ∃ g' : MonomialMap F ι, g * undo (describe g⁻¹) = g'.pad G := MonomialMap.exists_eq_pad fun e => by
    obtain ⟨column, scalar⟩ := Prod.ext_iff.1 (congrFun (described g⁻¹) e)
    replace column : (undo (describe g⁻¹)).perm (.inl e) = g⁻¹.perm (.inl e) := column
    replace scalar : (undo (describe g⁻¹)).scalar (.inl e) = g⁻¹.scalar (.inl e) := Units.ext scalar
    simp [column, scalar]
  have right : p ≤ (trial (undo (describe g⁻¹)) (S * fromCols P Z, S' * fromCols P Z * g.matrix)).pr (· = table g.perm) := by
    rw [Law.pr_map, MonomialMap.mul_matrix_mul, fixed, Matrix.mul_assoc S' _ (g'.pad G).matrix, g'.fromCols_mul_pad]
    refine (works P Z good g' S S' hS hS').trans (Law.pr_mono _ ?_)
    rintro _ rfl
    ext i j
    simp [padTable_table, ← fixed, table]
  rw [Law.pr_bind]
  refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.pr_nonneg ..) (describe g⁻¹))
  rw [mass_unif, Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, one_div_mul_eq_div, Nat.mul_comm]
  push_cast
  gcongr

/-! ## Subcodes -/

variable [Fintype U] [Fintype V] [DecidableEq V] (Δ : Matrix U V F)

/-- The equations `x₂ = x₁ Δ` on the two blocks of guessed columns, as columns on which the words of the subcode vanish. -/
def subcodeEquations (W : Matrix (V ⊕ ρ) ((U ⊕ V) ⊕ ι) F) : Matrix (V ⊕ ρ) V F := W.toCols₁.toCols₂ - W.toCols₁.toCols₁ * Δ

/-- A generator matrix of the subcode, without the guessed columns. -/
def subcode (W : Matrix (V ⊕ ρ) ((U ⊕ V) ⊕ ι) F) : Matrix ρ ι F := (reducer (subcodeEquations Δ W) * W.toCols₂).toRows₂

variable {P₁ : Matrix (V ⊕ ρ) U F} {P₂ : Matrix (V ⊕ ρ) V F}

omit [DecidableEq ρ] [Fintype ι] [DecidableEq ι] [DecidableEq V] in
theorem subcodeEquations_mul (S : Matrix (V ⊕ ρ) (V ⊕ ρ) F) (Z : Matrix (V ⊕ ρ) ι F) :
    subcodeEquations Δ (S * fromCols (fromCols P₁ P₂) Z) = S * (P₂ - P₁ * Δ) := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc]
  rfl

/-- **One instance becomes many.** If the secret `g` fixes the guessed columns, then the two subcodes for `Δ` are a new instance
`(Y, Y g)` with the same secret. -/
theorem subcode_instance (full : (P₂ - P₁ * Δ).rank = card V) (Z : Matrix (V ⊕ ρ) ι F) (g : MonomialMap F ι)
    {S S' : Matrix (V ⊕ ρ) (V ⊕ ρ) F} (hS : IsUnit S) (hS' : IsUnit S') :
    ∃ (Y : Matrix ρ ι F) (R : Matrix ρ ρ F), IsUnit R ∧ (∀ φ, RowInvariant φ → shortened φ (P₂ - P₁ * Δ) Z = φ Y) ∧
      subcode Δ (S * fromCols (fromCols P₁ P₂) Z) = Y ∧
      subcode Δ (S' * fromCols (fromCols P₁ P₂) (Z * g.matrix)) = R * Y * g.matrix := by
  classical
  have value {φ : Matrix ρ ι F → ℝ} (hφ : RowInvariant φ) {S : Matrix (V ⊕ ρ) (V ⊕ ρ) F} (hS : IsUnit S)
      (Z : Matrix (V ⊕ ρ) ι F) : shortened φ (P₂ - P₁ * Δ) Z = φ (subcode Δ (S * fromCols (fromCols P₁ P₂) Z)) := by
    rw [← shortened_unit_mul hφ hS, shortened_eq hφ (rowReduces_reducer (P := S * (P₂ - P₁ * Δ))
      ((rank_unit_mul hS.unit _).trans full)), subcode, subcodeEquations_mul]
    rfl
  obtain ⟨Y, first⟩ : ∃ Y, subcode Δ (S * fromCols (fromCols P₁ P₂) Z) = Y := ⟨_, rfl⟩
  -- Apply this to the indicator of the generator matrices of `Y g`.
  let φ (Y' : Matrix ρ ι F) : ℝ := if ∃ R : (Matrix ρ ρ F)ˣ, Y' = R.val * (Y * g.matrix) then 1 else 0
  have hφ : RowInvariant φ := by
    rintro _ Y' ⟨T, rfl⟩
    refine if_congr ⟨fun ⟨R, same⟩ => ⟨T⁻¹ * R, ?_⟩, fun ⟨R, same⟩ => ⟨T * R, ?_⟩⟩ rfl rfl
    · rw [Units.val_mul, Matrix.mul_assoc, ← same, ← Matrix.mul_assoc, T.inv_mul, Matrix.one_mul]
    · rw [Units.val_mul, Matrix.mul_assoc, ← same]
  have second : φ (subcode Δ (S' * fromCols (fromCols P₁ P₂) (Z * g.matrix))) = 1 := by
    rw [← value hφ hS', shortened_mul, value (fun T Y' hT => by simp only [Matrix.mul_assoc, hφ T _ hT]) hS, first]
    exact ite_eq_left ⟨1, (Matrix.one_mul _).symm⟩
  obtain ⟨R, same⟩ := of_not_not fun none => zero_ne_one ((ite_eq_right none).symm.trans second)
  exact ⟨Y, R, R.isUnit, fun ψ hψ => first ▸ value hψ hS Z, first, same.trans (Matrix.mul_assoc ..).symm⟩

namespace Machine.Computes
variable [Fintype F] [Bits F] {M : Machine F} [M.Fits (V ⊕ ρ)] [fits : M.Fits ((U ⊕ V) ⊕ ι)]

omit [DecidableEq ρ] [DecidableEq ι] [DecidableEq V] in
protected theorem subcodeEquations : M.Computes (subcodeEquations Δ : Matrix (V ⊕ ρ) ((U ⊕ V) ⊕ ι) F → _) 1 :=
  have : M.Fits U := fits.of_le (by simp only [Fintype.card_sum]; omega)
  have : M.Fits V := fits.of_le (by simp only [Fintype.card_sum]; omega)
  have input : M.Poly (fun W : Matrix (V ⊕ ρ) ((U ⊕ V) ⊕ ι) F => W) 0 := .id
  ((input.submatrix _root_.id (.inl ∘ .inr)).sub ((input.submatrix _root_.id (.inl ∘ .inl)).mul (.const Δ))).computes

omit [DecidableEq ι] in
protected theorem subcode : M.Computes (subcode Δ : Matrix (V ⊕ ρ) ((U ⊕ V) ⊕ ι) F → _) 4 :=
  have : M.Fits ι := fits.of_le (by simp)
  have input : M.Computes (fun W : Matrix (V ⊕ ρ) ((U ⊕ V) ⊕ ι) F => W) 0 := .id
  ((Computes.subcodeEquations Δ).reducer.mul input.toCols₂).toRows₂.mono (by norm_num)

end Machine.Computes

end SearchToDecision
