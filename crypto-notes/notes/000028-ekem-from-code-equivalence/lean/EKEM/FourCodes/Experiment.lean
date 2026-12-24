import EKEM.Background.Frames
import EKEM.FourCodes.Square

/-! # From an instance and a guess to four codes (Sections 12.1 and 12.2)

The two codes of the instance are extended to self-dual codes `Z` and `Z'` once and for all. An experiment applies one
isometry to the fixed coordinates of both and removes `2 D` of them. It spends five more on the guess and the pads, and
scrambles two copies of each of the resulting codes. It never rejects: where the paper's experiment would, this one
produces four subspaces that are of no use. -/

noncomputable section
namespace EKEM
open Module

namespace Problem

/-- The number of fixed coordinates of an instance. Its mask acts on `n + 1` positions. -/
irreducible_def ℓ : ℕ := 3293
/-- The dimension of its codes. -/
irreducible_def k : ℕ := 6361
/-- Half the number of fixed coordinates that are removed in resampling. -/
irreducible_def D : ℕ := 44

end Problem
open Problem

/-! ## Extending a code -/

/-- The coordinates on which the two extended codes differ: the positions and the added block. -/
abbrev Moving : Type := (Fin (n + 1) → F) × Block

/-- A word of an extended code. -/
abbrev Long : Type := Moving × (Fin ℓ → F)

/-- A word of the instance, with zeros on the added block. -/
def toLong : (Fin (n + 1 + ℓ) → F) →ₗ[F] Long :=
  ((LinearMap.funLeft F F (Fin.castAdd ℓ)).prod 0).prod (LinearMap.funLeft F F (Fin.natAdd (n + 1)))

/-- `Z` is a self-dual code that gives `Y` when it is shortened at the added block. -/
def IsExtension (Y : Code (n + 1 + ℓ)) (Z : Submodule F Long) : Prop := Z.SelfDual ∧ Z.comap toLong = Y

/-! ## Resampling -/

/-- The fixed coordinates that are left after resampling: a block and five more. -/
abbrev Kept : Type := Block × (Fin 5 → F)

abbrev Short : Type := Moving × Kept

theorem exists_fixedFrame : ∃ j : Kept × (Fin D → F) →ₗ[F] Fin ℓ → F, IsFrame j := by
  obtain ⟨e, inj, dot⟩ := exists_isometric (ι := (Fin w ⊕ Fin w) ⊕ Fin 5 ⊕ Fin D ⊕ Fin D) (ι' := Fin ℓ)
    (by simp only [Fintype.card_sum, Fintype.card_fin, w_def, D_def, ℓ_def, le_refl])
  let spell : Kept × (Fin D → F) →ₗ[F] (Fin w ⊕ Fin w) ⊕ Fin 5 ⊕ Fin D ⊕ Fin D → F :=
    { toFun := fun ((y, s), u) => Sum.elim (Sum.elim (y.1 + (19 : F) • y.2) ((6 : F) • (y.1 - (19 : F) • y.2)))
        (Sum.elim s (Sum.elim u ((6 : F) • u)))
      map_add' _ _ := by funext i; rcases i with (i | i) | i | i | i <;> simp <;> ring
      map_smul' _ _ := by funext i; rcases i with (i | i) | i | i | i <;> simp <;> ring }
  refine ⟨e ∘ₗ spell, fun p q => (dot _ _).trans ?_,
    fun u zero => funext fun i => congrFun (inj (zero.trans e.map_zero.symm)) (.inr (.inr (.inl i))), ?_⟩
  · simp only [spell, LinearMap.coe_mk, AddHom.coe_mk, sumElim_dotProduct_sumElim, add_dotProduct, dotProduct_add,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [form_prod, form_block, form_pi, blockDot]
    linear_combination (p.1.1.1 ⬝ᵥ q.1.1.1 + 361 * p.1.1.2 ⬝ᵥ q.1.1.2 - 18 * p.1.1.1 ⬝ᵥ q.1.1.2 -
      18 * p.1.1.2 ⬝ᵥ q.1.1.1 + p.2 ⬝ᵥ q.2) * (by decide : (37 : F) = 0)
  · simp only [finrank_prod, finrank_fin_fun, w_def, D_def, ℓ_def]

/-- A way to split the fixed coordinates into those that are kept and `D` hyperbolic planes. -/
def fixedFrame : Kept × (Fin D → F) →ₗ[F] Fin ℓ → F := exists_fixedFrame.choose

theorem isFrame_fixedFrame : IsFrame fixedFrame := exists_fixedFrame.choose_spec

/-- Apply `γ` to the fixed coordinates, and remove `2 D` of them. -/
def resample (γ : Isometries (Fin ℓ → F)) (Z : Submodule F Long) : Submodule F Short :=
  red (widen Moving fixedFrame) (QuadraticSpace.Orthogonal.prod (1 : Isometries Moving) γ • Z)

/-! ## Trying a guess -/

/-- The guess `(i, j, ζ)` says that position `i` goes to position `j`, and is negated if `ζ`. -/
abbrev Guess : Type := Fin (n + 1) × Fin (n + 1) × Bool

/-- A mask that takes position 0 to position `j`, with the sign `ζ`. -/
def pointer (j : Fin (n + 1)) (ζ : Bool) : Mask (n + 1) := ⟨.swap 0 j, fun _ => ζ⟩

/-- The word `c + ρ y + s₁ f₁ + s₂ f₂` for `s = (ρ, s₁, s₂)`, where `y = e₀σ + α`. The added block is the second block
of `c` if `ν = 0`, and the first if `ν = 1`. -/
def guessFrame (ν : Fin 2) (σ : Mask (n + 1)) : Word × (Fin 3 → F) →ₗ[F] Short :=
  (σ.isometry.linear.prodMap .id).prodMap .id ∘ₗ
    { toFun := fun (c, s) => ((Fin.cons (s 0) (positions c), if ν = 0 then block₂ c else block₁ c),
        if ν = 0 then block₁ c else block₂ c, ![6 * s 0, s 1, 6 * s 1, s 2, 6 * s 2])
      map_add' _ _ := Prod.ext (Prod.ext (funext (Fin.cases rfl fun _ => rfl)) (by dsimp; split_ifs <;> rfl))
        (Prod.ext (by dsimp; split_ifs <;> rfl) (funext fun i => by fin_cases i <;> simp [mul_add]))
      map_smul' _ _ := Prod.ext (Prod.ext (funext (Fin.cases rfl fun _ => rfl)) (by dsimp; split_ifs <;> rfl))
        (Prod.ext (by dsimp; split_ifs <;> rfl) (funext fun i => by fin_cases i <;> simp [mul_left_comm])) }

/-- A code with the three functionals `ρ`, `s₁` and `s₂`. -/
abbrev Triple : Type := Submodule F (Word × (Fin 3 → F))

/-- Take a combination of the three functionals as the pad. -/
def combine (v : Fin 3 → F) (X : Triple) : Padded := X.map (LinearMap.id.prodMap (form v))

/-- Whether `Cⁱʲ` is made from the first code of the instance. -/
def fromFirst (ν : Fin 2) (i j : Bool) : Bool := if ν = 0 then j else i

/-- The pad of `Cⁱʲ`, which is `s₂`, `s₁ + ρ` or `s₁`. -/
def padOf (ν β : Fin 2) (i j : Bool) : Fin 3 → F :=
  if ν = 1 ∧ j then ![0, 0, 1] else if β = 1 ∧ fromFirst ν i j then ![1, 1, 0] else ![0, 1, 0]

/-- The table of item 3, for the codes `C_L` and `C_R`. -/
def arrange (ν β : Fin 2) (left right : Triple) : Square := fun i j =>
  combine (padOf ν β i j) (if fromFirst ν i j then left else right)

/-- The random choices of an experiment, which are uniform. -/
abbrev ExperimentCoins : Type := Isometries (Fin ℓ → F) × Scrambler

/-- The four codes of experiment `(ν + 1, β)` of the paper. -/
def experiment (ν β : Fin 2) (guess : Guess) (coins : ExperimentCoins) (Z Z' : Submodule F Long) : Square :=
  scramble coins.2 <| arrange ν β ((resample coins.1 Z).comap (guessFrame ν (pointer guess.1 false)))
    ((resample coins.1 Z').comap (guessFrame ν (pointer guess.2.1 guess.2.2)))

/-- The table of Lemma 12.4: the rate of acceptance at a correct, an opposite or a wrong guess for the mask `μ`. -/
def rate (p : Fin 3 → ℝ) (u w : Fin 2 → ℝ) (ν β : Fin 2) (μ : Mask (n + 1)) (guess : Guess) : ℝ :=
  if μ.perm guess.1 = guess.2.1 then
    if μ.negates guess.1 = guess.2.2 then p ⟨ν + β, by omega⟩ else u ν
  else if β = 0 then u ν else w ν

end EKEM
