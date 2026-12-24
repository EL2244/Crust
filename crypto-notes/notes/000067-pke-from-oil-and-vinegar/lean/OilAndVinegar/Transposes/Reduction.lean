import OilAndVinegar.Transposes.Disguise

/-!
# A map without transposes (Section 6.3)

The forms hidden in two matrices `Z₀` and `Z₁` go into a second use of Φ, which makes its output a sum of products with
`Z₀` and `Z₁`. The factors of these products are then shifted by uniform masks. After that nothing depends on how the
`Z_w` were made.
-/

noncomputable section
namespace OilAndVinegar.Transposes
open Matrix

variable {F R C S₁ S T L : Type} [Field F] [Fintype R] [Fintype C] [Fintype S₁] [Fintype S]

/-- The matrices `(Γ_w, H)` of an input. -/
abbrev Margins (F S T : Type) : Type := (Bool → Matrix S T F) × Matrix T S F

/-- An input `(Z_w, Γ_w, H)` of the new map. -/
abbrev Blocks (F R C S T : Type) : Type := (Bool → Matrix R C F) × Margins F S T

/-- The secret factors `(μ_{wj}, ν_j)`. -/
abbrev Factors (F R C T : Type) : Type := (Bool → Fin 4 → Matrix T R F) × (Fin 4 → Matrix C T F)

/-- The new map. It transposes nothing. -/
def Ψ : Key F S T × Factors F R C T → Blocks F R C S T → Matrix T T F
  | ((A, B), (μ, ν)), (Z, Γ, H) => ∑ w, A w * Γ w + H * B + ∑ j, ∑ w, μ w j * Z w * ν j

/-! ## From a sample of Φ to a sample of Ψ -/

/-- The factors that Φ has, once its forms are written as `∑ j, α j * Z w * β j`. -/
def trueFactors (α : Fin 4 → Matrix S R F) (β : Fin 4 → Matrix C S F) : Key F S T → Factors F R C T
  | (A, B) => (fun w j => A w * α j, fun j => β j * B)

/-- What has to be added to `(Γ_w, H)` and to the output when the factors are shifted by masks. It needs no secret. -/
def correction (α : Fin 4 → Matrix S R F) (β : Fin 4 → Matrix C S F) :
    Factors F R C T → (Bool → Matrix R C F) → Margins F S T × Matrix T T F
  | (μ, ν), Z => ((fun w => -∑ j, α j * Z w * ν j, -∑ j, ∑ w, μ w j * Z w * β j), ∑ j, ∑ w, μ w j * Z w * ν j)

theorem Ψ_corrected {σ : F} {α : Fin 4 → Matrix S R F} {β : Fin 4 → Matrix C S F} {Z : Bool → Matrix R C F}
    {M : Bool → Matrix S S F} (hidden : ∀ w, ∑ j, α j * Z w * β j = bar σ (M w)) (κ : Key F S T) (masks : Factors F R C T)
    (margins : Margins F S T) :
    Ψ (κ, masks + trueFactors α β κ) (Z, margins + (correction α β masks Z).1) =
      Φ σ κ (M, margins) + (correction α β masks Z).2 := by
  obtain ⟨A, B⟩ := κ
  obtain ⟨μ, ν⟩ := masks
  obtain ⟨Γ, H⟩ := margins
  simp only [Ψ, Φ, ← hidden, correction, trueFactors, Prod.mk_add_mk, Pi.add_apply, Fintype.sum_bool, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_neg, Matrix.neg_mul, Finset.sum_add_distrib,
    Matrix.mul_assoc]
  abel

/-- The sample with the pair `Z` and the given other parts. -/
def attach (Z : Bool → Matrix R C F) (rest : Margins F S T × Matrix T T F) : Blocks F R C S T × Matrix T T F :=
  ((Z, rest.1), rest.2)

/-- The sample of Ψ with the pair `Z` and the given margins. -/
def complete (key : Key F S T × Factors F R C T) (Z : Bool → Matrix R C F) (margins : Margins F S T) :
    Blocks F R C S T × Matrix T T F :=
  ((Z, margins), Ψ key (Z, margins))

/-- **The reduction,** on one sample of Φ. It disguises the two matrices `M_w` under a key `κ₁` of its own, with coins
`ξ`, and corrects the rest of the sample for its masks. -/
def convert [DecidableEq S] (σ : F) : Key F S₁ S × Factors F (Rows S₁ S) (S₁ ⊕ S) T → Input F S T × Matrix T T F →
    (Bool → Input F S₁ S × Matrix S S₁ F) → Blocks F (Rows S₁ S) (S₁ ⊕ S) S T × Matrix T T F
  | (κ₁, masks), ((M, margins), Y), ξ =>
    let Z w := disguise σ κ₁ (M w) (ξ w)
    attach Z ((margins, Y) + correction (leftFactor σ κ₁) (rightFactor κ₁) masks Z)

/-! ## What the reduction makes of real and of uniform samples -/

variable [Fintype F] [Fintype T] [Finite L]

variable (S T L) in
/-- The paper's 𝒯: pairs from `pairs`, each completed to a sample of Ψ, under one fresh uniform key. -/
def completed (pairs : Law (Bool → Matrix R C F)) : Law (L → Blocks F R C S T × Matrix T T F) :=
  (unif (Key F S T × Factors F R C T)).bind fun key => (pairs.bind fun Z => (unif _).map (complete key Z)).iid L

variable (S T L) in
/-- Pairs from `pairs`, each with independent uniform matrices for the rest of a sample. -/
def padded (pairs : Law (Bool → Matrix R C F)) : Law (L → Blocks F R C S T × Matrix T T F) :=
  (pairs.bind fun Z => (unif (Margins F S T × Matrix T T F)).map (attach Z)).iid L

theorem completed_unif : completed S T L (unif (Bool → Matrix R C F)) = (unif _).bind fun key => samples L (Ψ key) := by
  simp only [samples_eq_iid, law_prod (Ξ := Bool → Matrix R C F)]
  rfl

theorem attach_uniform :
    ((unif (Bool → Matrix R C F)).bind fun Z => (unif (Margins F S T × Matrix T T F)).map (attach Z)) = unif _ :=
  (law_prod _).symm.trans (law_bijective (Equiv.prodAssoc ..).symm.bijective)

theorem ex_disguised_pair (σ : F) (κ₁ : Key F S₁ S) (ψ : _ → ℝ) :
    ((disguised σ κ₁).iid Bool).ex ψ = (unif (Bool → Matrix S S F)).ex fun M =>
      (unif (Bool → Input F S₁ S × Matrix S S₁ F)).ex fun ξ => ψ fun w => disguise σ κ₁ (M w) (ξ w) := by
  rw [disguised, ← iid_bind_each, unif_fun, unif_fun]
  rfl

variable [DecidableEq S] {σ : F}

theorem convert_real (hσ : σ * σ = 1) (κ₁ : Key F S₁ S) (masks : Factors F (Rows S₁ S) (S₁ ⊕ S) T) (κ : Key F S T) :
    ((law fun x => (x, Φ σ κ x)).bind fun sample => (unif _).map (convert σ (κ₁, masks) sample)) =
      ((disguised σ κ₁).iid Bool).bind fun Z =>
        (unif _).map (complete (κ, masks + trueFactors (leftFactor σ κ₁) (rightFactor κ₁) κ) Z) := by
  ext ψ
  simp only [Law.ex_bind, Law.ex_map, ex_law, ex_disguised_pair, ex_unif_pair (Ω := Margins F S T),
    Law.ex_comm (unif (Margins F S T))]
  refine Law.ex_congr _ fun M => Law.ex_congr _ fun ξ => Eq.symm ?_
  rw [← ex_unif_add (correction (leftFactor σ κ₁) (rightFactor κ₁) masks fun w => disguise σ κ₁ (M w) (ξ w)).1]
  simp only [complete, Ψ_corrected fun w => sum_disguise hσ κ₁ (M w) (ξ w)]
  rfl

theorem convert_uniform (κ₁ : Key F S₁ S) (masks : Factors F (Rows S₁ S) (S₁ ⊕ S) T) :
    ((unif _).bind fun sample => (unif _).map (convert σ (κ₁, masks) sample)) =
      ((disguised σ κ₁).iid Bool).bind fun Z => (unif _).map (attach Z) := by
  ext ψ
  simp only [Law.ex_bind, Law.ex_map, ex_disguised_pair]
  rw [← ex_unif_equiv (Equiv.prodAssoc ..).symm, ex_unif_pair]
  refine Law.ex_congr _ fun M => (Law.ex_comm ..).trans (Law.ex_congr _ fun ξ => Eq.symm ?_)
  rw [← ex_unif_add (correction (leftFactor σ κ₁) (rightFactor κ₁) masks fun w => disguise σ κ₁ (M w) (ξ w))]
  rfl

/-- On the decision problem the reduction outputs 𝒯 of disguised pairs, because the masks make the factors uniform. -/
theorem convert_all_real (hσ : σ * σ = 1) :
    ((unif (Key F S T)).bind fun κ => (unif (Key F S₁ S × _)).bind fun shared =>
        ((law fun x => (x, Φ σ κ x)).bind fun sample => (unif _).map (convert σ shared sample)).iid L) =
      (unif (Key F S₁ S)).bind fun κ₁ => completed S T L ((disguised σ κ₁).iid Bool) := by
  ext ψ
  simp only [completed, Law.ex_bind (unif _), ex_unif_pair (Ω := Factors F (Rows S₁ S) (S₁ ⊕ S) T), convert_real hσ]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun κ₁ => Law.ex_congr _ fun κ => Eq.symm ?_
  rw [← ex_unif_add (trueFactors (leftFactor σ κ₁) (rightFactor κ₁) κ)]

theorem convert_all_uniform :
    ((unif (Key F S₁ S × _)).bind fun shared =>
        ((unif _).bind fun sample => (unif _).map (convert σ shared sample)).iid L) =
      (unif (Key F S₁ S)).bind fun κ₁ => padded S T L ((disguised σ κ₁).iid Bool) := by
  rw [← unif_prod_unif, Law.prod_bind]
  simp only [convert_uniform, Law.bind_const, padded]

end OilAndVinegar.Transposes
