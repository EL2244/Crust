import RigidMatrices.Claims.Products
import RigidMatrices.Claims.FieldArithmetic
import RigidMatrices.Halving.System

/-!
# The laws of a setting can be checked

Every law has polynomially many instances, and each instance is an equation between short sums. The proofs only spell
out the definitions, down to the coefficients of the series and the entries of the matrices, and read off the cost.

Throughout, there are `O(log N)` places, and the large field and the list of functions have polynomial size.
-/

noncomputable section

-- Arrays with five indices are too deep for the default limit.
set_option synthInstance.maxSize 1000

namespace RigidMatrices.Claims

open Finset PowerSeries RankCode

variable {K : Type} [Field K] [Fintype K] {σ : CurveShape} {M : ℕ} {G : Grid}

/-! ## Series, lists of functions and codes as data -/

section
variable {N n : ℕ} {L : Type} [Field L] [Data L]

instance : Data (Series K n) := .comap fun f k => coeff k f

instance : Data (FunctionList K M n L) := .comap fun J =>
  (⟨J.count, J.level, J.series, J.value⟩ : Σ m, (Fin m → Fin (M + 1)) × (Fin m → Series K n) × (Fin m → L))

instance : Data (Jets K σ M n L) := .comap fun J => (J.list, J.unit, J.mix)

instance : Data (Code G N L) := .comap fun c => (c.ω, c.γ, c.parity, c.condenser)

end

variable {Γ : Type} [Context Γ] {N n size k : Γ → ℕ} {F : ∀ γ, NumberedField (size γ)}

@[checkable] theorem coeff_accessible {J : ∀ γ, FunctionList K M (n γ) (Element (F γ))} {i : ∀ γ, Fin (J γ).count}
    (hJ : PolyAccessible J) (hi : PolyAccessible i) (hk : PolyAccessible k) :
    PolyAccessible fun γ => coeff (k γ) ((J γ).series (i γ)) :=
  have series : PolyAccessible fun γ => (J γ).series (i γ) := by checkable
  Reads.app (fun γ k => coeff k ((J γ).series (i γ))) k (series.of_read fun _ => rfl) hk

@[checkable] theorem series_guessable (hn : PolyAccessible n) : Guessable .poly fun γ => Series K (n γ) :=
  Guessable.comap (S := fun γ => Series K (n γ)) (fun _ f k => coeff k f)
    (fun _ a => ⟨mk a, funext fun k => coeff_mk k a⟩) (by checkable)

/-! ## Jets -/

attribute [checkable] coeff_ofJet

section
variable {J : ∀ γ, FunctionList K M (n γ) (Element (F γ))} {j : Γ → ℕ} {μ : ℕ} {f : ∀ γ, Series K (n γ)}
  {y : ∀ γ, Element (F γ)} (hn : PolyAccessible n) (hJ : PolyAccessible J) (hj : PolyAccessible j)
  (hf : ∀ k, PolyAccessible fun γ => coeff k (f γ)) (hy : PolyAccessible y)
include hn hJ hj hf hy

/-- To show that a series is a jet, guess the function. -/
@[checkable] theorem isJet_inNP (few : PolySize n) : InNP fun γ => (J γ).IsJet (j γ) μ (f γ) (y γ) := by
  checkable [Checks.forall_finite]

/-- To show that it is not, run through the list. -/
@[checkable] theorem not_isJet_inNP (short : PolySize fun γ => (J γ).count) :
    InNP fun γ => ¬(J γ).IsJet (j γ) μ (f γ) (y γ) := by
  obtain ⟨x, hx, same⟩ : ∃ x : ∀ γ, Fin μ → _, PolyAccessible x ∧ ∀ γ, Agree μ (ofJet (x γ)) (f γ) :=
    ⟨fun γ k => coeff k (f γ), .of_forall fun k => hf k, fun γ => agree_ofJet (f γ) le_rfl⟩
  have agree (γ g) : Agree μ g (f γ) ↔ Agree μ g (ofJet (x γ)) := forall₂_congr fun k lt => by rw [same γ k lt]
  simp only [FunctionList.IsJet, agree]
  checkable

end

@[checkable] theorem represents_inNP {J : ∀ γ, Jets K σ M (n γ) (Element (F γ))} {j μ : ℕ}
    {H : ∀ γ, Fin M → Square (N γ) (Fin (n γ) → K)} {y : ∀ γ, Square (N γ) (Element (F γ))} (hn : PolyAccessible n)
    (few : PolySize n) (hN : PolyAccessible N) (order : PolySize N) (hJ : PolyAccessible J)
    (hH : ∀ k, PolyAccessible fun γ => H γ k) (hy : PolyAccessible y) :
    InNP fun γ => Represents (J γ) j μ (ofJets (H γ)) (y γ) := by
  simp only [Represents, ofJets, Matrix.of_apply]
  checkable

variable (hsize : PolyAccessible size) (small : PolySize size) (hF : PolyAccessible F)
include hsize small hF

/-! ## The fixed matrices of the rank-metric code -/

@[checkable] theorem fixed_accessible {c : ∀ γ, Code G (N γ) (Element (F γ))} {which : Fin 4} (hc : PolyAccessible c) :
    PolyAccessible fun γ => (c γ).fixed which := by
  match which with
  | 0 | 1 | 2 | 3 =>
    simp only [Code.fixed, scaledVandermonde, Pi.one_apply]
    checkable

/-- The membership test. -/
@[checkable] theorem passes_inNP {c : ∀ γ, Code G (N γ) (Element (F γ))} {A : ∀ γ, Matrix ℕ ℕ (Element (F γ))}
    (hN : PolyAccessible N) (order : PolySize N) (hc : PolyAccessible c) (hA : PolyAccessible A) :
    InNP fun γ => (c γ).Passes (A γ) := by
  checkable [Checks.forall_finite]

/-! ## The functions -/

variable (hn : PolyAccessible n) (few : Logarithmic n)
include hn few

/-- The laws of a list of functions. The quantifiers over jets have polynomial ranges, because `n = O(log N)`. -/
@[checkable] theorem lawful_inNP {J : ∀ γ, FunctionList K M (n γ) (Element (F γ))} {unit : ∀ γ, Fin M → Fin (n γ) → K}
    {mix : ∀ γ, Fin σ.merged → Fin σ.batch → Fin (σ.level + σ.slack) → Fin M → Fin (n γ) → K}
    (short : PolySize fun γ => (J γ).count) (hJ : PolyAccessible J) (hunit : PolyAccessible unit)
    (hmix : PolyAccessible mix) : InNP fun γ => (J γ).Lawful σ (unit γ) (mix γ) := by
  checkable [coeff_mul_range, coeff_C_mul, coeff_X_pow_mul', coeff_drop, map_zero, map_sub, map_sum]

/-! ## The helpers of a product, and the tables -/

variable {κ : Constants K} {J : ∀ γ, Jets K κ.σ κ.length (n γ) (Element (F γ))}
  {c : ∀ γ, Code κ.grid (N γ) (Element (F γ))} (hJ : PolyAccessible J) (hc : PolyAccessible c) (hN : PolyAccessible N)
  (order : PolySize N)
include hJ hc hN order

/-- That the helpers of a product belong to given codewords. -/
@[checkable] theorem encoded_inNP {x : ∀ γ, Fin 3 → Square (N γ) (Fin (n γ) → K)}
    {H : ∀ γ, κ.Helper → Fin κ.length → Square (N γ) (Fin (n γ) → K)} {W : ∀ γ, Fin 3 → Matrix ℕ ℕ (Element (F γ))}
    (hx : PolyAccessible x) (hH : ∀ h k, PolyAccessible fun γ => H γ h k) (hW : PolyAccessible W) :
    InNP fun γ => Encoded (J γ) (c γ) (x γ) (fun h => ofJets (H γ h)) (W γ) := by
  have leading {N n : ℕ} (H : Fin κ.length → Square N (Fin n → K)) : coefficient 0 (ofJets H) = H 0 :=
    coefficient_ofJets H 0
  checkable [Checks.forall_finite]

/-- That the tables belong to given functions and a given code. The sparse factors are guessed. -/
@[checkable] theorem setting_inNP {T : ∀ γ, Tables K κ.format (N γ) (n γ)} (hT : PolyAccessible T)
    (short : PolySize fun γ => (J γ).count) :
    InNP fun γ => ∃ S : Setting κ (T γ) (Element (F γ)), S.jets = J γ ∧ S.code = c γ := by
  obtain ⟨m, ⟨number⟩⟩ := Finite.exists_equiv_fin κ.Factor
  refine Checks.congr (P := fun γ => ∃ factor : Fin m → Square (N γ) (Element (F γ)),
    Explains κ (T γ) (J γ) (c γ) fun f => factor (number f)) ?_ fun γ => ⟨?_, fun ⟨_, h⟩ => ⟨⟨_, _, _, h⟩, rfl, rfl⟩⟩
  · checkable [Checks.forall_finite]
  · rintro ⟨S, jets, code⟩
    exact ⟨fun i => S.factor (number.symm i), by simpa only [← jets, ← code, Equiv.symm_apply_apply] using S.explains⟩

end RigidMatrices.Claims
