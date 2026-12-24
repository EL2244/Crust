import RigidMatrices.Claims.Matrices
import RigidMatrices.RankCode.Code

/-!
# What the tables stand for

The verifier holds only `Tables`: some codes and some fixed matrices. A `Setting` explains them. It consists of a list
of functions whose jets are the codewords, and of a rank-metric code over the large field whose fixed matrices are built
from the values of the matrices in the tables.
-/

noncomputable section

namespace RigidMatrices.Claims

open Finset PowerSeries RankCode

/-- All the constants. The order of the matrices will be a power with the exponent `digits`. -/
structure Constants (K : Type) [Fintype K] where
  σ : CurveShape
  grid : Grid
  digits : ℕ
  /-- The precision at which matrices over the large field are multiplied. -/
  precision : ℕ
  /-- The precision of the codes for lifting. -/
  length : ℕ
  /-- The precision exceeds the level of the condensed norm form. -/
  precision_ge : 3 ^ grid.depth * σ.level + 2 * ((2 * digits + 3) * σ.full) + 2 * σ.level ≤ precision
  /-- There is room to raise a short claim to that precision by the Frobenius map. -/
  frobenius_le : Fintype.card K ^ precision * (σ.level + σ.slack) ≤ length
  /-- There is room to merge a batch. -/
  merged_le : σ.mergedLevel + σ.steps * σ.full + σ.slack ≤ length
  precision_le : precision ≤ length

variable {K : Type} [Fintype K] {N n : ℕ}

namespace Constants

variable (κ : Constants K)

/-- Each fixed matrix of the rank-metric code is a sum of products of this many sparse factors. -/
abbrev stages : ℕ := 2 * κ.digits + 3

/-- A block of one of the four fixed matrices. -/
abbrev Block : Type := Fin 4 × Fin κ.grid.size × Fin κ.grid.size

/-- One factor of one term of the sum for a block. -/
abbrev Factor : Type := κ.Block × (Fin κ.digits → Bool) × Fin κ.stages

/-- The names of the series `Jets.unit` and `Jets.mix`. -/
abbrev Scalar : Type := Option (Fin κ.σ.merged × Fin κ.σ.batch × Fin (κ.σ.level + κ.σ.slack))

/-- The tables hold these series, a lift of the constant `γ` of the norm form, and lifts of the factors. -/
abbrev Name : Type := κ.Scalar ⊕ Option κ.Factor

/-- The inequalities between the constants that are used all the time. -/
theorem sizes : 0 < κ.σ.slack ∧ 2 * κ.σ.slack ≤ κ.σ.degree ∧ κ.σ.full = κ.σ.degree + κ.σ.slack ∧
    κ.σ.level = κ.σ.full + 2 * κ.σ.slack ∧ 3 * κ.σ.level + 2 * (κ.stages * κ.σ.full) ≤ κ.precision ∧
    κ.precision ≤ κ.length := by
  have := κ.precision_ge
  have : κ.σ.level ≤ 3 ^ κ.grid.depth * κ.σ.level := Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨κ.σ.slack_pos, κ.σ.slack_le, rfl, rfl, by unfold stages; omega, κ.precision_le⟩

/-- The number of matrices in the tables. -/
@[irreducible] def matrices : ℕ := Fintype.card (κ.Name × Fin κ.length)

/-- The format of the tables. -/
abbrev format : Format := ⟨κ.length, κ.matrices, by have := κ.sizes; omega⟩

instance : NeZero κ.length := ⟨κ.format.length_pos.ne'⟩

/-- Where the tables keep a coefficient matrix. -/
def index : κ.Name × Fin κ.length ≃ Fin κ.format.constants := Fintype.equivFinOfCardEq (matrices.eq_1 κ).symm

/-- The level of the functions in each of the four codes. -/
def codeLevel : CodeName → ℕ
  | .factor => κ.σ.slack
  | .product => 2 * κ.σ.slack
  | .short | .vanishing => κ.σ.level

/-- The number of coefficients that each code constrains. -/
def codePrecision : CodeName → ℕ
  | .factor | .product => κ.length
  | .short | .vanishing => κ.σ.level + κ.σ.slack

theorem codeLevel_le (c : CodeName) : κ.codeLevel c ≤ κ.length := by
  have sizes := κ.sizes
  cases c <;> simp only [codeLevel] <;> omega

theorem codePrecision_le (c : CodeName) : κ.codePrecision c ≤ κ.length := by
  have sizes := κ.sizes
  cases c <;> simp only [codePrecision] <;> omega

end Constants

variable [Field K] {κ : Constants K}

/-- The matrix of series that has the given first coefficient matrices. -/
def ofJets {M : ℕ} (H : Fin M → Square N (Fin n → K)) : Square N (Series K n) := .of fun u v => ofJet fun k => H k u v

omit [Fintype K] in
theorem coefficient_ofJets {M : ℕ} (H : Fin M → Square N (Fin n → K)) (k : Fin M) : coefficient k (ofJets H) = H k :=
  Matrix.ext fun u v => coeff_ofJet_val (fun k => H k u v) k

/-- The matrix of series that the tables hold under a name. -/
abbrev stored (T : Tables K κ.format N n) (name : κ.Name) : Square N (Series K n) :=
  ofJets fun k => T.const (κ.index (name, k))

/-- The series with a given name. -/
def Jets.scalar {L : Type} [Field L] (J : Jets K κ.σ κ.length n L) : κ.Scalar → Fin κ.length → Fin n → K
  | none => J.unit
  | some (i, l, k) => J.mix i l k

/-- The tables are those of the functions `jets`, the rank-metric code `code` and the sparse matrices `factor`. -/
structure Explains (κ : Constants K) (T : Tables K κ.format N n) {L : Type} [Field L] (jets : Jets K κ.σ κ.length n L)
    (code : Code κ.grid N L) (factor : κ.Factor → Square N L) : Prop where
  /-- The words of the four codes are the jets of functions. -/
  words : ∀ c x, T.IsWord c x ↔
    ∃ y, IsJet jets (κ.codeLevel c) (κ.codePrecision c) (ofJet x) y ∧ (c = .vanishing → y = 0)
  scalars : ∀ s k, T.const (κ.index (.inl s, k)) = Matrix.diagonal fun _ => jets.scalar s k
  gamma : Represents jets κ.σ.full κ.length (stored T (.inr none)) (Matrix.diagonal fun _ => code.γ)
  factors : ∀ f, Represents jets κ.σ.full κ.length (stored T (.inr (some f))) (factor f)
  /-- Each block of a fixed matrix is a sum of products of the factors. -/
  blocks : ∀ b : κ.Block, block N (code.fixed b.1) b.2.1 b.2.2 = ∑ ε, (List.ofFn fun i => factor (b, ε, i)).prod

/-- The objects over the large field `L` that lie behind the tables. -/
structure Setting (κ : Constants K) (T : Tables K κ.format N n) (L : Type) [Field L] where
  jets : Jets K κ.σ κ.length n L
  code : Code κ.grid N L
  factor : κ.Factor → Square N L
  explains : Explains κ T jets code factor

namespace Setting

variable {T : Tables K κ.format N n} {L : Type} [Field L] (S : Setting κ T L)

theorem stored_scalar (s : κ.Scalar) : stored T (.inl s) = Matrix.diagonal fun _ => ofJet (S.jets.scalar s) :=
  Matrix.ext fun u v => PowerSeries.ext fun k => by
    by_cases h : u = v <;> simp [stored, ofJets, S.explains.scalars, coeff_ofJet, h]

/-- What it means for a tuple of matrices to lie in a code. -/
theorem member_iff (c : CodeName) (H : Fin κ.length → Square N (Fin n → K)) : T.Member c H ↔
    ∃ y, Represents S.jets (κ.codeLevel c) (κ.codePrecision c) (ofJets H) y ∧ (c = .vanishing → y = 0) := by
  constructor
  · intro h
    choose y jet zero using fun u v => (S.explains.words c _).1 (h u v)
    exact ⟨.of y, jet, fun e => Matrix.ext fun u v => zero u v e⟩
  · exact fun ⟨y, jet, zero⟩ u v => (S.explains.words c _).2 ⟨y u v, jet u v, fun e => congrFun₂ (zero e) u v⟩

include S in
/-- The codes for lifting have the properties that a round needs. -/
theorem lifts : T.Lifts := by
  have sizes := κ.sizes
  have word {c f y} (ne : c ≠ .vanishing) (h : IsJet S.jets (κ.codeLevel c) (κ.codePrecision c) f y) :
      T.IsWord c fun k => coeff k f :=
    (S.explains.words c _).2 ⟨y, (IsJet.congr_iff (agree_ofJet f h.1)).2 h, (absurd · ne)⟩
  have product {f g y z} (h : IsJet S.jets κ.σ.slack κ.length f y) (h' : IsJet S.jets κ.σ.slack κ.length g z) :
      IsJet S.jets (2 * κ.σ.slack) κ.length (f * g) (y * z) := two_mul κ.σ.slack ▸ h.mul h' (by omega)
  refine ⟨fun a => ?_, fun a => ?_, fun {x x'} h h' => ?_⟩
  · obtain ⟨f, y, jet, leading⟩ := IsJet.exists_leading S.jets a
    exact ⟨_, word (c := .factor) nofun jet, leading⟩
  · obtain ⟨f, y, jet, leading⟩ := IsJet.exists_leading S.jets a
    obtain ⟨g, z, jet', one⟩ := IsJet.exists_leading S.jets 1
    refine ⟨_, word (c := .product) nofun (product jet jet'), (coeff_mul_range 0 f g).trans ?_⟩
    rw [sum_range_one, leading, one, mul_one]
  · obtain ⟨y, jet, -⟩ := (S.explains.words _ _).1 h
    obtain ⟨z, jet', -⟩ := (S.explains.words _ _).1 h'
    have : convolution x x' = fun k : Fin κ.length => coeff k (ofJet x * ofJet x') := funext fun k => by
      simp only [ofJet_eq_sum, sum_mul_sum, map_sum, monomial_mul_monomial, coeff_monomial, convolution]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
    exact this ▸ word (c := .product) nofun (product jet jet')

end Setting

end RigidMatrices.Claims
