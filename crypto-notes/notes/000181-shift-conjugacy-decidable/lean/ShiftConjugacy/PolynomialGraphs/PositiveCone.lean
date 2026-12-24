import ShiftConjugacy.PolynomialGraphs.Moves.Recodings
import ShiftConjugacy.PolynomialGraphs.IntegerMatrices
/-!
Chains induce *order* isomorphisms. To say this with markings, we ask that the marked elements generate the positive
cone of D(N). This holds for the rows of a non-negative shift equivalence, and recodings keep it.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Moves
variable {τ ι κ : Type} [Fintype τ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {N : SeriesMatrix ι} {m : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series}

/-- The marked elements are positive, and every vertex is a non-negative combination of them. -/
structure GeneratesCone (N : SeriesMatrix ι) (m : Matrix τ ι Series) : Prop where
  positive : ∃ n, EntriesNonneg n ∧ m ≡ n [ROWS N]
  spans : ∃ w : Matrix ι τ Series, MatrixIn polys w ∧ EntriesNonneg w ∧ w * m ≡ 1 [ROWS N]

/-- This passes along a non-negative homomorphism `R` with a non-negative section `Q`. -/
theorem GeneratesCone.map (R L : Matrix ι κ Series) (Q : Matrix κ ι Series) (hR : EntriesNonneg R)
    (hL : MatrixIn polys L)
    (hQ : MatrixIn polys Q) (Q0 : EntriesNonneg Q) (hom : N * R = L * M) (sect : Q * R ≡ 1 [ROWS M])
    (marks : m * R ≡ m' [ROWS M]) :
    GeneratesCone N m → GeneratesCone M m' := by
  rintro ⟨⟨n, n0, hn⟩, w, hw, w0, h⟩
  refine ⟨⟨n * R, n0.mul hR, marks.symm.trans (hn.map hL hom)⟩, Q * w, hQ.mul hw, Q0.mul w0,
    (marks.symm.mul_left (hQ.mul hw)).trans (.trans ?_ sect)⟩
  simpa only [Matrix.mul_assoc, Matrix.one_mul] using (h.map hL hom).mul_left hQ

theorem inclusion_nonneg (e : ι ↪ κ) : EntriesNonneg (inclusion e) := fun k i => by
  simp only [inclusion, of_apply]; split_ifs <;> simp

/-- A recoding by columns is an order isomorphism. It induces I + x ≥ 0, and the inverse I - x is G - x ≥ 0 modulo the
rows of N = I - G. -/
theorem generatesCone_col {x : SeriesMatrix ι} (h : Recodable N x) (hm : MatrixIn polys m) :
    GeneratesCone N m ↔ GeneratesCone (N * (1 + x)) (m * (1 + x)) := by
  have hN := h.presentation.polys
  have hx := h.polys
  have forth : EntriesNonneg (1 + x) := .add .one h.nonneg
  have left : (1 + x) * (1 - N - x) = 1 - (1 + x) * N := h.edges_row.symm
  have right : (1 - N - x) * (1 + x) = 1 - N * (1 + x) := h.edges_col.symm
  constructor
  · exact .map (1 + x) 1 (1 - N - x) forth .one (by mem) h.rest (one_mul _).symm ⟨1, .one, by simp [right]⟩ (.refl _)
  · refine .map (1 - N - x) (1 - N * (1 + x)) (1 + x) h.rest (by mem) (by mem) forth ?_
      ⟨1 + x, by mem, by simp [left]⟩ ⟨m * (1 + x), by mem, ?_⟩
    · rw [mul_assoc, left]; noncomm_ring
    · rw [Matrix.mul_assoc, left]; simp [Matrix.mul_sub, Matrix.mul_assoc]

/-- So is the addition of isolated vertices, whose generators are 0. -/
theorem generatesCone_pad (e : ι ↪ κ) : GeneratesCone N m ↔ GeneratesCone (pad e N) (padCols e m) := by
  have nonneg := inclusion_nonneg e
  have polynomial : MatrixIn polys (inclusion e) := matrixIn_inclusion e
  constructor
  · exact .map (inclusion e)ᵀ _ (inclusion e) nonneg.transpose polynomial.transpose polynomial nonneg
      (inclusion_mul_pad e N).symm (by simpa [padCols] using sameModRows_padCols (N := N) e MatrixIn.one) (.refl _)
  · exact .map (inclusion e) _ (inclusion e)ᵀ nonneg polynomial polynomial.transpose nonneg.transpose
      (pad_mul_inclusion e N) (.of_eq (inclusion_cancel e)) (.of_eq (padCols_mul_inclusion m e))

/-- Recodings keep the property of generating the cone. -/
def coneInvariant (τ : Type) [Fintype τ] : RecodingInvariant τ where
  holds := GeneratesCone
  row h := by
    have w : Word polys _ := h.separated.word h.polys
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> simp_all only [sameModRows_word_mul w]
  col := generatesCone_col
  pad e _ := generatesCone_pad e
  congr h := .map 1 1 1 .one .one .one .one (by simp) (.of_eq (mul_one _)) (by rwa [Matrix.mul_one])

/-- The rows of a non-negative shift equivalence generate the cone, because t^l SR = I in D_B. -/
theorem IsPositiveEquivalence.generatesCone {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}
    (h : IsPositiveEquivalence A B R) : GeneratesCone (presentationOf B) (toSeries R) := by
  obtain ⟨Q, l, h, hR, hQ⟩ := h
  refine ⟨⟨_, hR.toSeries, .refl _⟩, (X ^ l : Series) • toSeries Q, (toSeries_polys Q).smul (pow_mem X_mem_polys l),
    hQ.toSeries.smul (X_pow_nonneg l), ?_⟩
  rw [Matrix.smul_mul, ← toSeries_mul, h.SR]
  clear h
  induction l with
  | zero => exact .of_eq (by simp)
  | succ l ih =>
    refine .trans ⟨(X ^ l : Series) • toSeries (B ^ l), (toSeries_polys _).smul (pow_mem X_mem_polys l), ?_⟩ ih
    rw [presentationOf, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, pow_succ, toSeries_mul,
      add_sub_cancel]

theorem generatesCone_one : GeneratesCone N (1 : SeriesMatrix ι) :=
  ⟨⟨1, .one, .refl _⟩, 1, .one, .one, .of_eq (mul_one _)⟩

end ShiftConjugacy
