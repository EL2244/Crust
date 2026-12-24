import SearchToDecision.Codes.Echelon
import SearchToDecision.Circuits.Elimination

/-!
# Computing the echelon form

Find the pivots with one kernel each, number them by counting, and invert the matrix on those columns. Since this formula gives
every reduced echelon matrix of the code, there is only one. The file also has the tests for full rank and for equality of codes.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix LinearCode
open Fintype (card)
open scoped Finset

variable {F α ρ ρ' ι : Type} [Field F] [Fintype ρ] [DecidableEq ρ] {n k : ℕ}

theorem isLeading_iff_leftKernel (Y : Matrix ρ (Fin n) F) (j : Fin n) : IsLeading (ofGenerator Y) j ↔
    ∃ r, (leftKernel (Y * diagonal fun l => if l < j then (1 : F) else 0) * Y) r j ≠ 0 := by
  have vanishes (x : ρ → F) : x ᵥ* (Y * diagonal fun l => if l < j then (1 : F) else 0) = 0 ↔ ∀ l < j, (x ᵥ* Y) l = 0 := by
    rw [← vecMul_vecMul, funext_iff]
    simp only [vecMul_diagonal, mul_ite, mul_one, mul_zero, Pi.zero_apply, ite_eq_right_iff]
  generalize Y * diagonal (fun l => if l < j then (1 : F) else 0) = W at vanishes
  refine ⟨fun ⟨c, mem, nonzero, first⟩ => ?_, fun ⟨r, nonzero⟩ =>
    ⟨_, mem_ofGenerator.2 ⟨leftKernel W r, rfl⟩, nonzero, (vanishes _).1 (leftKernel_vecMul W r)⟩⟩
  obtain ⟨x, rfl⟩ := mem_ofGenerator.1 mem
  rw [← vecMul_leftKernel ((vanishes x).2 first), vecMul_vecMul] at nonzero
  obtain ⟨r, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ r, x r * (leftKernel W * Y) r j ≠ 0 from nonzero)
  exact ⟨r, right_ne_zero_of_mul term⟩

variable (F k) in
/-- The matrix that selects the first `k` of the chosen columns. -/
def selection (chosen : Fin n → Bool) : Matrix (Fin n) (Fin k) F :=
  of fun j i => if chosen j ∧ #{l | l < j ∧ chosen l} = i then 1 else 0

theorem mul_selection {chosen : Fin n → Bool} {pivot : Fin k → Fin n} (increasing : StrictMono pivot)
    (pivots : ∀ j, chosen j = true ↔ ∃ i, pivot i = j) (G : Matrix ρ' (Fin n) F) :
    G * selection F k chosen = G.submatrix id pivot := by
  have count (i : Fin k) : #{l | l < pivot i ∧ chosen l} = i := by
    rw [← Fin.card_Iio i, ← Finset.card_image_of_injective _ increasing.injective]
    congr 1
    grind [increasing.lt_iff_lt]
  have selects (j : Fin n) (i : Fin k) : selection F k chosen j i = if j = pivot i then 1 else 0 := by
    refine if_congr ⟨fun ⟨isPivot, number⟩ => ?_, fun same => same ▸ ⟨(pivots _).2 ⟨i, rfl⟩, count i⟩⟩ rfl rfl
    obtain ⟨i', rfl⟩ := (pivots j).1 isPivot
    exact congrArg pivot (Fin.ext ((count i').symm.trans number))
  ext r i
  simp [Matrix.mul_apply, selects]

open Classical in
variable (k) in
/-- The reduced echelon form of a matrix of rank `k`, without its zero rows. -/
def echelonForm (Y : Matrix ρ (Fin n) F) : Matrix (Fin k) (Fin n) F :=
  generalizedInverse (Y * selection F k fun j => decide (IsLeading (ofGenerator Y) j)) * Y

theorem echelonForm_eq {Y : Matrix ρ (Fin n) F} {G : Matrix (Fin k) (Fin n) F} (hG : G.IsReducedRowEchelon) (full : G.rank = k)
    (same : ofGenerator G = ofGenerator Y) : echelonForm k Y = G := by
  classical
  obtain ⟨pivot, increasing, identity, before⟩ := exists_pivots hG full
  have selects : G * selection F k (fun j => decide (IsLeading (ofGenerator G) j)) = 1 :=
    (mul_selection increasing (fun j => by simpa using isLeading_iff_pivot identity before j) G).trans identity
  obtain ⟨S, rfl⟩ := ofGenerator_le_iff_exists_mul.1 same.ge
  obtain ⟨S', back⟩ := ofGenerator_le_iff_exists_mul.1 same.le
  have left : S' * S = 1 := by rw [← Matrix.mul_one S, ← selects, ← Matrix.mul_assoc S, ← Matrix.mul_assoc, ← back]
  rw [echelonForm, ← same, Matrix.mul_assoc S, selects, Matrix.mul_one, ← Matrix.mul_assoc, generalizedInverse_mul_eq_one left,
    Matrix.one_mul]

theorem echelon_ofGenerator {Y : Matrix ρ (Fin n) F} (rank : Y.rank = k) : echelon k (ofGenerator Y) = echelonForm k Y :=
  have dimension := (dim_ofGenerator_eq_rank Y).trans rank
  (echelonForm_eq (echelon_spec dimension).1 (rank_echelon dimension) (echelon_spec dimension).2).symm

variable [Fintype ι] [DecidableEq ι]

theorem ofGenerator_le_iff_generalizedInverse {A : Matrix ρ' ι F} {B : Matrix ρ ι F} :
    ofGenerator A ≤ ofGenerator B ↔ A * generalizedInverse B * B = A := by
  rw [ofGenerator_le_iff_exists_mul]
  refine ⟨fun ⟨S, same⟩ => ?_, fun same => ⟨_, same.symm⟩⟩
  rw [same, Matrix.mul_assoc S, Matrix.mul_assoc S, mul_generalizedInverse_mul]

namespace Machine.Poly
variable [Fintype F] [Bits F] [Bits α] {M : Machine F} [M.Fits ρ] {a b : ℕ}

protected theorem selection [M.Fits (Fin n)] [M.Fits (Fin k)] : M.Poly (selection F k : (Fin n → Bool) → _) 15 := by
  refine of_entries (a := 13) fun j i => ?_
  have chosen (l : Fin n) : M.Decides (fun b : Fin n → Bool => b l = true) 0 := (Poly.id.apply l).isTrue
  have count := Decides.le_card fun l : Fin n => (Decides.const (l < j)).and (chosen l)
  have test : M.Decides (fun b : Fin n → Bool => b j ∧ #{l | l < j ∧ b l} = i) 10 :=
    .congr ((chosen j).and ((count i).and (count (i + 1)).not)).mono fun b => and_congr_right fun _ => by omega
  exact (test.ite (const 1) (const 0)).mono

protected theorem echelonForm [M.Fits (Fin n)] [M.Fits (Fin k)] {Y : α → Matrix ρ (Fin n) F} (hY : M.Poly Y a) :
    M.Poly (fun x => echelonForm k (Y x)) (max 28 a + 1) := by
  classical
  have leading (j : Fin n) : M.Decides (fun Y : Matrix ρ (Fin n) F => IsLeading (ofGenerator Y) j) 23 := by
    have hY : M.Poly (fun Y : Matrix ρ (Fin n) F => Y) 0 := .id
    have words := (hY.mul (const (diagonal fun l => if l < j then (1 : F) else 0))).leftKernel.mul hY
    exact (Decides.any (a := 21) fun r => ((words.entry r j).eq (const 0)).not.mono).congr (isLeading_iff_leftKernel · j)
  have pivots : M.Poly (fun (Y : Matrix ρ (Fin n) F) j => decide (IsLeading (ofGenerator Y) j)) 24 :=
    pi fun j => (leading j).poly
  have all : M.Poly (echelonForm k : Matrix ρ (Fin n) F → _) 28 :=
    ((Poly.id.mul ((Poly.selection (k := k)).comp pivots)).generalizedInverse.mul .id).mono
  exact all.comp hY

variable [M.Fits ι] {A B : α → Matrix ρ ι F}

theorem independent_columns (hA : M.Poly A a) : M.Decides (fun x => (A x).rank = card ι) (max 13 a + 4) := by
  refine Decides.congr ((hA.generalizedInverse.mul hA).matrix_eq (const 1)).mono fun x => ?_
  rw [rank_eq_card_width_iff_exists_left_inverse]
  exact ⟨fun ⟨_, left⟩ => generalizedInverse_mul_eq_one left, fun left => ⟨_, left⟩⟩

theorem independent_rows (hA : M.Poly A a) : M.Decides (fun x => (A x).rank = card ρ) (max 13 a + 4) :=
  hA.transpose.independent_columns.congr fun x => by rw [rank_transpose]

theorem same_code (hA : M.Poly A a) (hB : M.Poly B b) :
    M.Decides (fun x => ofGenerator (A x) = ofGenerator (B x)) (max 19 (max a b + 1) + 1) := by
  have inside {A B : Matrix ρ ι F × Matrix ρ ι F → Matrix ρ ι F} (hA : M.Poly A 0) (hB : M.Poly B 0) :
      M.Decides (fun x => ofGenerator (A x) ≤ ofGenerator (B x)) 18 :=
    Decides.congr (((hA.mul hB.generalizedInverse).mul hB).matrix_eq hA).mono fun _ => ofGenerator_le_iff_generalizedInverse
  have both : M.Decides (fun x : Matrix ρ ι F × Matrix ρ ι F => ofGenerator x.1 = ofGenerator x.2) 19 :=
    .congr ((inside Poly.id.fst Poly.id.snd).and (inside Poly.id.snd Poly.id.fst)).mono fun _ => le_antisymm_iff
  exact both.comp (hA.pair hB)

end Machine.Poly

end SearchToDecision
