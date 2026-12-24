import SearchToDecision.Circuits.Echelon
import SearchToDecision.Solvers.Finds

/-!
# From the permutation to the monomial map

Once the permutation is undone, the scalars `γ` satisfy the linear condition `C γ ⊆ C'`. We need a solution with no zero
entry. If `u` and `v` are solutions, then so is `u` with its zeros filled in from `v`, because that is `u + (1 - u^(q-1)) v`
and the vectors that stabilize a code form a ring. So we can fill in the zeros from a spanning set of the solutions.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix LinearCode
open Fintype (card)

variable {F α ρ ι : Type} [Field F] [Fintype ρ]

/-! ## Filling in zeros -/

open Classical in
/-- For each column, a nonzero entry of it if there is one. Rows have a fixed order of priority. -/
def firstNonzero (K : Matrix ρ ι F) : ι → F := Finset.univ.toList.foldr (fun i v j => if v j = 0 then K i j else v j) 0

theorem firstNonzero_ne_zero {K : Matrix ρ ι F} {i : ρ} {j : ι} (nonzero : K i j ≠ 0) : firstNonzero K j ≠ 0 := by
  have listed := Finset.mem_toList.2 (Finset.mem_univ i)
  unfold firstNonzero
  generalize (Finset.univ : Finset ρ).toList = rows at listed
  induction listed <;> grind

variable [Fintype ι]

protected theorem Machine.Poly.firstNonzero [Fintype F] [Bits F] [Bits α] {M : Machine F} [M.Fits ρ] [M.Fits ι] {a : ℕ}
    {K : α → Matrix ρ ι F} (hK : M.Poly K a) : M.Poly (fun x => firstNonzero (K x)) (max 8 a + 1) := by
  classical
  have step (i : ρ) : M.Poly (fun (x : Matrix ρ ι F × (ι → F)) j => if x.2 j = 0 then x.1 i j else x.2 j) 7 :=
    pi (a := 6) fun j => (op (fun v c => if v = 0 then c else v) (Poly.id.snd.apply j) (Poly.id.fst.entry i j)).mono
  exact (foldr (step := fun (K : Matrix ρ ι F) i (v : ι → F) j => if v j = 0 then K i j else v j) step 0).comp hK

/-! ## The scalars -/

variable [DecidableEq ρ] [DecidableEq ι]

/-- The vectors `w` such that multiplying the columns of `Z` by `w` keeps the rows in the code. -/
def stabilizer (Z : Matrix ρ ι F) : Subring (ι → F) where
  carrier := {w | ∃ S : Matrix ρ ρ F, Z * diagonal w = S * Z}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨S, h⟩ ⟨S', h'⟩ => ⟨S + S', by rw [Matrix.add_mul, ← h, ← h', ← Matrix.mul_add, diagonal_add]; rfl⟩
  neg_mem' := fun ⟨S, h⟩ => ⟨-S, by rw [Matrix.neg_mul, ← h, ← Matrix.mul_neg, diagonal_neg]; rfl⟩
  mul_mem' := fun ⟨S, h⟩ ⟨S', h'⟩ => ⟨S * S', by
    rw [Matrix.mul_assoc, ← h', ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, diagonal_mul_diagonal]; rfl⟩

/-- The linear system for the scalars that take the code of `Y` into the code of `Y'`. -/
def scalarSystem (Y Y' : Matrix ρ ι F) : Matrix ι (ρ × ι) F :=
  of fun j entry => Y entry.1 j * (generalizedInverse Y' * Y' - 1 : Matrix ι ι F) j entry.2

theorem solves_scalarSystem (Y Y' : Matrix ρ ι F) (γ : ι → F) :
    γ ᵥ* scalarSystem Y Y' = 0 ↔ ofGenerator (Y * diagonal γ) ≤ ofGenerator Y' := by
  have entries (r : ρ) (c : ι) :
      (γ ᵥ* scalarSystem Y Y') (r, c) = (Y * diagonal γ * (generalizedInverse Y' * Y' - 1 : Matrix ι ι F)) r c := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_diagonal, mul_comm (Y r j), mul_assoc]; rfl
  rw [ofGenerator_le_iff_generalizedInverse, ← sub_eq_zero (b := Y * diagonal γ), funext_iff, Prod.forall, ← Matrix.ext_iff]
  simp only [entries, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rfl

/-- A solution of the system that has as few zeros as possible. -/
def findScalars (Y Y' : Matrix ρ ι F) : ι → F := firstNonzero (leftKernel (scalarSystem Y Y'))

theorem findScalars_ne_zero {Y Y' : Matrix ρ ι F} {γ : ι → F} (inside : ofGenerator (Y * diagonal γ) ≤ ofGenerator Y') {j : ι}
    (nonzero : γ j ≠ 0) : findScalars Y Y' j ≠ 0 := by
  rw [← vecMul_leftKernel ((solves_scalarSystem Y Y' γ).2 inside)] at nonzero
  obtain ⟨i, -, term⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, γ i * leftKernel (scalarSystem Y Y') i j ≠ 0 from nonzero)
  exact firstNonzero_ne_zero (right_ne_zero_of_mul term)

variable [Fintype F]

theorem findScalars_solves {Y Y' : Matrix ρ ι F} {γ : ι → F} (nonzero : ∀ j, γ j ≠ 0)
    (same : ofGenerator (Y * diagonal γ) = ofGenerator Y') : ofGenerator (Y * diagonal (findScalars Y Y')) ≤ ofGenerator Y' := by
  have solves (u : ι → F) : ofGenerator (Y * diagonal u) ≤ ofGenerator Y' ↔ u / γ ∈ stabilizer (Y * diagonal γ) := by
    have factor : Y * diagonal u = Y * diagonal γ * diagonal (u / γ) := by
      simp only [Matrix.mul_assoc, diagonal_mul_diagonal, Pi.div_apply, mul_div_cancel₀ _ (nonzero _)]
    rw [← same, ofGenerator_le_iff_exists_mul, factor]
    rfl
  rw [solves]
  refine List.foldrRecOn (motive := fun u => u / γ ∈ stabilizer (Y * diagonal γ)) _ _
    ((solves 0).1 ((solves_scalarSystem Y Y' 0).1 (zero_vecMul _))) fun u hu i _ => ?_
  have hv := (solves _).1 ((solves_scalarSystem Y Y' _).1 (leftKernel_vecMul _ i))
  convert add_mem hu (mul_mem (sub_mem (one_mem _) (pow_mem hu (card F - 1))) hv) using 1
  ext j
  by_cases zero : u j = 0
  · simp [zero, (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))).ne']
  · simp [zero, FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero zero (nonzero j))]

/-- The monomial matrix that a solver proposes, given a table of the permutation. -/
def withScalars (x : Matrix ρ ι F × Matrix ρ ι F) (b : ι → ι → Bool) : Matrix ι ι F :=
  let permute : Matrix ι ι F := of fun i j => if b i j then 1 else 0
  permute * diagonal (findScalars (x.1 * permute) x.2)

/-- `Z` is the matrix of a monomial map that takes the first code to the second. -/
def IsEquivalence (x : Matrix ρ ι F × Matrix ρ ι F) (Z : Matrix ι ι F) : Prop :=
  (∃ g : MonomialMap F ι, g.matrix = Z) ∧ ofGenerator (x.1 * Z) = ofGenerator x.2

theorem isEquivalence_withScalars {x : Matrix ρ ι F × Matrix ρ ι F} {g : MonomialMap F ι}
    (same : ofGenerator (x.1 * g.matrix) = ofGenerator x.2) : IsEquivalence x (withScalars x (table g.perm)) := by
  let permute : Matrix ι ι F := of fun i j => if table g.perm i j then 1 else 0
  have factor (γ : ι → Fˣ) : (MonomialMap.mk g.perm γ).matrix = permute * diagonal fun j => (γ j : F) := by
    ext i j
    by_cases hit : i = g.perm j <;> simp [mul_diagonal, MonomialMap.matrix, permute, table, hit, eq_comm (b := i)]
  have scaled : ofGenerator (x.1 * permute * diagonal fun j => (g.scalar j : F)) = ofGenerator x.2 := by
    rw [Matrix.mul_assoc, ← factor, ← same]
  obtain ⟨g', found⟩ : ∃ g' : MonomialMap F ι, g'.matrix = permute * diagonal (findScalars (x.1 * permute) x.2) :=
    ⟨_, factor fun j => .mk0 _ (findScalars_ne_zero scaled.le (g.scalar j).ne_zero)⟩
  have inside := findScalars_solves (fun j => (g.scalar j).ne_zero) scaled
  rw [Matrix.mul_assoc, ← found] at inside
  rw [show withScalars x (table g.perm) = g'.matrix from found.symm]
  refine ⟨⟨g', rfl⟩, Submodule.eq_of_le_of_finrank_eq inside (show dim _ = dim _ from ?_)⟩
  rw [← same, dim_ofGenerator_eq_rank, dim_ofGenerator_eq_rank, g.rank_mul_matrix, g'.rank_mul_matrix]

theorem Machine.computes_withScalars [Bits F] (M : Machine F) [M.Fits ρ] [M.Fits ι] [M.Fits (ρ × ι)] :
    M.Computes (fun x : (Matrix ρ ι F × Matrix ρ ι F) × (ι → ι → Bool) => withScalars x.1 x.2) 1 := by
  let α := (Matrix ρ ι F × Matrix ρ ι F) × (ι → ι → Bool)
  have input : M.Poly (fun x : α => x) 0 := .id
  let permute (x : α) : Matrix ι ι F := of fun i j => if x.2 i j then 1 else 0
  have permuting : M.Poly permute 10 :=
    .of_entries (a := 8) fun i j => (((input.snd.apply i).apply j).isTrue.ite (.const 1) (.const 0)).mono
  have system : M.Poly (fun x : α => scalarSystem (x.1.1 * permute x) x.1.2) 19 :=
    .of_entries (a := 17) fun j entry => (Poly.op (· * ·) ((input.fst.fst.mul permuting).entry entry.1 j)
      (((input.fst.snd.generalizedInverse.mul input.fst.snd).sub (.const 1)).entry j entry.2)).mono
  have scalars := system.leftKernel.firstNonzero
  have scaling : M.Poly (fun x : α => diagonal (findScalars (x.1.1 * permute x) x.1.2)) 24 :=
    .of_entries (a := 22) fun i j => (Poly.op (fun c _ => if i = j then c else 0) (scalars.apply i) (.const 0)).mono
  exact (permuting.mul scaling).computes

end SearchToDecision
