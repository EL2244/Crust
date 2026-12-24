import TestableCodes.Construction.TwoSided
import TestableCodes.Robust.Arrays
import TestableCodes.Robust.Cosets

/-!
# Columns, rows and double cosets

A double coset `Hₐ g H_b` has a partition into right cosets of `Hₐ`, which are its columns, and a partition into left
cosets of `H_b`, which are its rows. The map `(h, h') ↦ h⁻¹ g h'` covers it evenly by a square. A word of `𝒜ₐ'` pulls
back to an array with its columns in `Λₐ`, and a word of `𝒜_b` to an array with its rows in `Λ_b`.
-/

noncomputable section

namespace TestableCodes.Robust
open Function

variable {F : Type} [Field F] [Fintype F] {r ν : ℕ} {δ : ℝ} {a a' b b' k : ZMod 3} {S X Y : Set (G F ν)}
  {f f' : G F ν → F} {g : G F ν}

/-! ## The three partitions -/

/-- The product on `Hₖ`, in coordinates. -/
def heisMul (x y : Fin 3 → F) : Fin 3 → F := ![x 0 + y 0, x 1 + y 1, x 2 + y 2 + x 0 * y 1]

theorem heis_heisMul (x y : Fin 3 → F) : (heis k (heisMul x y) : G F ν) = heis k x * heis k y :=
  (heis_mul k x y).symm

theorem heisMul_zero (x : Fin 3 → F) : heisMul x 0 = x := by
  ext i
  fin_cases i <;> simp [heisMul]

theorem heisMul_bijective (x : Fin 3 → F) : Bijective (heisMul x) :=
  Finite.injective_iff_bijective.1 fun _ _ same => heis_injective (ν := 1) 0 <| by
    simpa only [heis_heisMul, mul_right_inj] using congrArg (heis (ν := 1) 0) same

/-- The right cosets of `Hₐ`. -/
def columns (a : ZMod 3) : Cosets (Fin 3 → F) (G F ν) where
  point g x := (heis a x)⁻¹ * g
  point_zero g := by simp
  reorder x := ⟨_, heisMul_bijective x, fun g y => by rw [heis_heisMul, mul_inv_rev, mul_assoc]⟩
  bijective _ := (Equiv.mulLeft _).bijective

/-- The left cosets of `H_b`. -/
def rows (b : ZMod 3) : Cosets (Fin 3 → F) (G F ν) where
  point g y := g * heis b y
  point_zero g := by simp
  reorder x := ⟨_, heisMul_bijective x, fun g y => by rw [heis_heisMul, mul_assoc]⟩
  bijective _ := (Equiv.mulRight _).bijective

/-- The double cosets `Hₐ g H_b`. -/
def doubleCosets (a b : ZMod 3) : Cosets ((Fin 3 → F) × (Fin 3 → F)) (G F ν) where
  point g p := (rows b).point ((columns a).point g p.1) p.2
  point_zero _ := ((rows b).point_zero _).trans ((columns a).point_zero _)
  reorder p := ⟨_, (heisMul_bijective p.1).prodMap (heisMul_bijective p.2), fun g p' => by
    simp [rows, columns, heis_heisMul, mul_assoc]⟩
  bijective p := ((rows b).bijective p.2).comp ((columns a).bijective p.1)

/-- A step on the left commutes with a step on the right. -/
theorem doubleCosets_point (p) : (doubleCosets a b).point g p = (columns a).point ((rows b).point g p.2) p.1 :=
  mul_assoc ..

theorem Cosets.IsUnion.toColumns (hS : (doubleCosets a b).IsUnion S) : (columns a).IsUnion S := fun g x => by
  simpa only [doubleCosets_point, (rows b).point_zero] using hS g (x, 0)

theorem Cosets.IsUnion.toRows (hS : (doubleCosets a b).IsUnion S) : (rows b).IsUnion S := fun g y => by
  simpa only [doubleCosets_point, (columns a).point_zero] using hS g (0, y)

/-! ## Independence and mixing -/

/-- A union of columns has the same density in a row as in the double coset. -/
theorem densityAt_of_columns (hX : (columns a).IsUnion X) :
    (doubleCosets a b).densityAt X g = (rows b).densityAt X g :=
  (Law.pr_congr _ fun p => by rw [doubleCosets_point, hX]).trans (pr_unif_snd fun y => (rows b).point g y ∈ X)

theorem densityAt_of_rows (hY : (rows b).IsUnion Y) : (doubleCosets a b).densityAt Y g = (columns a).densityAt Y g :=
  (Law.pr_congr _ fun _ => hY _ _).trans (pr_unif_fst fun x => (columns a).point g x ∈ Y)

/-- **The column and the row of a uniform element of a double coset are independent.** -/
theorem densityAt_inter (hX : (columns a).IsUnion X) (hY : (rows b).IsUnion Y) :
    (doubleCosets a b).densityAt (X ∩ Y) g = (doubleCosets a b).densityAt X g * (doubleCosets a b).densityAt Y g := by
  rw [densityAt_of_columns hX, densityAt_of_rows hY, mul_comm]
  simp only [Cosets.densityAt, ← Law.pr_prod_and, unif_prod_unif]
  exact Law.pr_congr _ fun p => and_comm.trans (and_congr (hY _ _) (by rw [doubleCosets_point, hX]))

/-- So columns and rows hardly overlap outside the double cosets in which the columns are dense. -/
theorem density_inter_le (hX : (columns a).IsUnion X) (hY : (rows b).IsUnion Y) {c : ℝ} (hc : 0 ≤ c) :
    density (X ∩ Y) ≤ density {g | c ≤ (doubleCosets a b).densityAt X g} + c * density Y := by
  classical
  rw [← (doubleCosets a b).ex_densityAt (X ∩ Y), ← (doubleCosets a b).ex_densityAt Y, density, Law.pr_eq,
    ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun g => ?_
  have nonneg := (doubleCosets a b).densityAt_nonneg Y g
  split_ifs with dense
  · linarith [(doubleCosets a b).densityAt_le_one (X ∩ Y) g, mul_nonneg hc nonneg]
  · linarith [densityAt_inter (g := g) hX hY, mul_le_mul_of_nonneg_right (le_of_not_ge dense) nonneg]

variable [Alphabet F]

/-- Rows of two kinds mix, by Corollary 3.5 (b). -/
theorem rows_mix [NeZero ν] (ne : b ≠ b') : Mix (rows b : Cosets _ (G F ν)) (rows b') := fun _ _ hY hY' =>
  mixing ne (fun g y => (hY g y).2) fun g y => (hY' g y).2

/-- So do columns, because inversion turns them into rows. -/
theorem columns_mix [NeZero ν] (ne : a ≠ a') : Mix (columns a : Cosets _ (G F ν)) (columns a') := by
  have union {a} {X : Set (G F ν)} (hX : (columns a).IsUnion X) : (rows a).IsUnion {g | g⁻¹ ∈ X} := fun g x => by
    simpa only [rows, columns, Set.mem_ofPred_eq, mul_inv_rev] using hX g⁻¹ x
  have same (X : Set (G F ν)) : density {g | g⁻¹ ∈ X} = density X := pr_unif_comp law_inv (· ∈ X)
  intro X X' hX hX'
  rw [← same X, ← same X', ← same (X ∩ X')]
  exact rows_mix ne _ _ (union hX) (union hX')

/-! ## Pulling a function back to the square -/

/-- The function `f` on the double coset of `g`, as an array. -/
def array (a b : ZMod 3) (f : G F ν → F) (g : G F ν) (x y : Fin 3 → F) : F := f ((doubleCosets a b).point g (x, y))

/-- Starting from another element of the double coset translates the array. -/
theorem array_point (x y x' y' : Fin 3 → F) :
    array a b f ((doubleCosets a b).point g (x, y)) x' y' = array a b f g (heisMul x x') (heisMul y y') := by
  simp [array, doubleCosets, rows, columns, heis_heisMul, mul_assoc]

theorem entryDist_array :
    entryDist (array a b f g) (array a b f' g) = (doubleCosets a b).densityAt {g | f g ≠ f' g} g := rfl

theorem columnDist_array :
    columnDist (array a b f g) (array a b f' g) = (doubleCosets a b).densityAt ((columns a).support (f - f')) g := by
  rw [densityAt_of_columns ((columns a).isUnion_support _)]
  exact Law.pr_congr _ fun y => exists_congr fun x => by simp [swap, array, doubleCosets_point, sub_eq_zero]

theorem rowDist_array :
    rowDist (array a b f g) (array a b f' g) = (doubleCosets a b).densityAt ((rows b).support (f - f')) g := by
  rw [densityAt_of_rows ((rows b).isUnion_support _)]
  exact Law.pr_congr _ fun x => exists_congr fun y => sub_ne_zero.symm

/-! ## The constraints -/

variable {Λ : LocalCodes F r δ}

theorem mem_right_iff : f ∈ Λ.right ν a ↔ ∀ g, (fun x => f ((columns a).point g x)) ∈ Λ.code a := by
  rw [Λ.mem_right, Λ.mem_left, inv_surjective.forall]
  simp only [columns, mul_inv_rev, inv_inv]

theorem mem_left_iff : f ∈ Λ.left ν b ↔ ∀ g, (fun y => f ((rows b).point g y)) ∈ Λ.code b := by
  simp only [Λ.mem_left, rows]

theorem array_column_mem (hf : f ∈ Λ.right ν a) (g y) : (array a b f g · y) ∈ Λ.code a := by
  simpa only [array, doubleCosets_point] using mem_right_iff.1 hf _

theorem array_row_mem (hf : f ∈ Λ.left ν b) (g x) : (fun y => array a b f g x y) ∈ Λ.code b := by
  simpa only [array, doubleCosets] using mem_left_iff.1 hf ((columns a).point g x)

/-- A function lies in `𝒜ₐ' ∩ 𝒜_b` if and only if it is a word of `Λₐ ⊗ Λ_b` on every double coset. -/
theorem mem_inf_iff : f ∈ Λ.right ν a ⊓ Λ.left ν b ↔ ∀ g, InTensorCode (Λ.code a) (Λ.code b) (array a b f g) := by
  refine ⟨fun hf g => ⟨array_column_mem hf.1 g, array_row_mem hf.2 g⟩,
    fun hf => ⟨mem_right_iff.2 fun g => ?_, mem_left_iff.2 fun g => ?_⟩⟩
  · simpa only [array, doubleCosets_point, (rows b).point_zero] using (hf g).column 0
  · have row : (fun y => array a b f g 0 y) ∈ Λ.code b := (hf g).row 0
    simpa only [array, doubleCosets_point, (columns a).point_zero] using row

/-- Translations of `Hₖ` are affine, so they preserve the local code. -/
theorem comp_heisMul_mem {c : (Fin 3 → F) → F} (hc : c ∈ Λ.code k) (x) : (fun y => c (heisMul x y)) ∈ Λ.code k := by
  have shifted (i : Fin 3) : HasDegreeLE (fun y : Fin 3 → F => x i + y i) 1 := .add (.const _) (hasDegreeLE_apply i)
  refine Λ.comp_mem hc fun i => ?_
  fin_cases i
  exacts [shifted 0, shifted 1, (shifted 2).add ((hasDegreeLE_apply 1).const_mul _)]

/-- A codeword nearly fills the cosets on which it is not zero, because the local code has relative distance at least
`1 - δ ≥ 99 / 100`. -/
theorem density_support_le (P : Cosets (Fin 3 → F) (G F ν)) (hf : ∀ g, (fun x => f (P.point g x)) ∈ Λ.code k) :
    99 / 100 * density (P.support f) ≤ density {g | f g ≠ 0} := by
  have dense : ∀ g ∈ P.support f, 99 / 100 ≤ P.densityAt {g | f g ≠ 0} g := by
    rintro g ⟨x, nonzero⟩
    have zeros : P.densityAt {g | f g ≠ 0} g = 1 - (unif _).pr fun x => f (P.point g x) = 0 := Law.pr_not ..
    linarith [Λ.few_zeros (hf g) nonzero, Λ.δ_le]
  exact ((P.isUnion_support f).mul_density_le dense).trans (Law.pr_mono _ fun _ => And.right)

end TestableCodes.Robust
