import ShiftConjugacy.Background.Letters
/-!
A polynomial graph G is always given by its presentation N = I - G (Definition 5.1). Since there is no cycle of length
0, N is invertible over the power series, and N⁻¹ counts the paths of the graph by length. This file proves the facts
about paths that are needed, as inequalities between coefficients of N⁻¹.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ μ ν : Type}

/-- Square matrices of power series. -/
abbrev SeriesMatrix (ι : Type) := Matrix ι ι Series

/-- All entries are non-negative. For vectors we write `0 ≤ a`. -/
def EntriesNonneg (A : Matrix ι κ Series) : Prop := ∀ i j, 0 ≤ A i j

/-- Edges of length 0 go strictly down, when their sources have the heights `h` and their targets the heights `h'`. -/
def Descends (h : ι → ℕ) (h' : κ → ℕ) (A : Matrix ι κ Series) : Prop := ∀ i j, h i ≤ h' j → constantCoeff (A i j) = 0

section
variable {A A' : Matrix ι κ Series} {B : Matrix ι ν Series} {C : Matrix μ κ Series} {D : Matrix μ ν Series}
    {a b : ι → Series}

theorem le_dot [Fintype ι] (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ι) : a i * b i ≤ a ⬝ᵥ b :=
  single_le_sum (f := fun i => a i * b i) (fun i _ => mul_nonneg (ha i) (hb i)) (mem_univ i)
theorem dvd_dot [Fintype ι] {z : Series} (h : ∀ i, z ∣ a i) (b : ι → Series) : z ∣ a ⬝ᵥ b :=
  dvd_sum fun i _ => (h i).mul_right _
theorem EntriesNonneg.zero : EntriesNonneg (0 : Matrix ι κ Series) := fun _ _ => le_rfl
theorem EntriesNonneg.one [DecidableEq ι] : EntriesNonneg (1 : SeriesMatrix ι) := fun i j => zero_le_one_elem i j
theorem EntriesNonneg.add (h : EntriesNonneg A) (h' : EntriesNonneg A') : EntriesNonneg (A + A') :=
  fun i j => add_nonneg (h i j) (h' i j)
theorem EntriesNonneg.smul {z : Series} (hz : 0 ≤ z) (h : EntriesNonneg A) : EntriesNonneg (z • A) :=
  fun i j => mul_nonneg hz (h i j)
theorem EntriesNonneg.transpose (h : EntriesNonneg A) : EntriesNonneg Aᵀ := fun i j => h j i
theorem EntriesNonneg.mul [Fintype κ] {B : Matrix κ μ Series} (h : EntriesNonneg A) (h' : EntriesNonneg B) :
    EntriesNonneg (A * B) :=
  fun i j => dotProduct_nonneg_of_nonneg (h i) fun k => h' k j
theorem EntriesNonneg.vecMul [Fintype ι] (h : EntriesNonneg A) (ha : 0 ≤ a) : 0 ≤ a ᵥ* A :=
  fun j => dotProduct_nonneg_of_nonneg ha fun i => h i j
theorem EntriesNonneg.mulVec [Fintype κ] {b : κ → Series} (h : EntriesNonneg A) (hb : 0 ≤ b) : 0 ≤ A *ᵥ b :=
  fun i => dotProduct_nonneg_of_nonneg (h i) hb
theorem entriesNonneg_blocks : EntriesNonneg (fromBlocks A B C D) ↔ EntriesNonneg A ∧ EntriesNonneg B ∧
    EntriesNonneg C ∧ EntriesNonneg D := by
  simp [EntriesNonneg, forall_and]; tauto

variable {h : ι → ℕ} {h' : κ → ℕ}
theorem Descends.zero : Descends h h' 0 := fun _ _ _ => map_zero _
theorem Descends.add (hA : Descends h h' A) (hB : Descends h h' A') : Descends h h' (A + A') := fun i j hij => by
  simp [hA i j hij, hB i j hij]
theorem Descends.mul [Fintype κ] {h'' : μ → ℕ} {B : Matrix κ μ Series} (hA : Descends h h' A) (hB : Descends h' h'' B) :
    Descends h h'' (A * B) := fun i j hij => by
  rw [Matrix.mul_apply, map_sum]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : h i ≤ h' k
  · simp [hA i k hk]
  · simp [hB k j (by omega)]
theorem descends_blocks {h : ι ⊕ μ → ℕ} {h' : κ ⊕ ν → ℕ} : Descends h h' (fromBlocks A B C D) ↔
    Descends (h ∘ .inl) (h' ∘ .inl) A ∧ Descends (h ∘ .inl) (h' ∘ .inr) B ∧
    Descends (h ∘ .inr) (h' ∘ .inl) C ∧ Descends (h ∘ .inr) (h' ∘ .inr) D := by
  simp [Descends, forall_and]; tauto

theorem grows_dot [Fintype ι] (ha : 0 ≤ a) (h0 : a ≠ 0) (hb : 0 ≤ b) (hg : ∀ i, Grows (b i)) : Grows (a ⬝ᵥ b) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  exact ((hg i).mul_left (hb i) (ha i) hi).mono (le_dot ha hb i)

/-- Truncation of a vector. -/
def truncateVec (K : ℕ) (a : ι → Series) : ι → Series := fun i => truncate K (a i)

theorem truncateVec_polys (K : ℕ) (a : ι → Series) : VectorIn polys (truncateVec K a) := fun _ => truncate_mem_polys _ _

macro_rules | `(tactic| mem_step) => `(tactic| with_reducible apply truncateVec_polys)

end

/-! ## Presentations -/

variable [Fintype ι] [DecidableEq ι] {N N' : SeriesMatrix ι}

/-- The non-zero constant terms of G = I - N form no cycle. For G ≥ 0 this says that G(0) is nilpotent. -/
def Acyclic (N : SeriesMatrix ι) : Prop := ∃ h : ι → ℕ, Descends h h (1 - N)

/-- N = I - G for a polynomial graph G. -/
structure Presentation (N : SeriesMatrix ι) : Prop where
  polys : MatrixIn polys N
  nonneg : EntriesNonneg (1 - N)
  acyclic : Acyclic N

/-- The presentation of a graph without edges of length 0. -/
structure Plain (N : SeriesMatrix ι) : Prop where
  polys : MatrixIn polys N
  nonneg : EntriesNonneg (1 - N)
  const : ∀ i j, constantCoeff ((1 - N) i j) = 0

/-- A plain graph in which the number of paths of length k between any two vertices tends to infinity. This is the form
that mixing takes for polynomial graphs. -/
structure Rich (N : SeriesMatrix ι) : Prop extends Plain N where
  grows : ∀ i j, Grows (N⁻¹ i j)

theorem acyclic_of_const (h : ∀ i j, constantCoeff ((1 - N) i j) = 0) : Acyclic N := ⟨0, fun i j _ => h i j⟩

theorem Plain.acyclic (h : Plain N) : Acyclic N := acyclic_of_const h.const

theorem Plain.presentation (h : Plain N) : Presentation N := ⟨h.polys, h.nonneg, h.acyclic⟩

theorem Acyclic.congr (h : Acyclic N) (h0 : ∀ i j, constantCoeff (N' i j) = constantCoeff (N i j)) : Acyclic N' :=
  h.imp fun _ h i j hij => by simpa [h0] using h i j hij

theorem one_sub_transpose (N : SeriesMatrix ι) : 1 - Nᵀ = (1 - N)ᵀ := by simp

theorem Acyclic.transpose (hN : Acyclic N) : Acyclic Nᵀ := by
  obtain ⟨h, hh⟩ := hN
  refine ⟨fun i => univ.sup h - h i, fun i j hij => ?_⟩
  have := le_sup (f := h) (mem_univ j)
  rw [one_sub_transpose]
  exact hh j i (by simp only at hij; omega)

theorem Presentation.transpose (h : Presentation N) : Presentation Nᵀ :=
  ⟨h.polys.transpose, one_sub_transpose N ▸ h.nonneg.transpose, h.acyclic.transpose⟩

theorem Plain.transpose (h : Plain N) : Plain Nᵀ :=
  ⟨h.polys.transpose, one_sub_transpose N ▸ h.nonneg.transpose, fun i j => one_sub_transpose N ▸ h.const j i⟩

theorem Rich.transpose (h : Rich N) : Rich Nᵀ :=
  ⟨h.toPlain.transpose, fun i j => transpose_nonsing_inv N ▸ h.grows j i⟩

/-! ## Counting paths -/

/-- If all edges go down, no path is longer than the greatest height. -/
theorem nilpotent_of_heights {R : Type} [Semiring R] {M : Matrix ι ι R} {height : ι → ℕ}
    (down : ∀ i j, height i ≤ height j → M i j = 0) : IsNilpotent M := by
  have short (n : ℕ) : ∀ i j, height i < n → (M ^ n) i j = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i j hi
      rw [pow_succ', Matrix.mul_apply]
      refine sum_eq_zero fun k _ => ?_
      by_cases hk : height i ≤ height k
      · rw [down i k hk, zero_mul]
      · rw [ih k j (by omega), mul_zero]
  exact ⟨univ.sup height + 1, Matrix.ext fun i j => short _ i j (Nat.lt_succ_of_le (le_sup (mem_univ i)))⟩

theorem Acyclic.unit (hN : Acyclic N) : IsUnit N.det := by
  have nilpotent : IsNilpotent ((constantCoeff : Series →+* ℤ).mapMatrix (1 - N)) :=
    let ⟨_, down⟩ := hN; nilpotent_of_heights down
  have h := nilpotent.isUnit_one_sub
  rwa [map_sub, map_one, sub_sub_cancel, isUnit_iff_isUnit_det, ← RingHom.map_det, ← isUnit_iff_constantCoeff] at h

theorem Acyclic.mul_inv (h : Acyclic N) : N * N⁻¹ = 1 := mul_nonsing_inv _ h.unit

theorem Acyclic.inv_mul (h : Acyclic N) : N⁻¹ * N = 1 := nonsing_inv_mul _ h.unit

theorem Acyclic.inv_eq (h : Acyclic N) : N⁻¹ = 1 + (1 - N) * N⁻¹ := by rw [sub_mul, h.mul_inv]; simp

/-- The inverse counts paths, so it is non-negative. Take off the first edge: what is left is shorter or starts
lower. -/
theorem Acyclic.inv_nonneg (hN : Acyclic N) (hA : EntriesNonneg (1 - N)) : EntriesNonneg N⁻¹ := by
  have he := hN.inv_eq
  obtain ⟨h, hh⟩ := hN
  refine fun i j => nonneg_iff_coeff.2 fun k => ?_
  induction k using Nat.strong_induction_on generalizing i with | _ k ihk => ?_
  induction hn : h i using Nat.strong_induction_on generalizing i with | _ n ihn => ?_
  rw [he, Matrix.add_apply, map_add, Matrix.mul_apply, map_sum]
  refine add_nonneg (coeff_nonneg (EntriesNonneg.one i j) k) (sum_nonneg fun l _ => ?_)
  rw [coeff_mul_range]
  refine sum_nonneg fun d hd => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · by_cases hl : h i ≤ h l
    · rw [coeff_zero_eq_constantCoeff, hh i l hl, zero_mul]
    · exact mul_nonneg (coeff_nonneg (hA i l) _) (ihn (h l) (by omega) l rfl)
  · exact mul_nonneg (coeff_nonneg (hA i l) _) (ihk _ (by rw [Finset.mem_range] at hd; omega) l)

theorem Plain.inv_nonneg (h : Plain N) : EntriesNonneg N⁻¹ := h.acyclic.inv_nonneg h.nonneg

/-- Matrices that are congruent modulo `z` have congruent inverses. -/
theorem inv_congr {z : Series} {E : SeriesMatrix ι} (hN : IsUnit N.det) (hN' : IsUnit N'.det) (h : N' = N + z • E) :
    ∃ E' : SeriesMatrix ι, N'⁻¹ = N⁻¹ + z • E' := by
  refine ⟨-(N'⁻¹ * E * N⁻¹), ?_⟩
  rw [← sub_eq_iff_eq_add', Matrix.inv_sub_inv (by simp only [isUnit_iff_isUnit_det, hN, hN'])]
  simp [h]

/-- If ξ counts the paths that set out from somewhere, this counts those that reach or pass time `K` with their last
edge. -/
def front (N : SeriesMatrix ι) (K : ℕ) (ξ : ι → Series) : ι → Series := (ξ - truncateVec K ξ) ᵥ* N

theorem dvd_front (N : SeriesMatrix ι) (K : ℕ) (ξ : ι → Series) (j : ι) : X ^ K ∣ front N K ξ j :=
  dvd_dot (fun i => dvd_sub_truncate K (ξ i)) _

theorem Plain.const_apply (h : Plain N) (i j : ι) : constantCoeff (N i j) = if i = j then 1 else 0 := by
  have := h.const i j
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
  rw [← this, Matrix.one_apply]; split_ifs <;> simp

theorem Plain.coeff_front (h : Plain N) (K : ℕ) (ξ : ι → Series) (j : ι) : coeff K (front N K ξ j) = coeff K (ξ j) := by
  change coeff K (∑ i, (ξ i - truncate K (ξ i)) * N i j) = _
  simp [coeff_mul_of_dvd (dvd_sub_truncate _ _), h.const_apply, coeff_truncate]

/-- The front is non-negative if ξ is so before time `K`, and its sources ξN are so from then on. -/
theorem front_nonneg (h : EntriesNonneg (1 - N)) {K : ℕ} {ξ : ι → Series} (hξ : 0 ≤ truncateVec K ξ)
    (ha : ∀ j k, K ≤ k → 0 ≤ coeff k ((ξ ᵥ* N) j)) : 0 ≤ front N K ξ := fun j => nonneg_iff_coeff.2 fun k => by
  by_cases hk : k < K
  · exact (X_pow_dvd_iff.1 (dvd_front N K ξ j) k hk).ge
  · have h1 := coeff_nonneg (h.vecMul hξ j) k
    have h2 : coeff k (truncateVec K ξ j) = 0 := by rw [truncateVec, coeff_truncate, ite_eq_right hk]
    have h3 := ha j k (by omega)
    simp only [front, sub_vecMul, vecMul_sub, vecMul_one, Pi.sub_apply, map_sub] at h1 ⊢
    omega

/-- Paths can be joined. Every long path is its part up to the front, followed by another path. -/
theorem Plain.join (h : Plain N) (i l j : ι) (k k' : ℕ) :
    coeff k (N⁻¹ i l) * coeff k' (N⁻¹ l j) ≤ coeff (k + k') (N⁻¹ i j) := by
  have h0 : 0 ≤ truncateVec k (N⁻¹ i) := fun j => truncate_nonneg (h.inv_nonneg i j) k
  have h1 : 0 ≤ front N k (N⁻¹ i) := front_nonneg h.nonneg h0 fun j k _ =>
    coeff_nonneg (by rw [← mul_apply_eq_vecMul, h.acyclic.inv_mul]; exact EntriesNonneg.one i j) k
  have h2 : (front N k (N⁻¹ i) ᵥ* N⁻¹) j ≤ N⁻¹ i j := by
    rw [front, vecMul_vecMul, h.acyclic.mul_inv, vecMul_one]; exact sub_le_self _ (h0 j)
  rw [← h.coeff_front k (N⁻¹ i) l]
  exact (le_coeff_mul (h1 l) (h.inv_nonneg l j) k k').trans
    (le_iff_coeff.1 ((le_dot h1 (fun l => h.inv_nonneg l j) l).trans h2) _)

/-- In an irreducible plain graph every entry of the inverse dominates a shift of every other. -/
theorem Plain.dominate (h : Plain N) (h0 : ∀ i j, N⁻¹ i j ≠ 0) (i j i' j' : ι) : ∃ s, X ^ s * N⁻¹ i' j' ≤ N⁻¹ i j := by
  obtain ⟨a, ha⟩ := exists_coeff_pos (h.inv_nonneg i i') (h0 _ _)
  obtain ⟨b, hb⟩ := exists_coeff_pos (h.inv_nonneg j' j) (h0 _ _)
  refine ⟨a + b, fun k => ?_⟩
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · have h1 := (le_mul_of_one_le_left (coeff_nonneg (h.inv_nonneg i' j') _) ha).trans (h.join i i' j' a (k - (a + b)))
    have h2 := (le_mul_of_one_le_right (coeff_nonneg (h.inv_nonneg i j') _) hb).trans
      (h.join i j' j (a + (k - (a + b))) b)
    rw [show a + (k - (a + b)) + b = k by omega] at h2
    exact h1.trans h2
  · exact coeff_nonneg (h.inv_nonneg i j) k

end
end ShiftConjugacy
