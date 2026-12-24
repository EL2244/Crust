import Forrelation.Projections.Matrices

/-!
# The second differences of a graded piece (Lemma 11.2)

A *corner* of a matrix has the columns of degree at most `r` and the rows of degree at least `s`. A *graded piece* is the
rank that the rows of degree exactly `s` add to it. We bound its second differences by `κ` and `τ`, without the factor
`(1 - q)²` that Part I loses.

Add the rows of degree `s` that contain neither `i` nor `j` to a corner. If `i` and `j` are both deleted, the gain in rank is
the graded piece. If one of them is kept, then the gain does not depend on its bit of the base point, and so has no second
difference. By the submodularity of the rank, the four gains satisfy inclusion and exclusion up to `κ` and `τ`.
-/

noncomputable section
namespace Forrelation.Projections
open Finset Matrix
open Cube (flipAt)
open Complexity (Restriction)

variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The rows `H` and the columns `C` of a matrix. -/
abbrev part (A : MonomialMatrix ι κ K) (C H : Set (ι → Bool)) : MonomialMatrix ι κ K :=
  block (Prod.fst ⁻¹' H) (Prod.fst ⁻¹' C) A

/-- The corner whose rank the paper calls `w(r, s - 1)`. -/
abbrev corner (g : ι → ℕ) (r s : ℕ) (A : MonomialMatrix ι κ K) : MonomialMatrix ι κ K :=
  part A {T | degree g T ≤ r} {T | s ≤ degree g T}

/-- **Definition 11.1.** The graded piece `β(r, s)` counts the leading terms of degree `s` in `A Vᵣ`. -/
def piece (g : ι → ℕ) (r s : ℕ) (A : MonomialMatrix ι κ K) : Quantity ι := fun S =>
  rankOn (corner g r s A) S - rankOn (corner g r (s + 1) A) S

variable [DecidableEq κ]

/-! ## The rank as a function of the rows -/

section Rows
variable (A : MonomialMatrix ι κ K) (C S : Set (ι → Bool))

/-- The rank of the rows `H`, for given columns `C` and a given state `S`. -/
def rowRank (H : Set (ι → Bool)) : ℝ := rankOn (part A C H) S

theorem dim_spaceM_part (H I : Set (ι → Bool)) :
    dim (spaceM (part A C H) S I) = rowRank A C S H - rowRank A C S (H ∩ Iᶜ) := by
  have rows : minor S (part A C (H ∩ Iᶜ)) = block (Prod.fst ⁻¹' I)ᶜ Set.univ (minor S (part A C H)) := by
    simp only [minor, block_block]
    exact block_congr fun _ _ _ => by grind
  rw [rowRank, ← dim_spaceW_univ, rowRank, rankOn, rows, rank_block, compl_compl, spaceM, spaceW, Set.preimage_univ,
    sub_sub_cancel]

theorem spaceM_inf (I J : Set (ι → Bool)) : spaceM A S I ⊓ spaceM A S J = spaceM A S (I ∩ J) :=
  Submodule.ext fun v => by
    simp only [spaceM, Submodule.mem_inf, Pi.mem_spanSubset_iff]
    grind

theorem rowRank_submodular (H H' small large : Set (ι → Bool)) (lower : small ⊆ H ∩ H') (upper : large ⊆ H ∪ H') :
    rowRank A C S large + rowRank A C S small ≤ rowRank A C S H + rowRank A C S H' := by
  let M (H : Set (ι → Bool)) := spaceM (part A C Set.univ) S Hᶜ
  have vanishing (H : Set (ι → Bool)) : dim (M H) = rowRank A C S Set.univ - rowRank A C S H := by
    rw [dim_spaceM_part, compl_compl, Set.univ_inter]
  have sum : M H ⊔ M H' ≤ M small := sup_le (spaceM_mono (by grind)) (spaceM_mono (by grind))
  have meet : M H ⊓ M H' ≤ M large := (spaceM_inf ..).trans_le (spaceM_mono (by grind))
  linarith [dim_sup (M H) (M H'), dim_mono sum, dim_mono meet, vanishing H, vanishing H', vanishing small, vanishing large]

variable (i j : ι)

theorem dim_meet_part (H : Set (ι → Bool)) :
    dim (spaceM (part A C H) S (half i true) ⊓ spaceM (part A C H) S (half j true)) =
      rowRank A C S H - rowRank A C S (H ∩ (half i false ∪ half j false)) := by
  rw [spaceM_inf, dim_spaceM_part, Set.compl_inter, compl_half, compl_half]

/-- `τ` is the defect of submodularity, for the rows without `i` and the rows without `j`. -/
theorem tau_part (H : Set (ι → Bool)) : tau (part A C H) i j S =
    rowRank A C S (H ∩ half i false) + rowRank A C S (H ∩ half j false) -
      rowRank A C S (H ∩ (half i false ∪ half j false)) - rowRank A C S (H ∩ (half i false ∩ half j false)) := by
  simp only [tau, dim_sup, dim_meet_part, dim_spaceM_part, Set.compl_union, compl_half]
  ring

variable {A} (hA : Triangular A)
include hA

theorem rankOn_deleted (H : Set (ι → Bool)) :
    rankOn (part A C H) (S ∩ half i false ∩ half j false) = rowRank A C S (H ∩ (half i false ∩ half j false)) := by
  simp only [rowRank, rankOn, minor, block_block]
  refine congrArg _ (congrArg _ (block_congr fun t' t ne => ?_))
  have keeps (l : ι) : t.1 l = true → t'.1 l = true := hA t' t ne l
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_half]
  grind

/-- The columns with `i` vanish on the rows without `i`, so adding such rows does not disturb `Wᵢ ∩ Mⱼ`. -/
theorem spaceW_inf_spaceM_le {H G : Set (ι → Bool)} (agree : ∀ T, T i = true → (T ∈ H ↔ T ∈ G)) :
    spaceW (part A C H) S (half i true) ⊓ spaceM (part A C H) S (half j true) ≤
      spaceM (part A C G) S (half i true) ⊓ spaceM (part A C G) S (half j true) := by
  suffices same : spaceW (part A C H) S (half i true) ≤ spaceM (part A C G) S (half i true) from
    fun _ ⟨hi, hj⟩ => ⟨same hi, (same hi).1, hj.2⟩
  refine columnSpan_le_iff.2 fun t mem => (hA.block _ _).spaceW_le i ?_
  rw [show (minor S (part A C H)).col t = (minor S (part A C G)).col t from funext fun t' => ?_]
  · exact col_mem_columnSpan mem
  · have := fun ne => agree t'.1 (hA t' t ne i mem)
    simp only [col_apply, minor, block, of_apply, Set.mem_preimage]
    grind

/-- Equation (11.2) with its three error terms. The rows `G` are those of `H`, and those of `H'` without `i` and `j`. -/
theorem inclusion_exclusion {H H' G : Set (ι → Bool)} (subset : H ⊆ H') (hG : G = H ∪ H' ∩ (half i false ∩ half j false)) :
    letI gain (X : Set (ι → Bool)) := rowRank A C S (G ∩ X) - rowRank A C S (H ∩ X)
    |gain (half i false ∩ half j false) - gain (half i false) - gain (half j false) + gain Set.univ| ≤
      kappa (part A C H) i j S + tau (part A C H) i j S + tau (part A C H') i j S := by
  -- From `H` to `G`, the dimension of `Mᵢ ∩ Mⱼ` falls, and by at most `κ`.
  have falls := rowRank_submodular A C S H (G ∩ (half i false ∪ half j false)) (H ∩ (half i false ∪ half j false)) G
    (by grind) (by grind)
  have stays := dim_mono (sup_le (spaceW_inf_spaceM_le C S i j hA (H := H) (G := G) (by simp +contextual [hG]))
    ((spaceW_inf_spaceM_le C S j i hA (H := H) (G := G) (by simp +contextual [hG])).trans (inf_comm _ _).le))
  -- From `G` to `H'`, the defect `τ` grows.
  have grows := add_le_add
    (rowRank_submodular A C S (H' ∩ half i false) (G ∩ (half i false ∪ half j false)) (G ∩ half i false)
      (H' ∩ half i false ∪ G ∩ half j false) (by grind) (by grind))
    (rowRank_submodular A C S (H' ∩ half i false ∪ G ∩ half j false) (H' ∩ half j false) (G ∩ half j false)
      (H' ∩ (half i false ∪ half j false)) (by grind) (by grind))
  have same := congrArg (rowRank A C S)
    (show G ∩ (half i false ∩ half j false) = H' ∩ (half i false ∩ half j false) by grind)
  have nonneg (H : Set (ι → Bool)) := (tau_nonneg.trans_eq (tau_part A C S i j H))
  have kappa_nonneg : 0 ≤ kappa (part A C H) i j S := (hA.block _ _).kappa_nonneg
  simp only [kappa, tau_part, dim_meet_part, Set.inter_univ, abs_le] at stays kappa_nonneg ⊢
  constructor <;> linarith [nonneg H, nonneg H', nonneg G]

end Rows

/-! ## The second differences -/

variable {g : ι → ℕ} {D : ℕ} {F : Finset ι} {A : (ι → Bool) → MonomialMatrix ι κ K} {ρ : Restriction ι} {i j : ι}

/-- The rank of a set of rows that is closed under adding `i` does not depend on that bit of the base point. -/
theorem Admissible.rowRank_flipAt (hA : Admissible g D F A) (weight_pos : ∀ l, 1 ≤ g l) (hi : i ∈ F) (free : ρ i = none)
    (r : ℕ) (H : Set (ι → Bool)) (closed : ∀ T T', degree g T < degree g T' → (∀ l ≠ i, T l = T' l) → T ∈ H → T' ∈ H)
    (b : ι → Bool) :
    rowRank (A (flipAt i b)) {T | degree g T ≤ r} (subcube ρ) H = rowRank (A b) {T | degree g T ≤ r} (subcube ρ) H := by
  suffices le : ∀ b, rowRank (A (flipAt i b)) {T | degree g T ≤ r} (subcube ρ) H ≤
      rowRank (A b) {T | degree g T ≤ r} (subcube ρ) H
    from (le b).antisymm (by simpa using le (flipAt i b))
  have inside {T T' : ι → Bool} (agree : ∀ l ≠ i, T l = T' l) : T ∈ subcube ρ ↔ T' ∈ subcube ρ :=
    forall_congr' fun l => by by_cases e : l = i <;> simp [e, free, agree l]
  intro b
  simp only [rowRank, rankOn, minor, block_block, hA.invariant b i hi, Nat.cast_le]
  rw [block_mul (Prod.fst ⁻¹' {T | degree g T ≤ r} ∩ Prod.fst ⁻¹' subcube ρ) ?columns,
    block_mul (Prod.fst ⁻¹' H ∩ Prod.fst ⁻¹' subcube ρ) ?rows]
  · exact rank_mul_mul_le _ _ _
  case columns =>
    intro _ x t _ column _ ne
    obtain ⟨le, agree⟩ := baseChange_ne_zero ne
    exact ⟨(degree_mono g le).trans column.1, (inside agree).2 column.2⟩
  case rows =>
    intro t' x _ row _ ne _
    obtain ⟨le, agree⟩ := baseChange_ne_zero ne
    refine ⟨show x.1 ∈ H from ?_, (inside agree).1 row.2⟩
    by_cases e : t'.1 = x.1
    · exact e ▸ row.1
    obtain ⟨l, differ⟩ := Function.ne_iff.1 e
    exact closed _ _ (degree_lt le differ (weight_pos l)) agree row.1

/-- **Lemma 11.2.** The second difference is the Fourier coefficient in the bits `i` and `j` of the base point. -/
theorem Admissible.abs_coeff_piece_le (hA : Admissible g D F A) (weight_pos : ∀ l, 1 ≤ g l) (hi : i ∈ F) (hj : j ∈ F)
    (ne : i ≠ j) (free_i : ρ i = none) (free_j : ρ j = none) (r s : ℕ) :
    |Cube.coeff (fun b => piece g r s (A b) (subcube ρ ∩ half i false ∩ half j false)) {i, j}| ≤
      (unif (ι → Bool)).ex fun b => kappa (corner g r (s + 1) (A b)) i j (subcube ρ) +
        tau (corner g r (s + 1) (A b)) i j (subcube ρ) + tau (corner g r s (A b)) i j (subcube ρ) := by
  let H : Set (ι → Bool) := {T | s + 1 ≤ degree g T}
  let G := H ∪ {T | s ≤ degree g T} ∩ (half i false ∩ half j false)
  let gain (X : Set (ι → Bool)) (b : ι → Bool) :=
    rowRank (A b) {T | degree g T ≤ r} (subcube ρ) (G ∩ X) - rowRank (A b) {T | degree g T ≤ r} (subcube ρ) (H ∩ X)
  have cancels {l : ι} (hl : l ∈ F) (free : ρ l = none) (mem : l ∈ ({i, j} : Finset ι)) (X : Set (ι → Bool))
      (closed : ∀ T T' : ι → Bool, (∀ k ≠ l, T k = T' k) → T ∈ X → T' ∈ X) : Cube.coeff (gain X) {i, j} = 0 := by
    have flipped := Cube.coeff_comp_flipAt (gain X) l {i, j}
    have invariant (b : ι → Bool) : gain X (flipAt l b) = gain X b := congrArg₂ (· - ·)
      (hA.rowRank_flipAt weight_pos hl free r (G ∩ X) (fun T T' lt agree mem =>
        ⟨.inl (mem.1.elim (Nat.lt_trans · lt) (Nat.lt_of_le_of_lt ·.1 lt)), closed T T' agree mem.2⟩) b)
      (hA.rowRank_flipAt weight_pos hl free r (H ∩ X) (fun T T' lt agree mem =>
        ⟨Nat.lt_trans mem.1 lt, closed T T' agree mem.2⟩) b)
    rw [funext invariant, ite_eq_left mem] at flipped
    linarith
  have deleted (b : ι → Bool) :
      piece g r s (A b) (subcube ρ ∩ half i false ∩ half j false) = gain (half i false ∩ half j false) b := by
    simp only [piece, rankOn_deleted _ _ i j (hA.triangular b)]
    exact congrArg (rowRank _ _ _ · - _) (by grind)
  calc _ = |Cube.coeff (fun b =>
        gain (half i false ∩ half j false) b - gain (half i false) b - gain (half j false) b + gain Set.univ b) {i, j}| := by
        rw [Cube.coeff_add, Cube.coeff_sub _ (gain _), Cube.coeff_sub _ (gain _),
          cancels hj free_j (by simp) (half i false) fun _ _ agree => (agree i ne).symm.trans,
          cancels hi free_i (by simp) (half j false) fun _ _ agree => (agree j ne.symm).symm.trans,
          cancels hi free_i (by simp) Set.univ fun _ _ _ => id, funext deleted, sub_zero, sub_zero, add_zero]
    _ ≤ _ := (Cube.abs_coeff_le _ _).trans <| Law.ex_mono _ fun b =>
        inclusion_exclusion _ _ i j (hA.triangular b) (H := H) (fun _ => Nat.le_of_succ_le) rfl

end Forrelation.Projections
