import Forrelation.Projections.Matrices

/-!
# Cutting the matrix (Definition 11.3 and Lemma 11.5)

Sort the monomials by how many variables outside a set `F` they contain. Fixing these variables, in all possible ways, erases
the entries that raise this number. We erase them in `O(log d)` steps: first we cut the band into diagonal blocks of width
`Θ(d)`, and then we keep halving the blocks. Each step takes a projection to a projection, and what it erases has square
zero.

The paper shifts the blocks at random, to make its families closed under contraction. We have no need of that.
-/

noncomputable section
namespace Forrelation.Projections
open Finset Matrix
open Complexity (Restriction)

variable {K ι κ : Type} [Field K] {A B : MonomialMatrix ι κ K} {ℓ : (ι → Bool) → ℕ} {t' t : Monomial ι κ}

/-- The block-diagonal part of a matrix, where `ℓ` gives the block of a monomial. -/
def cut (ℓ : (ι → Bool) → ℕ) (A : MonomialMatrix ι κ K) : MonomialMatrix ι κ K :=
  of fun t' t => if ℓ t'.1 = ℓ t.1 then A t' t else 0

theorem cut_ne_zero : cut ℓ A t' t ≠ 0 ↔ ℓ t'.1 = ℓ t.1 ∧ A t' t ≠ 0 := ite_ne_right_iff

theorem cut_eq_self (h : ∀ t' t, A t' t ≠ 0 → ℓ t'.1 = ℓ t.1) : cut ℓ A = A :=
  Matrix.ext fun t' t => ite_eq_left_iff.2 fun differ => (not_not.1 (mt (h t' t) differ)).symm

variable [Fintype ι] [DecidableEq ι]

/-- The number of variables of a monomial that are outside `F`. -/
def outside (F : Finset ι) : (ι → Bool) → ℕ := degree fun i => if i ∈ F then 0 else 1

theorem outside_congr {F : Finset ι} {T T' : ι → Bool} (agree : ∀ i ∉ F, T i = T' i) : outside F T = outside F T' := by
  simp only [outside, degree, sum_filter]
  exact sum_congr rfl fun i _ => by by_cases mem : i ∈ F <;> simp [mem, agree i]

/-- The number of steps, which is at least the paper's `k₀ + 1`. -/
def steps (d : ℕ) : ℕ := Nat.log 2 d + 3

/-- At stage `k` the blocks have width `2 ^ k`, except that at the last stage there is only one block. -/
def level (F : Finset ι) (d k : ℕ) (T : ι → Bool) : ℕ := if k < steps d then outside F T / 2 ^ k else 0

variable [Fintype κ]

/-- The diagonal blocks of block-triangular matrices multiply. -/
theorem cut_mul (hA : ∀ t' t, A t' t ≠ 0 → ℓ t.1 ≤ ℓ t'.1) (hB : ∀ t' t, B t' t ≠ 0 → ℓ t.1 ≤ ℓ t'.1) :
    cut ℓ (A * B) = cut ℓ A * cut ℓ B := by
  ext t' t
  simp only [cut, of_apply, Matrix.mul_apply, ite_sum_zero]
  refine sum_congr rfl fun x _ => ?_
  by_cases left : A t' x = 0
  · simp [left]
  by_cases right : B x t = 0
  · simp [right]
  have := hA t' x left
  have := hB x t right
  rw [ite_zero_mul_ite_zero]
  exact if_congr (by omega) rfl rfl

variable [DecidableEq κ]

/-- **Definition 11.3.** The block-diagonal part `Pₖ` of multiplication by `P`. -/
def stage (P : (ι → Bool) → Matrix κ κ K) (F : Finset ι) (d k : ℕ) (b : ι → Bool) : MonomialMatrix ι κ K :=
  cut (level F d k) (multiplier P b)

/-- A matrix of polynomials of degree at most `d` that is a projection at every point of the cube. -/
structure LowDegreeProjection (P : (ι → Bool) → Matrix κ κ K) (d : ℕ) : Prop where
  low : ∀ e' e, HasCubeDegreeLE (fun x => P x e' e) d
  idempotent : ∀ x, P x * P x = P x

variable {P : (ι → Bool) → Matrix κ κ K} {F : Finset ι} {d k : ℕ} {b : ι → Bool}

theorem stage_last : stage P F d (steps d) b = multiplier P b := cut_eq_self (by simp [level])

/-- Where all the variables outside `F` are fixed, nothing is erased. -/
theorem minor_stage {ρ : Restriction ι} (fixed : ∀ i ∉ F, ρ i ≠ none) :
    minor (subcube ρ) (stage P F d k b) = minor (subcube ρ) (multiplier P b) := by
  classical
  refine Matrix.ext fun t' t => ite_congr rfl (fun ⟨row, column⟩ => ite_eq_left ?_) fun _ => rfl
  have agree (i : ι) (hi : i ∉ F) : t'.1 i = t.1 i :=
    (by decide : ∀ s a a', s ≠ none → s ≠ some (!a) → s ≠ some (!a') → a = a') _ _ _ (fixed i hi) (row i) (column i)
  rw [level, level, outside_congr agree]

namespace LowDegreeProjection
variable (hP : LowDegreeProjection P d)
include hP

theorem triangular_stage : Triangular (stage P F d k b) := fun _ _ ne => (multiplier_band hP.low (cut_ne_zero.1 ne).2).1

private theorem ascending (t' t : Monomial ι κ) (ne : multiplier P b t' t ≠ 0) : level F d k t.1 ≤ level F d k t'.1 := by
  unfold level
  split_ifs
  exacts [Nat.div_le_div_right (degree_mono _ (multiplier_band hP.low ne).1), le_rfl]

/-- **Lemma 11.4, first part.** A change of the base point inside `F` respects the blocks. -/
theorem admissible_stage {g : ι → ℕ} (hg : ∀ i, g i ≤ 2) : Admissible g (2 * d) F (stage P F d k) where
  triangular _ := hP.triangular_stage
  band _ _ _ ne := (multiplier_band hP.low (cut_ne_zero.1 ne).2).2 g 2 hg
  invariant b i mem := by
    have same (t' t : Monomial ι κ) (ne : (baseChange i : MonomialMatrix ι κ K) t' t ≠ 0) :
        level F d k t'.1 = level F d k t.1 := by
      rw [level, level, outside_congr fun l hl => (baseChange_ne_zero ne).2 l (ne_of_mem_of_not_mem mem hl).symm]
    rw [stage, multiplier_flipAt, cut_mul ?_ fun t' t ne => (same t' t ne).ge,
      cut_mul (fun t' t ne => (same t' t ne).ge) hP.ascending, cut_eq_self same, stage]
    exact fun t' t ne => (exists_link ne).elim fun x link => (hP.ascending x t link.2).trans (same t' x link.1).ge

/-- **Lemma 11.5(a).** -/
theorem stage_idempotent : stage P F d k b * stage P F d k b = stage P F d k b := by
  rw [stage, ← cut_mul hP.ascending hP.ascending, multiplier_idempotent hP.idempotent]

/-- **Lemma 11.5(b).** Two erased entries in a row would cross two boundaries between blocks. But a block of the next stage
contains only one boundary, and at the top the boundaries are `2 d` apart. -/
theorem erased_square (hk : k < steps d) :
    (stage P F d (k + 1) b - stage P F d k b) * (stage P F d (k + 1) b - stage P F d k b) = 0 := by
  have erased {t' t : Monomial ι κ} (ne : (stage P F d (k + 1) b - stage P F d k b) t' t ≠ 0) :
      outside F t'.1 ≤ outside F t.1 + 1 * d ∧ outside F t.1 / 2 ^ k < outside F t'.1 / 2 ^ k ∧
        (k + 1 < steps d → outside F t'.1 / 2 ^ k / 2 = outside F t.1 / 2 ^ k / 2) := by
    simp only [Matrix.sub_apply, stage, cut, of_apply, level, ite_eq_left hk, pow_succ, ← Nat.div_div_eq_div_mul, sub_ne_zero] at ne
    obtain ⟨le, band⟩ := multiplier_band hP.low (b := b) (t' := t') (t := t) fun zero => ne (by simp [zero])
    have : outside F t.1 / 2 ^ k ≤ outside F t'.1 / 2 ^ k := Nat.div_le_div_right (degree_mono _ le)
    refine ⟨band _ 1 fun i => by split_ifs <;> simp, ?_⟩
    generalize outside F t.1 / 2 ^ k = a, outside F t'.1 / 2 ^ k = a' at ne this
    split_ifs at ne <;> first | contradiction | omega
  ext t' t
  by_contra ne
  obtain ⟨x, left, right⟩ := exists_link ne
  have left := erased left
  have right := erased right
  by_cases lower : k + 1 < steps d
  · omega
  have wide : 2 * d ≤ 2 ^ k := by
    rw [show k = Nat.log 2 d + 1 + 1 by unfold steps at hk lower; omega, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self one_lt_two d).le
  have : outside F t'.1 / 2 ^ k ≤ outside F t.1 / 2 ^ k + 1 :=
    (Nat.div_le_div_right (by omega)).trans_eq (Nat.add_div_right _ (Nat.two_pow_pos k))
  omega

/-- **Lemma 11.5(c).** The first stage never adds a variable outside `F`, so no rank is lost by fixing such a variable. -/
theorem rankOn_stage_zero {i : ι} (hi : i ∉ F) (S : Set (ι → Bool)) (R C : Set (Monomial ι κ)) :
    letI B := block R C (stage P F d 0 b)
    rankOn B S = rankOn B (S ∩ half i false) + rankOn B (S ∩ half i true) := by
  have keeps (t' t : Monomial ι κ) (ne : block R C (stage P F d 0 b) t' t ≠ 0) : t'.1 i = t.1 i := by
    obtain ⟨same, ne⟩ := cut_ne_zero.1 (block_ne_zero.1 ne).2.2
    by_contra differ
    exact (degree_lt (g := fun i => if i ∈ F then 0 else 1) (multiplier_band hP.low ne).1 (Ne.symm differ)
      (by simp [hi])).ne' (by simpa [level, steps, outside] using same)
  have triangular := (hP.triangular_stage (F := F) (k := 0) (b := b)).block R C
  generalize block R C (stage P F d 0 b) = B at keeps triangular
  have split : minor S B = minor (S ∩ half i false) B + minor (S ∩ half i true) B := by
    ext t' t
    replace keeps := keeps t' t
    simp only [minor, block, Matrix.add_apply, of_apply]
    grind [mem_half]
  have upper : rankOn B S ≤ rankOn B (S ∩ half i false) + rankOn B (S ∩ half i true) := by
    simp only [rankOn, ← Nat.cast_add, Nat.cast_le]
    exact split ▸ rank_add_le _ _
  have lower := dim_mono (triangular.spaceW_le (S := S) i)
  rw [triangular.dim_W, triangular.dim_M, opX_apply, opY_apply] at lower
  linarith

end LowDegreeProjection
end Forrelation.Projections
