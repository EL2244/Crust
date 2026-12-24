import QuantumEvenMansour.Basic.Blocks

/-! # Compression is unitary and adds at most one entry -/

noncomputable section
namespace QuantumEvenMansour
open Finset Matrix Blocks
variable {ρ X ι : Type} {s t : ℕ} {h : Database ρ X → ι → ℝ}

theorem Blocks.bounded_of_le {I J : Database ρ X} (bounded : Bounded t I) (le : J ≤ I) : Bounded t J :=
  fun c => ⟨(bounded c).1.mono (le c), (card_le_card (le c)).trans (bounded c).2⟩

variable [DecidableEq ρ] [Fintype X] [DecidableEq X]

theorem sqLen_compress [Fintype ρ] (x : Point ρ X) (g : Database ρ X → ℝ) : sqLen (compress x g) = sqLen g := by
  rw [sqLen, sqLen, sum_eq_sum_blocks x, sum_eq_sum_blocks x fun I => g I ^ 2]
  congr 1 <;> refine sum_congr rfl fun J mem => ?_
  · rw [compress_of_not_matching (mem_filter.1 mem).2]
  have base := (mem_filter.1 mem).2
  have pos := card_free_pos base.1 base.2
  have unit : #(free x.2 (J x.1)) * (overlap x g J / √(#(free x.2 (J x.1)))) ^ 2 = overlap x g J ^ 2 := by
    rw [div_pow, Real.sq_sqrt pos.le, mul_div_cancel₀ _ pos.ne']
  rw [blockSum, blockSum, compress_base base, sum_congr rfl fun y hy => by rw [compress_extend base hy, add_sq],
    sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, unit, ← sum_mul, ← mul_sum, overlap]
  ring

theorem compress_sub (x : Point ρ X) (g g' : Database ρ X → ℝ) : compress x (g - g') = compress x g - compress x g' := by
  funext I
  simp only [compress, compressTable, Pi.sub_apply, mul_sub, sum_sub_distrib]
  ring

theorem Blocks.bounded_extend {x : Point ρ X} {J : Database ρ X} {y : X} (bounded : Bounded t J) (base : IsBase x J)
    (hy : y ∈ free x.2 (J x.1)) : Bounded (t + 1) (extend x J y) := fun c => by
  by_cases hc : c = x.1
  · rw [hc, extend_self]
    exact ⟨(isMatching_insert base.1 base.2).2 hy, (card_insert_le _ _).trans (Nat.succ_le_succ (bounded _).2)⟩
  · rw [extend, Function.update_of_ne hc]
    exact bounded.mono t.le_succ c

theorem bounded_compress (x : Point ρ X) {g : Database ρ X → ℝ} (hg : ∀ I, g I ≠ 0 → Bounded t I) :
    ∀ I, compress x g I ≠ 0 → Bounded (t + 1) I := by
  intro I nonzero
  by_cases old : g I = 0
  swap
  · exact (hg I old).mono t.le_succ
  have small (J : Database ρ X) (meets : overlap x g J ≠ 0) : Bounded t J := by
    by_contra large
    have zero (I) (le : J ≤ I) : g I = 0 := by_contra fun h => large (bounded_of_le (hg I h) le)
    exact meets (by simp [overlap, zero J le_rfl, zero _ (le_extend x J _)])
  have matching : IsMatching (I x.1) := by_contra fun h => nonzero ((compress_of_not_matching h g).trans old)
  by_cases recorded : Recorded (I x.1) x.2
  · obtain ⟨J, base, y, hy, rfl⟩ := exists_base matching recorded
    exact bounded_extend (small J fun h => nonzero (by simp [compress_extend base hy, old, h])) base hy
  · exact (small I fun h => nonzero (by simp [compress_base ⟨matching, recorded⟩, old, h])).mono t.le_succ

variable [Fintype ρ] [Fintype ι]

theorem Blocks.sum_sqLen_compressAt (x : ι → Option (Point ρ X)) (h : Database ρ X → ι → ℝ) :
    ∑ I, sqLen (compressAt x h I) = ∑ I, sqLen (h I) := by
  simp only [sqLen, compressAt]
  rw [sum_comm, sum_comm (f := fun I i => h I i ^ 2)]
  refine sum_congr rfl fun i _ => ?_
  cases x i with
  | none => rfl
  | some x => exact sqLen_compress x (h · i)

theorem Reachable.mono (reach : Reachable s h) (le : s ≤ t) : Reachable t h := by
  induction reach generalizing t with
  | start _ v hv => exact .start t v hv
  | map M hM _ ih => exact (ih le).map M hM
  | compress x _ ih =>
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact (ih (by omega)).compress x

theorem Reachable.bounded (reach : Reachable t h) (i : ι) (I : Database ρ X) : h I i ≠ 0 → Bounded t I := by
  induction reach generalizing I with
  | start t v _ =>
    intro nonzero
    obtain rfl : I = fun _ => ∅ := by_contra fun h => nonzero (by simp [h])
    simp [Bounded, IsMatching]
  | map M _ _ ih =>
    intro nonzero
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero nonzero
    exact ih j I (right_ne_zero_of_mul hj)
  | compress x _ ih =>
    rw [compressAt]
    cases x i with
    | none => exact fun nonzero => (ih i I nonzero).mono (Nat.le_succ _)
    | some x => exact bounded_compress x (ih i) I

theorem Reachable.sum_sqLen_le (reach : Reachable t h) : ∑ I, sqLen (h I) ≤ 1 := by
  induction reach with
  | start _ v hv => simpa [apply_ite sqLen] using hv
  | map M hM _ ih => exact (sum_le_sum fun I _ => hM I _).trans ih
  | compress x _ ih => rwa [sum_sqLen_compressAt]

end QuantumEvenMansour
