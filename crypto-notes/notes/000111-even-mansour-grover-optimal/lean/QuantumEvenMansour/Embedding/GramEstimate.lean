import Shared.LinearAlgebra.OperatorNormBounds
import QuantumEvenMansour.Embedding.Gram

/-! # The Gram matrix is a scalar, up to 2 / N

It is symmetric and nonnegative, its diagonal is at least 1 + (t − 1) / N, and its rows sum to at most 1 + (t + 1) / N. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Finset
open Fintype (card)

/-- Schur's test for a symmetric, nonnegative matrix. -/
theorem sqLen_le_of_rows {ι : Type} [Fintype ι] {A : ι → ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (symm : ∀ i j, A i j = A j i)
    (nonneg : ∀ i j, 0 ≤ A i j) (rows : ∀ i, ∑ j, A i j ≤ r) (h : ι → ℝ) :
    sqLen (fun i => ∑ j, h j * A i j) ≤ r ^ 2 * sqLen h := by
  have schur : (Matrix.of A).opNorm ≤ √(r * r) := Matrix.opNorm_le_schur hr hr
    (fun i => by simpa [abs_of_nonneg (nonneg _ _)] using rows i)
    fun j => by simpa [abs_of_nonneg (nonneg _ _), ← symm j] using rows j
  rw [Real.sqrt_mul_self hr] at schur
  simpa [sqLen, mul_pow, Matrix.l2Norm_sq_real, Matrix.mulVec, dotProduct, mul_comm (h _)] using
    pow_le_pow_left₀ (Matrix.l2Norm_nonneg _) (Matrix.l2Norm_mulVec_le_of_opNorm_le schur h) 2

variable {X : Type} [Fintype X] {t : ℕ}

theorem sum_descFactorial_div_le (small : Small X t) :
    ∑ k ∈ range (t + 1), (t.descFactorial k : ℝ) / (card X - t).descFactorial k ≤ 1 + (t + 1) / card X := by
  have := small.linear
  have big := small.real
  have pos := small.card_pos
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  have geometric (k : ℕ) (le : k ≤ t) :
      (t.descFactorial k : ℝ) / (card X - t).descFactorial k ≤ ((t + 1) / (card X + t + 1)) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, pow_succ']
      refine mul_le_mul ?_ (ih (by omega)) (by positivity) (by positivity)
      rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (by positivity), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      nlinarith [mul_nonneg (k.cast_nonneg (α := ℝ)) pos.le]
  refine (sum_le_sum fun k hk => geometric k (Nat.lt_succ_iff.1 (mem_range.1 hk))).trans ?_
  rw [range_eq_Ico]
  refine (geom_sum_Ico_le_of_lt_one (by positivity) ((div_lt_one (by positivity)).2 (by linarith))).trans_eq ?_
  have : (1 : ℝ) - (t + 1) / (card X + t + 1) = card X / (card X + t + 1) := by field_simp; ring
  rw [this]
  field_simp
  ring

variable [DecidableEq X] {o : Option (Bool × X)} {I : Table X}

/-- The tables that contain `S` and record the same points as `I`. -/
def rematchings (I S : Table X) : Finset (Table X) := {I' | IsMatching I' ∧ S ⊆ I' ∧ ∀ b, ends b I' = ends b I}

theorem mem_rematchings {S I' : Table X} : I' ∈ rematchings I S ↔ IsMatching I' ∧ S ⊆ I' ∧ ∀ b, ends b I' = ends b I := by
  rw [rematchings, mem_filter, and_iff_right (mem_univ _)]

theorem card_rematchings_le (hI : IsMatching I) (k : ℕ) (S : Table X) (size : #S + k = #I) :
    #(rematchings I S) ≤ k.factorial := by
  induction k generalizing S with
  | zero =>
    refine card_le_card (t := {S}) fun I' hI' => mem_singleton.2 ?_
    obtain ⟨matching, sub, same⟩ := mem_rematchings.1 hI'
    exact (eq_of_subset_of_card_le sub (by rw [← card_ends matching true, same, card_ends hI]; omega)).symm
  | succ k ih =>
    rcases (rematchings I S).eq_empty_or_nonempty with empty | ⟨I', hI'⟩
    · simp [empty]
    have remaining (b : Bool) : #(ends b I \ ends b S) = k + 1 := by
      obtain ⟨matching, sub, same⟩ := mem_rematchings.1 hI'
      have : ends b S ⊆ ends b I := same b ▸ image_subset_image sub
      rw [card_sdiff_of_subset this, card_ends hI, card_ends (matching.mono sub)]
      omega
    obtain ⟨u, hu⟩ := card_pos.1 (k.succ_pos.trans_eq (remaining false).symm)
    have fresh : ¬Recorded S (false, u) := fun h => (mem_sdiff.1 hu).2 (mem_ends.2 (recorded_iff.1 h))
    have cover : rematchings I S ⊆
        (ends true I \ ends true S).biUnion fun y => rematchings I (insert (entry (false, u) y) S) := by
      intro I' hI'
      obtain ⟨matching, sub, same⟩ := mem_rematchings.1 hI'
      obtain ⟨y, hy⟩ : Recorded I' (false, u) := recorded_iff.2 (mem_ends.1 ((same false).symm ▸ (mem_sdiff.1 hu).1))
      have sub' := insert_subset hy sub
      exact mem_biUnion.2 ⟨y,
        mem_sdiff.2 ⟨same true ▸ side_mem_ends true hy, ((isMatching_insert fresh).1 (matching.mono sub')).2⟩,
        mem_rematchings.2 ⟨matching, sub', same⟩⟩
    refine (card_le_card cover).trans ((card_biUnion_le_card_mul _ _ _ fun y _ => ih _ ?_).trans_eq ?_)
    · rw [card_insert_of_notMem (entry_notMem fresh y)]; omega
    · rw [remaining, Nat.factorial_succ]

theorem gram_nonneg (I I' : Table X) : 0 ≤ gram o t I I' :=
  ite_nonneg (sum_nonneg fun _ _ => overlap_nonneg _ _ _ _) le_rfl

theorem gram_symm (I I' : Table X) : gram o t I I' = gram o t I' I :=
  if_congr ⟨fun h => ⟨h.2.1, h.1, fun b => (h.2.2 b).symm⟩, fun h => ⟨h.2.1, h.1, fun b => (h.2.2 b).symm⟩⟩
    (by rw [inter_comm]) rfl

theorem sum_gram_le (small : Small X t) (hI : I ∈ level o t) : ∑ I', gram o t I I' ≤ 1 + (t + 1) / card X := by
  obtain ⟨matching, size, -⟩ := mem_level.1 hI
  have := small.linear
  calc ∑ I', gram o t I I' ≤ ∑ I', ∑ S ∈ I.powerset with I' ∈ rematchings I S, overlap (card X) t t #S := by
        refine sum_le_sum fun I' _ => ?_
        unfold gram
        split_ifs with h
        · refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => overlap_nonneg _ _ _ _
          have sub := subset_inter_iff.1 (mem_powerset.1 (mem_filter.1 hS).1)
          exact mem_filter.2 ⟨mem_powerset.2 sub.1, mem_rematchings.2 ⟨(mem_level.1 h.2.1).1, sub.2, h.2.2⟩⟩
        · exact sum_nonneg fun _ _ => overlap_nonneg _ _ _ _
    _ = ∑ S ∈ I.powerset, #(rematchings I S) * overlap (card X) t t #S := by
        simp only [sum_filter]
        rw [sum_comm]
        simp only [Fintype.sum_ite_mem, sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ I.powerset, (t - #S).factorial * overlap (card X) t t #S := by
        refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (overlap_nonneg _ _ _ _)
        have := card_le_card (mem_powerset.1 hS)
        exact card_rematchings_le matching _ S (by omega)
    _ = ∑ k ∈ range (t + 1), (t.descFactorial k : ℝ) / (card X - t).descFactorial k := by
        rw [sum_powerset_apply_card fun j => ((t - j).factorial : ℝ) * overlap (card X) t t j, size, ← sum_range_reflect]
        refine sum_congr rfl fun k hk => ?_
        have le : k ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hk)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self le, Nat.choose_symm le, overlap_self (k := k) (by omega) (by omega),
          Nat.descFactorial_eq_factorial_mul_choose t, nsmul_eq_mul, Nat.cast_mul]
        ring
    _ ≤ _ := sum_descFactorial_div_le small

/-- The scalar to which the Gram matrix of level `t` is close. -/
def scale (N t : ℕ) : ℝ := 1 + ((t : ℝ) - 1) / N

theorem scale_le_gram (small : Small X t) (hI : I ∈ level o t) : scale (card X) t ≤ gram o t I I := by
  obtain ⟨-, size, pinned⟩ := mem_level.1 hI
  have := small.linear
  obtain ⟨E, sub, many, removable⟩ : ∃ E ⊆ I, t ≤ #E + 1 ∧ ∀ e ∈ E, Pinned o (I.erase e) := by
    cases o with
    | none => exact ⟨I, Subset.rfl, by omega, fun _ _ => pinned_none _⟩
    | some x =>
      obtain ⟨y, hy⟩ := pinned x rfl
      exact ⟨I.erase (entry x y), erase_subset _ _, by rw [card_erase_add_one hy, size],
        fun e he => pinned_some.2 ⟨y, mem_erase.2 ⟨(ne_of_mem_erase he).symm, hy⟩⟩⟩
  have one (e) (he : e ∈ E) : overlap (card X) t t #(I.erase e) = 1 / (card X - t : ℕ) := by
    rw [overlap_self (by omega) ((card_erase_add_one (sub he)).trans size), Nat.descFactorial_one]
  rw [gram, ite_eq_left ⟨hI, hI, fun _ => rfl⟩]
  calc scale (card X) t ≤ 1 + #E / (card X - t : ℕ) :=
        add_le_add le_rfl (div_le_div₀ (Nat.cast_nonneg _) (sub_le_iff_le_add.2 (by exact_mod_cast many))
          (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (Nat.sub_le _ _)))
    _ = ∑ S ∈ insert I (E.image I.erase), overlap (card X) t t #S := by
        rw [sum_insert, sum_image fun a ha b _ h => (erase_inj I (sub ha)).1 h, sum_congr rfl one,
          overlap_self (j := #I) (k := 0) (by omega) size]
        · simp [div_eq_mul_inv]
        · intro mem
          obtain ⟨e, he, same⟩ := mem_image.1 mem
          exact erase_eq_self.1 same (sub he)
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (insert_subset ?_ (image_subset_iff.2 fun e he => ?_))
          fun _ _ _ => overlap_nonneg _ _ _ _
        · simpa using pinned
        · simpa [erase_subset] using removable e he

theorem gramOp_close (small : Small X t) {h : Table X → ℝ} (hh : h ∈ harmonic o t) :
    sqLen (fun I => gramOp o t h I - scale (card X) t * h I) ≤ (2 / card X) ^ 2 * sqLen h := by
  refine le_of_eq_of_le (congrArg _ (funext fun I => ?_)) (sqLen_le_of_rows
    (A := fun I I' => gram o t I I' - if I = I' then if I ∈ level o t then scale (card X) t else 0 else 0)
    (by positivity) (fun I I' => ?_) (fun I I' => ?_) (fun I => ?_) h)
  · by_cases hI : I ∈ level o t
    · simp [mul_sub, sum_sub_distrib, hI, gramOp, mul_comm]
    · simp [hI, gramOp, hh.1 I hI]
  · rcases eq_or_ne I I' with rfl | ne
    · rfl
    · rw [ite_eq_right ne, ite_eq_right ne.symm, gram_symm]
  · rw [sub_nonneg]
    split_ifs with same hI
    · exact same ▸ scale_le_gram small hI
    all_goals exact gram_nonneg _ _
  · rw [sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
    split_ifs with hI
    · exact (sub_le_sub_right (sum_gram_le small hI) _).trans_eq (by rw [scale]; ring)
    · simp only [gram_eq_zero hI, sum_const_zero, sub_zero]
      positivity

end QuantumEvenMansour.Waves
