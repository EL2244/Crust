import QuantumEvenMansour.Embedding.Bounded

/-! # After decompression at a point, a wave holds the true answer there

This is the estimate behind Lemma 6.4(c), and the argument is Kim's, with the approximate Parseval identity in place of
the hook length formula. Split a homogeneous function into a *high* part, spanned by tables of the same size that record
the point `x`, and a *low* part, orthogonal to them. Both parts are also homogeneous for the tables that record `x`, of
degrees `t` and `t + 1`. So Parseval's identity computes the length of each in two ways, and the error is the difference. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Equiv Finset
open Fintype (card)
open Shared.Quantum (bothWays)
variable {X : Type} [Fintype X] [DecidableEq X] {t : ℕ} {I J : Table X} (x : Bool × X)

/-! ## The high and low parts -/

theorem below_some_le (t : ℕ) : below (some x) t ≤ below none t := below_le fun I _ => ind_mem_below (pinned_none I)

theorem below_le_some (le : t ≤ card X) : below none t ≤ below (some x) (t + 1) := by
  refine below_le fun J _ lt => ?_
  by_cases hx : Recorded J x
  · exact ind_mem_below (pinned_some.2 hx) (by omega)
  have ne : √((card X - #J : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))).ne'
  rw [← Submodule.smul_mem_iff _ ne, ← sum_ind_insert hx]
  exact Submodule.sum_mem _ fun y _ =>
    ind_mem_below (pinned_some.2 (recorded_insert J x y)) ((card_insert_le _ _).trans_lt (by omega))

/-- The low part of degree `t`. -/
def low (t : ℕ) (f : Perm X → ℝ) : Perm X → ℝ := part (below (some x) (t + 1)) (below none (t + 1)) f

/-- On one block, the coefficient of `J` is the mean of those of its extensions, up to normalization. -/
theorem sum_block (hJ : IsMatching J) (lt : #J < card X) (hx : ¬Recorded J x) (a : ℝ) (g : Perm X → ℝ) :
    ∑ y ∈ (ends (!x.1) J)ᶜ, ((a + ⟪ind J, g⟫) / √((card X - #J : ℕ) : ℝ) - ⟪ind (insert (entry x y) J), g⟫) ^ 2 =
      a ^ 2 - ⟪ind J, g⟫ ^ 2 + ∑ y ∈ (ends (!x.1) J)ᶜ, ⟪ind (insert (entry x y) J), g⟫ ^ 2 := by
  have pos : (0 : ℝ) < (card X - #J : ℕ) := Nat.cast_pos.2 (by omega)
  have := Real.sqrt_pos.2 pos
  have total : ∑ y ∈ (ends (!x.1) J)ᶜ, ⟪ind (insert (entry x y) J), g⟫ = √((card X - #J : ℕ) : ℝ) * ⟪ind J, g⟫ := by
    rw [← smul_inner, ← sum_ind_insert hx, inner_sum_left]
    exact sum_subset (subset_univ _) fun y _ out => by
      rw [ind_eq_zero fun h => out (mem_compl.2 ((isMatching_insert hx).1 h).2), wInner_zero_left]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [total, sum_const, card_compl, card_ends hJ, nsmul_eq_mul, div_pow, Real.sq_sqrt pos.le, add_left_inj]
  field_simp
  ring

theorem sum_low_le (small : Small X (t + 1)) (f : Perm X → ℝ) :
    ∑ J ∈ level none t with ¬Recorded J x, ∑ y ∈ (ends (!x.1) J)ᶜ,
      (⟪ind J, piece t f⟫ / √((card X - t : ℕ) : ℝ) - ⟪ind (insert (entry x y) J), low x t f⟫) ^ 2 ≤
      5 / card X * mass t f := by
  have := small.linear
  have small' := small.mono t.le_succ
  have first : below none t ≤ below (some x) (t + 1) := below_le_some x (by omega)
  have second := below_some_le x (t + 1)
  obtain ⟨high, same⟩ : ∃ high, high = part (below none t) (below (some x) (t + 1)) f := ⟨_, rfl⟩
  have highPinned : Homogeneous (some x) t high :=
    same ▸ ⟨part_mem first f, fun _ hu => inner_part_eq_zero first (below_some_le x t hu) f⟩
  have highFree : Homogeneous none t high := same ▸ ⟨second (part_mem first f), fun _ hu => inner_part_eq_zero first hu f⟩
  have lowFree : Homogeneous none t (low x t f) := ⟨part_mem second f, fun _ hu => inner_part_eq_zero second (first hu) f⟩
  have lowPinned : Homogeneous (some x) (t + 1) (low x t f) :=
    ⟨below_le_some x (by omega) lowFree.mem, fun _ hu => inner_part_eq_zero second hu f⟩
  have pythagoras : mass t f = ⟪high, high⟫ + ⟪low x t f, low x t f⟫ := by
    rw [mass, piece, same, low, inner_part_self first, inner_part_self second, inner_part_self (below_mono _ t)]
    ring
  have parts (u : Perm X → ℝ) : ⟪u, piece t f⟫ = ⟪u, high⟫ + ⟪u, low x t f⟫ := by
    simp only [piece, same, low, part, wInner_sub_right]
    ring
  have unrecorded (F : Table X → ℝ) :
      ∑ J ∈ level none t with ¬Recorded J x, F J = ∑ J ∈ level none t, F J - ∑ J ∈ level (some x) t, F J := by
    rw [level_some, eq_sub_iff_add_eq', sum_filter_add_sum_filter_not]
  have vanishes : ∑ J ∈ level (some x) t, ⟪ind J, low x t f⟫ ^ 2 = 0 :=
    sum_eq_zero fun J hJ => by simp [lowPinned.orthogonal _ (ind_mem_of_level hJ)]
  calc _ = ∑ J ∈ level none t with ¬Recorded J x, (⟪ind J, high⟫ ^ 2 - ⟪ind J, low x t f⟫ ^ 2 +
          ∑ y ∈ (ends (!x.1) J)ᶜ, ⟪ind (insert (entry x y) J), low x t f⟫ ^ 2) := by
        refine sum_congr rfl fun J hJ => ?_
        obtain ⟨matching, size, -⟩ := mem_level.1 (mem_filter.1 hJ).1
        rw [← sum_block x matching (by omega) (mem_filter.1 hJ).2, parts, size]
    _ ≤ _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_level_succ x t fun I => ⟪ind I, low x t f⟫ ^ 2, unrecorded, unrecorded,
          vanishes, pythagoras]
        refine (add_le_add (sub_le_sub (sub_le_sub (highFree.parseval_le small') (highPinned.le_parseval small'))
          (sub_le_sub_right (lowFree.le_parseval small') 0)) (lowPinned.parseval_le small)).trans ?_
        refine (le_add_of_nonneg_right (div_nonneg (self_inner_nonneg high) small.card_pos.le)).trans_eq ?_
        simp only [scale, Nat.cast_succ]
        ring

/-! ## Waves that hold the answer at `x` -/

/-- The counterpart of `wave` for the tables that record `x`: the indicator, made orthogonal to those of the smaller ones. -/
def pinnedWave (I : Table X) : Perm X → ℝ :=
  if IsMatching I ∧ Recorded I x then ind I - proj (below (some x) #I) (ind I) else 0

/-- On a pinned wave, a query at `x` just reads the table. -/
theorem read_mul_pinnedWave (φ : X → ℝ) (I : Table X) (P : Perm X) :
    read x φ I * pinnedWave x I P = φ (bothWays P x) * pinnedWave x I P := by
  have onInd {I : Table X} (hx : Recorded I x) :
      (fun P : Perm X => φ (bothWays P x)) * ind I = (fun _ => read x φ I) * ind I := by
    funext P
    by_cases has : Extends P I
    · rw [Pi.mul_apply, Pi.mul_apply, read, dite_eq_left hx, (has_entry_iff P x _).1 (has _ hx.choose_spec)]
    · rw [Pi.mul_apply, Pi.mul_apply, ind, ite_eq_right has, mul_zero, mul_zero]
  unfold pinnedWave
  split_ifs with h
  swap
  · simp
  have preserves (u) (hu : u ∈ below (some x) #I) : (fun P : Perm X => φ (bothWays P x)) * u ∈ below (some x) #I := by
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨J, pinned, lt, rfl⟩ := hv
      rw [onInd (pinned_some.1 pinned)]
      exact Submodule.smul_mem _ (read x φ J) (ind_mem_below pinned lt)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact Submodule.add_mem _ hv hw
    | smul a v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hv
  have onProj := proj_mul preserves (ind I)
  rw [onInd h.2, proj_mul (φ := fun _ => read x φ I) fun _ hu => Submodule.smul_mem _ (read x φ I) hu] at onProj
  rw [Pi.sub_apply, mul_sub, mul_sub]
  exact congrArg₂ _ (congrFun (onInd h.2) P).symm (congrFun onProj P)

theorem compressTable_wave (small : 2 * #I + 1 < card X) (P : Perm X) :
    compressTable x (wave · P) I = wave I P - mirror x I * wave (forget x I) P := by
  have hx : ¬Recorded (forget x I) x := not_recorded_forget
  have le : #(forget x I) ≤ #I := card_filter_le _ _
  rw [compressTable]
  generalize forget x I = J at hx le
  let F (I' : Table X) : ℝ := if forget x I' = J ∧ Recorded I' x then wave I' P else 0
  have extensions : ∑ I', F I' = 0 := by
    rw [sum_recorded x fun I' ne =>
      ⟨not_not.1 fun h => (ite_ne_right_iff.1 ne).2 (congrFun (wave_eq_zero h) P), (ite_ne_right_iff.1 ne).1.2⟩]
    refine sum_eq_zero fun J' hJ' => ?_
    simp only [F, forget_insert (mem_filter.1 hJ').2, recorded_insert, and_true]
    split_ifs with same
    · rw [same, ← Finset.sum_apply, sum_wave_insert (by omega) hx, Pi.zero_apply]
    · exact sum_const_zero
  have term (I' : Table X) : (if forget x I' = J then mirror x I' * wave I' P else 0) =
      (if I' = J then wave I' P else 0) + -1 / √((card X : ℝ) - #J) * F I' := by
    by_cases matching : IsMatching I'
    swap
    · simp [F, wave_eq_zero matching]
    by_cases recorded : Recorded I' x
    · have ne : I' ≠ J := fun h => hx (h ▸ recorded)
      by_cases same : forget x I' = J <;> simp [F, mirror, matching, recorded, ne, same]
    · simp [F, mirror, matching, recorded, forget_eq_self recorded]
  rw [sum_filter, sum_congr rfl fun I' _ => term I', sum_add_distrib, ← mul_sum, extensions]
  simp

/-- The error of decompression. -/
def error (I : Table X) : Perm X → ℝ := fun P => compressTable x (wave · P) I - pinnedWave x I P

theorem error_eq_zero (small : 2 * #I + 1 < card X) (h : ¬(IsMatching I ∧ Recorded I x)) : error x I = 0 := by
  funext P
  rw [error, compressTable_wave x small, pinnedWave, ite_eq_right h]
  by_cases matching : IsMatching I
  · have hx : ¬Recorded I x := fun hx => h ⟨matching, hx⟩
    simp [mirror, matching, hx, forget_eq_self hx]
  · simp [mirror, matching, wave_eq_zero matching]

theorem inner_error (small : Small X (t + 1)) (hx : ¬Recorded J x) {y : X}
    (mem : insert (entry x y) J ∈ level (some x) (t + 1)) (f : Perm X → ℝ) :
    ⟪error x (insert (entry x y) J), f⟫ =
      deviation (t + 1) f (insert (entry x y) J) + deviation t f J / √((card X - t : ℕ) : ℝ) +
        (⟪ind J, piece t f⟫ / √((card X - t : ℕ) : ℝ) - ⟪ind (insert (entry x y) J), low x t f⟫) := by
  have := small.linear
  have sizeJ : #J = t := (mem_level.1 ((insert_mem_level hx).1 mem).1).2.1
  have forgets := forget_insert (y := y) hx
  generalize insert (entry x y) J = I at mem forgets
  obtain ⟨matching, size, pinned⟩ := mem_level.1 mem
  have formula : error x I =
      wave I + (√((card X - t : ℕ) : ℝ))⁻¹ • wave J - (ind I - proj (below (some x) (t + 1)) (ind I)) := by
    funext P
    rw [error, compressTable_wave x (by omega), pinnedWave, ite_eq_left ⟨matching, pinned x rfl⟩, mirror, ite_eq_left matching,
      ite_eq_left (pinned x rfl), forgets, size, sizeJ, Nat.cast_sub (by omega)]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [formula, deviation, piece, inner_part (ind_mem_below (pinned_none I) (by omega))]
  simp only [wInner_sub_left, wInner_add_left, smul_inner, proj_inner, deviation, low, part, wInner_sub_right]
  ring

theorem sum_error_level_le (small : Small X (t + 1)) (f : Perm X → ℝ) :
    ∑ I ∈ level (some x) (t + 1), ⟪error x I, f⟫ ^ 2 ≤ 6 / card X * mass (t + 1) f + 21 / card X * mass t f := by
  have := small.linear
  have pos : (0 : ℝ) < (card X - t : ℕ) := Nat.cast_pos.2 (by omega)
  have upper : ∑ J ∈ level none t with ¬Recorded J x, ∑ y ∈ (ends (!x.1) J)ᶜ,
      deviation (t + 1) f (insert (entry x y) J) ^ 2 ≤ 2 / card X * mass (t + 1) f := by
    rw [← sum_level_succ x t fun I => deviation (t + 1) f I ^ 2, level_some]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans (sum_deviation_le small f)
  have lower : ∑ J ∈ level none t with ¬Recorded J x, ∑ _y ∈ (ends (!x.1) J)ᶜ,
      (deviation t f J / √((card X - t : ℕ) : ℝ)) ^ 2 ≤ 2 / card X * mass t f := by
    refine le_trans (sum_le_sum fun J hJ => le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => sq_nonneg _).trans (sum_deviation_le (small.mono t.le_succ) f))
    obtain ⟨matching, size, -⟩ := mem_level.1 (mem_filter.1 hJ).1
    rw [sum_const, card_compl, card_ends matching, size, nsmul_eq_mul, div_pow, Real.sq_sqrt pos.le,
      mul_div_cancel₀ _ pos.ne']
  have total := mul_le_mul_of_nonneg_left (add_le_add (add_le_add upper lower) (sum_low_le x small f))
    (by norm_num : (0 : ℝ) ≤ 3)
  refine le_trans ?_ (total.trans_eq (by ring))
  simp only [sum_level_succ, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun J hJ => sum_le_sum fun y hy => ?_
  obtain ⟨hJ, hx⟩ := mem_filter.1 hJ
  have three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  rw [inner_error x small hx ((insert_mem_level hx).2 ⟨hJ, hy⟩)]
  exact three _ _ _

/-- **The error of decompression has squared norm O(1 / N).** -/
theorem dominated_error (small : Small X t) : Dominated (fun I : Table X => #I ≤ t) (error x) fun _ => 27 / card X := by
  have := small.linear
  have pos := small.card_pos
  refine dominated_const (by positivity) fun f => ?_
  have empty : level (some x) 0 = ∅ := eq_empty_of_forall_notMem fun I hI => by
    obtain ⟨y, hy⟩ := (mem_level.1 hI).2.2 x rfl
    exact card_ne_zero_of_mem hy (mem_level.1 hI).2.1
  rw [sum_levels (some x) fun I le ne => by
    rw [pinned_some]; exact not_not.1 fun h => ne (by simp [error_eq_zero x (by omega) h]),
    sum_range_succ', empty, sum_empty, add_zero]
  refine (sum_le_sum fun s hs => sum_error_level_le x (small.mono (mem_range.1 hs)) f).trans ?_
  have shifted : ∑ s ∈ range t, mass (s + 1) f ≤ ⟪f, f⟫ := by
    have := sum_mass_le (t + 1) f
    rw [sum_range_succ'] at this
    linarith [mass_nonneg 0 f]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left shifted (by positivity))
    (mul_le_mul_of_nonneg_left (sum_mass_le t f) (by positivity))).trans_eq (by ring)

end QuantumEvenMansour.Waves
