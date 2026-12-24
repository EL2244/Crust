import ShortCollisions.Sponge.Roots

/-!
# The expected number of critical roots

After the change of measure, the three bets of `Roots.lean` are the three parts of the paper's lemma on labels. The labels that the
online run has seen go into the hint.
-/

noncomputable section
namespace ShortCollisions.Sponge
open Real Cryptography Fintype

variable {G V H : Type} [Fintype G] [Fintype V] [Nonempty G] [Nonempty V] [Fintype H] {S T : ℕ} {L : ℝ}

/-- The range in which there is something to prove, for `R` labels and `N` vertices. -/
structure Range (R N S T : ℕ) (L : ℝ) : Prop where
  advice_pos : 1 ≤ S
  time_pos : 1 ≤ T
  one_le : 1 ≤ L
  sparse : 2 ^ 10 * (S * T) ≤ N
  few_vertices : T ^ 2 ≤ N
  few_labels : 2 ^ 10 * L * T ^ 2 ≤ R
  small : 4 * N ^ 2 * R ≤ exp L

namespace Range
variable {R N : ℕ} (range : Range R N S T L)
include range

theorem one_le_advice : (1 : ℝ) ≤ S := Nat.one_le_cast.2 range.advice_pos

theorem one_le_time : (1 : ℝ) ≤ T := Nat.one_le_cast.2 range.time_pos

theorem one_le_vertices : (1 : ℝ) ≤ N := Nat.one_le_cast.2 ((Nat.pow_pos range.time_pos).trans_le range.few_vertices)

theorem sq_le_labels : (T : ℝ) ^ 2 ≤ R :=
  (le_mul_of_one_le_left (by positivity) (by linarith [range.one_le])).trans range.few_labels

theorem time_le_sq : (T : ℝ) ≤ T ^ 2 := le_self_pow₀ range.one_le_time two_ne_zero

theorem time_le_labels : (T : ℝ) ≤ R := range.time_le_sq.trans range.sq_le_labels

theorem one_le_labels : (1 : ℝ) ≤ R := range.one_le_time.trans range.time_le_labels

theorem points_le : 4 * ((R : ℝ) * N) ≤ exp L := by
  have := mul_le_mul_of_nonneg_left (le_self_pow₀ range.one_le_vertices two_ne_zero) (Nat.cast_nonneg R)
  linarith [range.small]

theorem labels_le : (R : ℝ) ≤ exp L := by
  linarith [range.points_le, le_mul_of_one_le_right (Nat.cast_nonneg R) range.one_le_vertices, range.one_le_labels]

theorem vertices_le : (N : ℝ) ≤ exp L := by
  linarith [range.points_le, le_mul_of_one_le_left (Nat.cast_nonneg N) range.one_le_labels, range.one_le_vertices]

end Range

variable (range : Range (card G) (card V) S T L) (off : Offline (randomPermutation G V) S T L)
include range

theorem extended_room : 2 * (1 * card ((Fin S × Fin T) ⊕ (Fin S × Fin T))) ≤ card (G × V) := by
  have := range.sparse
  have : card V ≤ card G * card V := Nat.le_mul_of_pos_left _ card_pos
  simp only [card_sum, card_prod, card_fin]
  omega

omit range in
theorem card_extended : (card ((Fin S × Fin T) ⊕ (Fin S × Fin T)) : ℝ) = 2 * (S * T) := by
  simp [two_mul]

section
variable (small : card H ≤ exp L) (ext : (H → Prop) → Exploration (randomPermutation G V) ((Fin S × Fin T) ⊕ (Fin S × Fin T)))
  (hint : Equiv.Perm (G × V) → H → Prop)
include small

/-- The expected number of accidents in the extended sequence. -/
theorem ex_accidents_le : (off.law.ex fun F => count (Accident (ext (hint F)) F)) ≤
    32 * ((S * T) ^ 2 / card V) + S * L + L * (off.law.ex fun F => count (hint F)) + 1 := by
  refine (off.dense.change_of_measure (fun τ => accidents_tail (ext τ) (extended_room range)) small hint).trans (le_of_eq ?_)
  rw [Law.ex_const, card_extended]
  ring

/-- The expected number of its queries that repeat a label of their small family. -/
theorem ex_twins_le : (off.law.ex fun F => count (Twin (ext (hint F)) F T)) ≤
    8 * S + S * L + L * (off.law.ex fun F => count (hint F)) + 1 := by
  refine (off.dense.change_of_measure (fun τ => twins_tail (ext τ) T (extended_room range)) small hint).trans ?_
  have rare : (T : ℝ) ^ 2 / card G ≤ 1 := div_le_one_of_le₀ range.sq_le_labels (Nat.cast_nonneg _)
  rw [Law.ex_const, card_extended]
  linear_combination 8 * (S : ℝ) * rare

/-- However a set of about `T` labels is chosen, few answers have their label in it. -/
theorem ex_labels_le (Z : Equiv.Perm (G × V) → G → Prop) (few : ∀ F, count (Z F) ≤ 32 * L * T) :
    (off.law.ex fun F => count fun i => (ext (hint F)).New F i ∧ Z F ((ext (hint F)).answer F i).1) ≤
      257 * (S * L) + 2 * L * ((off.law.ex fun F => count (hint F)) + 32 * L * T) + 1 := by
  have hL := range.one_le
  have items : card (H ⊕ G) ≤ exp (2 * L) := by
    have two : 2 ≤ exp L := by linarith [add_one_le_exp L]
    rw [two_mul, exp_add, card_sum, Nat.cast_add]
    linarith [range.labels_le, mul_le_mul_of_nonneg_left two (exp_pos L).le]
  have com := off.dense.change_of_measure
    (fun τ : H ⊕ G → Prop => labels_tail (ext fun x => τ (.inl x)) (extended_room range) fun g => τ (.inr g)) items
    fun F => Sum.elim (hint F) (Z F)
  refine le_trans com ?_
  have rare : (T : ℝ) ^ 2 / card G ≤ 1 := div_le_one_of_le₀ range.sq_le_labels (Nat.cast_nonneg _)
  have mean : (off.law.ex fun F => count (Z F)) ≤ 32 * L * T := Law.ex_le_const _ few
  have split (F) : count (Sum.elim (hint F) (Z F)) = count (hint F) + count (Z F) := Fintype.sum_sum_type _
  simp only [split, Law.ex_add, Law.ex_const_mul, Law.ex_div_const, card_extended, Sum.elim_inr]
  have h₁ := mul_le_mul_of_nonneg_left mean (by positivity : (0 : ℝ) ≤ 8 * (S * T) / card G + 2 * L)
  have h₂ := mul_le_mul_of_nonneg_left rare (by positivity : (0 : ℝ) ≤ 256 * (S * L))
  linear_combination h₁ + h₂

end

/-- **Few critical vertices are roots**, as long as the online run has seen only about `T` labels and vertices. -/
theorem few_critical_roots (d : ℕ) {n : ℝ} (hn : 0 < n) (seen : Equiv.Perm (G × V) → V → List (G × V) → G ⊕ V → Prop) :
    off.FewCriticalRoots (fun F a l y => count (seen F a l) ≤ 32 * L * T ∧ Critical (graph off.runs F) d n (seen F a l) y)
      (ind (d ≠ 0) * (64 * ((S * T) ^ 2 / card V)) + S * T / n + 2 ^ 9 * L ^ 2 * (S + T)) := by
  intro H _ small samples hint a view _
  have hL := range.one_le
  have hS := range.one_le_advice
  have hT := range.one_le_time
  let ext (τ : H → Prop) := (samples τ).append off.runs
  -- What the run has seen, or nothing if it has seen too much.
  let Z (F) (m : G ⊕ V) : Prop := count (seen F a (view F)) ≤ 32 * L * T ∧ seen F a (view F) m
  have few (F) : count (Z F) ≤ 32 * L * T := by
    by_cases h : count (seen F a (view F)) ≤ 32 * L * T
    · exact (count_mono fun _ h => h.2).trans h
    · exact (count_eq_zero fun _ h' => h h'.1).le.trans (by positivity)
  -- For each oracle, count the critical roots by accidents, twins and labels that have been seen.
  have each (F) : (count fun y => (count (seen F a (view F)) ≤ 32 * L * T ∧ Critical (graph off.runs F) d n (seen F a (view F)) y) ∧
      ¬(ext (hint F)).IsAnswer F y) ≤ ind (d ≠ 0) * (2 * count (Accident (ext (hint F)) F)) + count (Twin (ext (hint F)) F T) +
        (count fun i => (ext (hint F)).New F i ∧ Z F (.inl ((ext (hint F)).answer F i).1)) + (S * T / n + 2 * S + 32 * L * T) := by
    have roots := count_critical_roots_le (E := ext (hint F)) (F := F) (D := graph off.runs F) (d := d) (seen := Z F)
      (fun e ⟨⟨i, same⟩, h⟩ => ⟨⟨.inr i, same⟩, h⟩) hn range.time_pos
    have edges : count (graph off.runs F) / n ≤ S * T / n :=
      div_le_div_of_nonneg_right ((count_graph_le _ F).trans (by simp)) hn.le
    rw [card_extended, ← mul_assoc 2 (S : ℝ), mul_div_cancel_right₀ _ (by positivity)] at roots
    refine le_trans (count_mono fun y ⟨⟨h, critical⟩, root⟩ => ⟨critical.imp_right ?_, root⟩) (roots.trans (by linarith [few F]))
    exact fun ⟨m, shows, old⟩ => ⟨m, shows, h, old⟩
  -- Each of these three counts is small on average.
  refine (Law.ex_mono _ each).trans ?_
  rw [Law.ex_add, Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul]
  have accidents := mul_le_mul_of_nonneg_left (ex_accidents_le range off small ext hint) (ind_nonneg (d ≠ 0))
  have twins := ex_twins_le range off small ext hint
  have labels := ex_labels_le range off small ext hint (fun F g => Z F (.inl g)) fun F =>
    (count_le_of_inj Sum.inl (fun _ h => h) fun _ _ _ _ => Sum.inl.inj).trans (few F)
  have length : 0 ≤ L * off.law.ex fun F => count (hint F) := mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => count_nonneg _)
  have rest := ind_mul_le (d ≠ 0) (by positivity : 0 ≤ S * L + L * (off.law.ex fun F => count (hint F)) + 1)
  have square := mul_le_mul_of_nonneg_right (le_self_pow₀ hL two_ne_zero) (by positivity : (0 : ℝ) ≤ 300 * S + 32 * T)
  have : (S : ℝ) ≤ S * L := le_mul_of_one_le_right (by positivity) hL
  have : 0 ≤ L ^ 2 * S ∧ 0 ≤ L ^ 2 * T := ⟨by positivity, by positivity⟩
  linarith

end ShortCollisions.Sponge
