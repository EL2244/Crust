import TensorIsomorphism.Forms.Moves

/-!
# Lists of forms form a ladder (the proof of Theorem 8.3)

An iteration adds `n + 1` variables, cutting back to `n` forms after each, and then restricts to `n` variables. It
lowers the bound on the rank by one.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix Finset

variable {F : GF} {τ : FormType} {n k v : ℕ}

/-! ## The schedule -/

/-- The move from `k` forms in `v` variables is a Drop. -/
abbrev RestrictsAt (n k v : ℕ) : Prop := k ≤ n ∧ 2 * n < v

/-- The pair `(k, v)` is one of the formats, and it comes `place` levels after the start of an iteration. -/
def HasPlace (τ : FormType) (n : ℕ) (f : ℕ × ℕ) (place : ℕ) : Prop :=
  f ∈ formFormats n ∧ place + f.1 = ∑ v ∈ Ico n f.2, τ.gain v + n

theorem mem_formFormats : (k, v) ∈ formFormats n ↔ k = n ∧ v = n ∨ n < v ∧ v ≤ 2 * n + 1 ∧ n ≤ k ∧ k < n + v := Iff.rfl

theorem formPeriod_pos : 0 < formPeriod τ n := Nat.succ_pos _

theorem formPeriod_eq : formPeriod τ n = ∑ v ∈ Ico n (2 * n + 1), τ.gain v + 1 := by
  rw [formPeriod, Ico_add_one_right_eq_Icc]

theorem HasPlace.lt {f : ℕ × ℕ} {place : ℕ} (h : HasPlace τ n f place) : place < formPeriod τ n := by
  have mem := (mem_formFormats (k := f.1) (v := f.2)).1 h.1
  have eq := h.2
  have : ∑ v ∈ Ico n f.2, τ.gain v ≤ ∑ v ∈ Ico n (2 * n + 1), τ.gain v :=
    sum_le_sum_of_subset (Ico_subset_Ico_right (by omega))
  rw [formPeriod_eq]
  omega

/-- The place goes up by one, except that a Drop ends the iteration. -/
theorem HasPlace.next (pos : 1 ≤ n) {place : ℕ} (h : HasPlace τ n (k, v) place) :
    ∃ place', HasPlace τ n (formStep F τ n k v).1 place' ∧
      place + 1 = formPeriod τ n * (if RestrictsAt n k v then 1 else 0) + place' := by
  have mem := mem_formFormats.1 h.1
  have eq : place + k = ∑ v ∈ Ico n v, τ.gain v + n := h.2
  by_cases cuts : n < k
  · rw [formStep, ite_eq_left cuts, ite_eq_right (show ¬RestrictsAt n k v by unfold RestrictsAt; omega)]
    exact ⟨place + 1, ⟨mem_formFormats.2 (by omega), by dsimp only; omega⟩, by omega⟩
  by_cases grows : v ≤ 2 * n
  · rw [formStep, ite_eq_right cuts, ite_eq_left grows, ite_eq_right (show ¬RestrictsAt n k v by unfold RestrictsAt; omega)]
    have := τ.le_gain v
    have := τ.gain_le v
    exact ⟨place + 1, ⟨mem_formFormats.2 (by omega), by dsimp only; rw [sum_Ico_succ_top (by omega)]; omega⟩, by omega⟩
  · rw [formStep, ite_eq_right cuts, ite_eq_right grows, ite_eq_left (show RestrictsAt n k v by unfold RestrictsAt; omega),
      formPeriod_eq]
    obtain rfl : v = 2 * n + 1 := by omega
    exact ⟨0, ⟨mem_formFormats.2 (by omega), by dsimp only; rw [Ico_eq_empty (by omega), sum_empty]; omega⟩, by omega⟩

variable (F τ) in
/-- Level `j` has the place `j` modulo the period, and the quotient counts the Drops above it. -/
theorem formSchedule (pos : 1 ≤ n) (j : ℕ) : HasPlace τ n (formFormat F τ n j) (j % formPeriod τ n) ∧
    (j + 1) / formPeriod τ n =
      j / formPeriod τ n + if RestrictsAt n (formFormat F τ n j).1 (formFormat F τ n j).2 then 1 else 0 := by
  have advance (j) (h : HasPlace τ n (formFormat F τ n j) (j % formPeriod τ n)) :
      HasPlace τ n (formFormat F τ n (j + 1)) ((j + 1) % formPeriod τ n) ∧ (j + 1) / formPeriod τ n =
        j / formPeriod τ n + if RestrictsAt n (formFormat F τ n j).1 (formFormat F τ n j).2 then 1 else 0 := by
    obtain ⟨place, next, eq⟩ := HasPlace.next (F := F) (k := (formFormat F τ n j).1) (v := (formFormat F τ n j).2) pos h
    have := Nat.div_add_mod j (formPeriod τ n)
    obtain ⟨quotient, remainder⟩ := (Nat.div_mod_unique (a := j + 1) (c := place)
      (d := j / formPeriod τ n + if RestrictsAt n (formFormat F τ n j).1 (formFormat F τ n j).2 then 1 else 0)
      (Nat.zero_lt_of_lt h.lt)).2 ⟨by rw [Nat.mul_add]; omega, next.lt⟩
    exact ⟨remainder ▸ next, quotient⟩
  have place : HasPlace τ n (formFormat F τ n j) (j % formPeriod τ n) := by
    induction j with
    | zero => exact ⟨.inl ⟨rfl, rfl⟩, by simp [formFormat]⟩
    | succ j ih => exact (advance j ih).1
  exact ⟨place, (advance j place).2⟩

variable (F τ) in
theorem formFormat_mem (pos : 1 ≤ n) (j : ℕ) : formFormat F τ n j ∈ formFormats n := (formSchedule F τ pos j).1.1

/-- The ladder ends with a Drop, which leads to `n` forms in `n` variables. -/
theorem formFormat_last (pos : 1 ≤ n) : formFormat F τ n (formLadder F τ n).L = (n, n) := by
  obtain ⟨j, last⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos pos (formPeriod_pos (τ := τ) (n := n)))
  have mem := (mem_formFormats (k := (formFormat F τ n j).1) (v := (formFormat F τ n j).2)).1 (formFormat_mem F τ pos j)
  have drops := (formSchedule F τ pos j).2
  rw [Nat.succ_div_of_dvd (last ▸ Nat.dvd_mul_left ..)] at drops
  obtain ⟨few, many⟩ : RestrictsAt n (formFormat F τ n j).1 (formFormat F τ n j).2 := by
    by_contra no
    rw [ite_eq_right no] at drops
    omega
  rw [show (formLadder F τ n).L = j + 1 from last, formFormat, formStep, ite_eq_right few.not_gt, ite_eq_right many.not_ge,
    Prod.mk.injEq]
  omega

/-! ## The conditions -/

/-- Each level keeps the bound on the rank, and a Drop lowers it. -/
theorem formStep_steers (pos : 1 ≤ n) (mem : (k, v) ∈ formFormats n) (t : ℕ) :
    (formStep F τ n k v).2.Steers (FormRankAtMost t) (FormRankAtMost (t - if RestrictsAt n k v then 1 else 0)) := by
  rw [mem_formFormats] at mem
  by_cases cuts : n < k
  · rw [formStep, ite_eq_left cuts, ite_eq_right (show ¬RestrictsAt n k v by unfold RestrictsAt; omega)]
    exact cut_steers (by omega)
  by_cases grows : v ≤ 2 * n
  · rw [formStep, ite_eq_right cuts, ite_eq_left grows, ite_eq_right (show ¬RestrictsAt n k v by unfold RestrictsAt; omega)]
    exact newVariable_steers.andThen (cut_steers (by have := τ.le_gain v; omega))
  · rw [formStep, ite_eq_right cuts, ite_eq_right grows, ite_eq_left (show RestrictsAt n k v by unfold RestrictsAt; omega)]
    exact restrict_steers

/-- The conditions on a ladder, given the preimage samplers, which `Forms/Feasible` puts together. -/
theorem formLadder_valid (five : 5 ≤ n) {size : ℕ} (sampling : ∀ j < (formLadder F τ n).L,
    (formStep F τ n (formFormat F τ n j).1 (formFormat F τ n j).2).2.HasPreimageSampler (unif _) (unif _)
      (1 / F.q ^ n) size) :
    (formLadder F τ n).Valid (1 / F.q ^ n) (1 / F.q ^ n) size where
  one_le := Nat.mul_pos (by omega) formPeriod_pos
  erases _ _ := maskForms_erases
  invariant _ _ := maskForms_invariant
  mask_live j _ g _ _ := maskForms_live (t := n - j / formPeriod τ n) g
  top := ⟨rfl, fun _ mem => by
    obtain ⟨f : Fin n → Form F τ n, rfl⟩ := mem_support_law.1 mem
    show FormRankAtMost (n - 0 / formPeriod τ n) f (unitVector 0)
    rw [Nat.zero_div]
    exact ⟨unitVector_ne_zero (by omega), rank_le_height _⟩⟩
  correct_child j _ := by
    have steers := formStep_steers (F := F) (τ := τ) (k := (formFormat F τ n j).1)
      (v := (formFormat F τ n j).2) (by omega) (formFormat_mem F τ (by omega : 1 ≤ n) j) (n - j / formPeriod τ n)
    rwa [Nat.sub_sub, ← (formSchedule F τ (by omega) j).2] at steers
  preimage_sampling := sampling
  read := by
    have bottom : n - n * formPeriod τ n / formPeriod τ n = 0 := by
      rw [Nat.mul_div_cancel _ formPeriod_pos, Nat.sub_self]
    refine ⟨fun _ _ live => ?_, pr_bilinear_dependent_le ?_, F.inv_pow_le_half (by omega)⟩
    · exact (SumHas.map (P := fun f : Form F τ _ => f.bilinear.rank ≤ _) (P' := (· = 0)) live Form.bilinearₗ fun _ le =>
        rank_eq_zero_iff.1 (Nat.le_zero.1 (le.trans_eq bottom))).dependent
    · have room := Nat.mul_le_mul_left n (show 4 ≤ n - 1 by omega)
      rw [formFormat_last (by omega)]
      dsimp only
      omega

/-! ## The counts -/

theorem formLadder_length_le (pos : 1 ≤ n) : (formLadder F τ n).L ≤ 7 * n ^ 3 := by
  have cuts : ∑ v ∈ Icc n (2 * n), τ.gain v ≤ 2 * n * (3 * n) :=
    (sum_le_card_nsmul _ _ (3 * n) fun v mem => (τ.gain_le v).trans (by have := mem_Icc.1 mem; omega)).trans
      (Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega))
  calc (formLadder F τ n).L
    _ ≤ n * (2 * n * (3 * n) + n * n) := Nat.mul_le_mul_left n (Nat.add_le_add cuts (Nat.mul_pos pos pos))
    _ = 7 * n ^ 3 := by ring

/-- A Drop has `2 n + 1` children, and every other level has `q + 1`. -/
theorem formStep_children_le (mem : (k, v) ∈ formFormats n) :
    Fintype.card (formStep F τ n k v).2.Child ≤ F.q + 1 + (2 * n + 1) * if RestrictsAt n k v then 1 else 0 := by
  rw [mem_formFormats] at mem
  by_cases cuts : n < k
  · rw [formStep, ite_eq_left cuts]
    exact show Fintype.card (Ratio F) ≤ _ by simp
  by_cases grows : v ≤ 2 * n
  · rw [formStep, ite_eq_right cuts, ite_eq_left grows]
    exact show Fintype.card (Unit × Ratio F) ≤ _ by simp
  · rw [formStep, ite_eq_right cuts, ite_eq_right grows, ite_eq_left (show RestrictsAt n k v by unfold RestrictsAt; omega)]
    exact (Fintype.card_fin _).trans_le (by omega)

theorem formLadder_children_le (pos : 1 ≤ n) :
    (formLadder F τ n).D ≤ (F.q + 1) * (formLadder F τ n).L + (2 * n + 1) * n := by
  have upTo (L : ℕ) : ∑ j ∈ range L, Fintype.card ((formLadder F τ n).move j).Child ≤
      (F.q + 1) * L + (2 * n + 1) * (L / formPeriod τ n) := by
    induction L with
    | zero => exact Nat.zero_le _
    | succ L ih =>
      rw [sum_range_succ, (formSchedule F τ pos L).2]
      exact (Nat.add_le_add ih (formStep_children_le (k := (formFormat F τ n L).1) (v := (formFormat F τ n L).2)
        (formFormat_mem F τ pos L))).trans_eq (by ring)
  have all := upTo (n * formPeriod τ n)
  rwa [Nat.mul_div_cancel _ formPeriod_pos, sum_range] at all

/-- The formats stay small, even for `n = 0`. -/
theorem formFormat_le (j : ℕ) : (formFormat F τ n j).1 ≤ 3 * n + 1 ∧ (formFormat F τ n j).2 ≤ 3 * n + 1 := by
  induction j with
  | zero => exact ⟨show n ≤ _ by omega, show n ≤ _ by omega⟩
  | succ j ih =>
    have := τ.gain_le (formFormat F τ n j).2
    rw [formFormat, formStep]
    split_ifs <;> dsimp only <;> omega

end TensorIsomorphism
