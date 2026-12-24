import LovaszSchrijver.Cells.System

/-!
# Matrix scaling (Lemma 4.6)

Give the columns of a nonnegative matrix weights `π`. Each row `i` has a demand `δ i`, which it shares out among the
columns in proportion to its weighted entries. We look for weights under which no column carries a load above 1.

They are the limit of Sinkhorn's iteration, which starts from `π = 1` and keeps dividing the weight of each overloaded
column by its load. A column that has once been lowered stays fully loaded, so few columns are ever lowered, and `π` is
exactly 1 on the others. The removal lemma will need that.
-/

noncomputable section

namespace LSLowerBound
open Finset Filter Topology

namespace Sinkhorn
variable {I Y : Type} [Fintype Y] (rows : Finset I) (δ : I → ℝ) (a : I → Y → ℝ)

/-- The total demand that the column `y` carries. -/
def load (π : Y → ℝ) (y : Y) : ℝ := ∑ i ∈ rows, δ i * (a i y * π y / ∑ y', a i y' * π y')

/-- The weights after `t` rounds. -/
def weight : ℕ → Y → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun y => weight t y / max 1 (load rows δ a (weight t) y)

theorem weight_pos (t : ℕ) (y : Y) : 0 < weight rows δ a t y := by
  induction t with
  | zero => exact one_pos
  | succ t ih => exact div_pos ih (lt_max_of_lt_left one_pos)

theorem weight_antitone (y : Y) : Antitone (weight rows δ a · y) :=
  antitone_nat_of_succ_le fun t => div_le_self (weight_pos rows δ a t y).le (le_max_left _ _)

theorem weight_succ_mul (t : ℕ) (y : Y) :
    weight rows δ a (t + 1) y * max 1 (load rows δ a (weight rows δ a t) y) = weight rows δ a t y :=
  div_mul_cancel₀ _ (lt_max_of_lt_left one_pos).ne'

variable {δ a} {π π' : Y → ℝ}

theorem sum_load_le (hδ : ∀ i, 0 ≤ δ i) (π : Y → ℝ) : ∑ y, load rows δ a π y ≤ ∑ i ∈ rows, δ i := by
  unfold load
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum, ← sum_div]
  exact mul_le_of_le_one_right (hδ i) (div_self_le_one _)

theorem entry_le_sum (ha : ∀ i y, 0 ≤ a i y) (hπ : ∀ y, 0 ≤ π y) (i : I) (y : Y) : a i y * π y ≤ ∑ y', a i y' * π y' :=
  single_le_sum (f := fun y => a i y * π y) (fun y _ => mul_nonneg (ha i y) (hπ y)) (mem_univ y)

theorem load_nonneg (hδ : ∀ i, 0 ≤ δ i) (ha : ∀ i y, 0 ≤ a i y) (hπ : ∀ y, 0 ≤ π y) (y : Y) : 0 ≤ load rows δ a π y :=
  sum_nonneg fun i _ => mul_nonneg (hδ i) <|
    div_nonneg (mul_nonneg (ha i y) (hπ y)) (sum_nonneg fun y _ => mul_nonneg (ha i y) (hπ y))

/-- When weights are lowered, the load of a column falls by no larger a factor than its own weight. -/
theorem load_mul_le (hδ : ∀ i, 0 ≤ δ i) (ha : ∀ i y, 0 ≤ a i y) (hπ' : ∀ y, 0 ≤ π' y) (le : ∀ y, π' y ≤ π y) (y : Y) :
    π' y * load rows δ a π y ≤ π y * load rows δ a π' y := by
  simp only [load, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have entry := mul_nonneg (ha i y) (hπ' y)
  have shares : a i y * π' y / ∑ y', a i y' * π y' ≤ a i y * π' y / ∑ y', a i y' * π' y' := by
    rcases entry.eq_or_lt with zero | pos
    · simp [← zero]
    · exact div_le_div_of_nonneg_left entry (pos.trans_le (entry_le_sum ha hπ' i y))
        (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le y) (ha i y))
  have := mul_le_mul_of_nonneg_left shares (mul_nonneg (hδ i) ((hπ' y).trans (le y)))
  exact le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

/-- A column that has been lowered stays fully loaded. -/
theorem one_le_load (hδ : ∀ i, 0 ≤ δ i) (ha : ∀ i y, 0 ≤ a i y) {t : ℕ} {y : Y} (lowered : weight rows δ a t y < 1) :
    1 ≤ load rows δ a (weight rows δ a t) y := by
  induction t with
  | zero => exact absurd lowered (lt_irrefl _)
  | succ t ih =>
    have step := weight_succ_mul rows δ a t y
    have full : 1 ≤ load rows δ a (weight rows δ a t) y := by
      refine (le_total _ _).elim id fun light => ih ?_
      rwa [← step, max_eq_left light, mul_one]
    have := load_mul_le rows hδ ha (fun y => (weight_pos rows δ a (t + 1) y).le)
      (fun y => weight_antitone rows δ a y t.le_succ) y
    rw [max_eq_right full] at step
    rw [step] at this
    exact (le_mul_iff_one_le_right (weight_pos rows δ a t y)).1 this

/-- The load of a column is continuous in the weights, as long as its own weight is positive. -/
theorem tendsto_load (ha : ∀ i y, 0 ≤ a i y) {w : ℕ → Y → ℝ} (lim : ∀ y, Tendsto (w · y) atTop (𝓝 (π y)))
    (hπ : ∀ y, 0 ≤ π y) {y : Y} (pos : 0 < π y) :
    Tendsto (fun t => load rows δ a (w t) y) atTop (𝓝 (load rows δ a π y)) := by
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  rcases (ha i y).eq_or_lt with zero | entry
  · simp only [← zero, zero_mul, zero_div]
    exact tendsto_const_nhds
  · exact ((lim y).const_mul _).div (tendsto_finsetSum _ fun y _ => (lim y).const_mul _)
      ((mul_pos entry pos).trans_le (entry_le_sum ha hπ i y)).ne'

/-- No column need be overloaded, and the number of columns that are lowered is at most the total demand. -/
theorem exists_weight (hδ : ∀ i, 0 ≤ δ i) (ha : ∀ i y, 0 ≤ a i y) :
    ∃ π : Y → ℝ, (∀ y, 0 ≤ π y) ∧ (∀ y, π y ≤ 1) ∧ #{y | π y ≠ 1} ≤ ∑ i ∈ rows, δ i ∧ ∀ y, load rows δ a π y ≤ 1 := by
  have nonneg (t : ℕ) (y : Y) := (weight_pos rows δ a t y).le
  obtain ⟨π, lim⟩ : ∃ π : Y → ℝ, ∀ y, Tendsto (weight rows δ a · y) atTop (𝓝 (π y)) :=
    ⟨_, fun y => tendsto_atTop_ciInf (weight_antitone rows δ a y) ⟨0, Set.forall_mem_range.2 (nonneg · y)⟩⟩
  have π0 (y : Y) : 0 ≤ π y := ge_of_tendsto' (lim y) (nonneg · y)
  have π1 (y : Y) : π y ≤ 1 := le_of_tendsto' (lim y) fun t => weight_antitone rows δ a y t.zero_le
  refine ⟨π, π0, π1, ?_, fun y => ?_⟩
  · -- At some round, all the columns that will ever be lowered have been.
    obtain ⟨t, lowered⟩ := (eventually_all.2 fun y : {y // π y ≠ 1} =>
      (lim y).eventually (gt_mem_nhds ((π1 y).lt_of_ne y.2))).exists
    refine le_trans ?_ (sum_load_le (a := a) rows hδ (weight rows δ a t))
    rw [← sum_boole]
    refine sum_le_sum fun y _ => ?_
    split_ifs with hy
    · exact one_le_load rows hδ ha (lowered ⟨y, hy⟩)
    · exact load_nonneg rows hδ ha (nonneg t) y
  · rcases (π0 y).eq_or_lt with zero | pos
    · simp [load, ← zero]
    refine (mul_le_iff_le_one_right pos).1 <| le_of_tendsto_of_tendsto'
      (((lim y).comp (tendsto_add_atTop_nat 1)).mul (tendsto_load rows ha lim π0 pos)) (lim y) fun t => ?_
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (nonneg (t + 1) y)).trans (weight_succ_mul rows δ a t y).le

end Sinkhorn

variable {Y : Type} [Finite Y] [Nonempty Y]

/-- **Scaling.** One weight, which is 1 almost everywhere, balances all the functions of a family. The matrix has a row
for each function and each possible cell. -/
theorem exists_balancing_weight (R : Law (Law Y)) {A : Type} [Fintype A] (f : A → Y → ℝ) (M : A → ℝ)
    (hf : ∀ a y, 0 ≤ f a y) (hM : ∀ a, 0 < M a) :
    ∃ π : Y → ℝ, (∀ y, 0 ≤ π y) ∧ (∀ y, π y ≤ 1) ∧ (unif Y).pr (π · ≠ 1) ≤ ∑ a, 1 / M a ∧
      ∀ a, Balanced R (M a) fun y => f a y * π y := by
  have := Fintype.ofFinite Y
  have size : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  let δ (i : A × Law Y) : ℝ := Fintype.card Y / M i.1 * R.mass i.2
  let matrix (i : A × Law Y) (y : Y) : ℝ := i.2.mass y * f i.1 y
  have hδ (i) : 0 ≤ δ i := mul_nonneg (div_pos size (hM _)).le (R.mass_nonneg _)
  have entries (i y) : 0 ≤ matrix i y := mul_nonneg (Law.mass_nonneg _ _) (hf _ _)
  obtain ⟨π, π0, π1, few, light⟩ := Sinkhorn.exists_weight (univ ×ˢ R.support) hδ entries
  refine ⟨π, π0, π1, ?_, fun a g hg => ?_⟩
  · rw [pr_unif, div_le_iff₀ size, sum_mul]
    refine few.trans ((sum_product _ _ _).trans (sum_congr rfl fun a _ => ?_)).le
    simp only [δ, ← mul_sum, R.sum_support_mass]
    ring
  · let load (a : A) := Sinkhorn.load R.support (fun C => δ (a, C)) (fun C => matrix (a, C)) π
    have le_one (y : Y) : load a y ≤ 1 :=
      (single_le_sum (f := (load · y)) (fun a _ => Sinkhorn.load_nonneg _ (fun _ => hδ _) (fun _ => entries _) π0 y)
        (mem_univ a)).trans ((sum_product _ _ _).ge.trans (light y))
    calc _ = M a * (unif Y).ex fun y => load a y * g y := by
          rw [R.ex_eq_sum_support, ex_unif]
          simp only [load, Sinkhorn.load, sum_mul]
          rw [sum_comm, sum_div, mul_sum]
          refine sum_congr rfl fun C _ => ?_
          simp only [C.ex_eq_sum_mass, matrix, δ, mul_assoc]
          generalize ∑ y, C.mass y * (f a y * π y) = mean
          simp only [sum_div, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          have := (hM a).ne'
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Law.ex_mono _ fun y => mul_le_of_le_one_left (hg y) (le_one y)) (hM a).le

/-- A balanced function is flat on almost every cell, by Markov's inequality. -/
theorem FewSpikes.flat {R : Law (Law Y)} (h : FewSpikes R) {M : ℝ} (hM : 7 ≤ M) {v : Y → ℝ} (hv : ∀ y, 0 ≤ v y)
    (balanced : Balanced R M v) : (R.pr fun C => ¬Flat M C v) ≤ 1 / M := by
  have pos : 0 < M := by linarith
  have few := h v M (M ^ 4) hv pos (by positivity) balanced
  rw [show M * (M ^ 4) ^ 11 = M ^ 45 by ring] at few
  calc _ ≤ R.ex fun C => M * (spikes C v (M ^ 45) / C.ex v) := by
        refine R.pr_le_ex (fun C => mul_nonneg pos.le (div_nonneg ?_ (C.ex_nonneg v hv))) fun C spiky => ?_
        · exact C.ex_nonneg _ fun y => by split_ifs <;> simp [hv y]
        have le : spikes C v (M ^ 45) ≤ C.ex v := C.ex_mono fun y => by split_ifs <;> simp [hv y]
        have lt := (div_lt_iff₀' pos).1 (not_le.1 spiky)
        rw [← mul_div_assoc, one_le_div (by nlinarith)]
        exact lt.le
    _ ≤ M * (7 * M / M ^ 4) := by rw [Law.ex_const_mul]; exact mul_le_mul_of_nonneg_left few pos.le
    _ ≤ M * (M * M / M ^ 4) := by gcongr
    _ = 1 / M := by field_simp

end LSLowerBound
