import SearchToDecision.Short.PairTest

/-!
# A hybrid argument over the columns (Section 2.1, and Step 1 in Section 5)

The test behaves differently when no column is unrelated than when every column is. So for some `w` it notices the difference
between `w` unrelated columns and `w + 1`. By resampling `w` columns ourselves, we get a test that is sensitive to a single
unrelated column.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

namespace Short
open MonomialMap
variable {F ρ ι : Type} [DecidableEq ι]

/-- `Y` with the columns in `W` taken from `R`. -/
def splice (W : Finset ι) (R Y : Matrix ρ ι F) : Matrix ρ ι F := of fun r => W.piecewise (R r) (Y r)

@[simp] theorem splice_apply (W : Finset ι) (R Y : Matrix ρ ι F) (r j) : splice W R Y r j = if j ∈ W then R r j else Y r j := rfl

variable [Field F] [Fintype F] [Fintype ρ] [Fintype ι] (δ : Matrix ρ ι F → Matrix ρ ι F → ℝ) (W : Finset ι)

/-- The mean value of the test on two copies of a matrix, in which the columns `W` have been made unrelated. -/
def hybrid : ℝ := 𝔼 Y, 𝔼 R, δ (splice W R Y) Y

/-- By how much a single unrelated column lowers the mean value of the test. -/
def sensitivity [Nonempty ι] : ℝ := hybrid δ ∅ - 𝔼 c : ι, hybrid δ {c}

/-- The test that first resamples a random set of `|W|` columns of its first matrix. -/
def blur (Y V : Matrix ρ ι F) : ℝ := 𝔼 g : MonomialMap F ι, 𝔼 R, δ (splice W R (Y * g.matrix)) V

theorem hybrid_empty : hybrid δ ∅ = 𝔼 Y, δ Y Y := Law.ex_congr _ fun Y => by
  simp only [show ∀ R, splice ∅ R Y = Y from fun R => by ext; simp, Law.ex_const]

theorem hybrid_univ : hybrid δ .univ = 𝔼 Y, 𝔼 V, δ Y V := by
  simp only [hybrid, show ∀ R Y : Matrix ρ ι F, splice .univ R Y = R from fun R Y => by ext; simp]
  exact Law.ex_comm ..

theorem mean_mean_splice (f : Matrix ρ ι F → ℝ) : 𝔼 Y, 𝔼 R, f (splice W R Y) = 𝔼 Y, f Y :=
  (ex_unif_pair fun x : Matrix ρ ι F × Matrix ρ ι F => f (splice W x.2 x.1)).symm.trans <|
    mean_surjective (fun x : Matrix ρ ι F × Matrix ρ ι F => splice W x.2 x.1)
      (fun x y => Matrix.ext fun r j => by by_cases mem : j ∈ W <;> simp [mem]) (fun Y => ⟨(Y, Y), by ext; simp⟩) f

variable [DecidableEq ρ] {δ}

theorem IsPairTest.mean_splice (hδ : IsPairTest δ) {S : Matrix ρ ρ F} (hS : IsUnit S) (g : MonomialMap F ι) (Y V : Matrix ρ ι F) :
    𝔼 R, δ (splice W R (S * Y * g.matrix)) V = 𝔼 R, δ (splice (W.image g.perm) R Y) V := by
  rw [← mean_mul_unit g.isUnit_matrix, ← mean_unit_mul hS]
  refine Law.ex_congr _ fun R => .trans (congrArg (δ · V) ?_) (hδ.left hS g _ V)
  ext r j
  simp only [splice_apply, mul_matrix_apply]
  by_cases mem : j ∈ W <;> simp [Matrix.mul_apply, mem]

theorem IsPairTest.hybrid_image (hδ : IsPairTest δ) (π : Equiv.Perm ι) : hybrid δ (W.image π) = hybrid δ W := by
  let g : MonomialMap F ι := ⟨π, 1⟩
  refine .trans (Law.ex_congr _ fun Y => ?_) (mean_mul_unit g.isUnit_matrix _)
  have left := hδ.mean_splice W isUnit_one g Y Y
  have right := fun Z => hδ.right isUnit_one g Z Y
  simp only [Matrix.one_mul] at left right
  simp only [right]
  exact left.symm

/-- If few columns are left in common, a row operation makes them look unrelated too, provided that they are independent. -/
theorem IsPairTest.hybrid_le (hδ : IsPairTest δ) :
    hybrid δ W ≤ 𝔼 Y, 𝔼 V, δ Y V + 2 * ((card F : ℝ) ^ Wᶜ.card / (card F : ℝ) ^ card ρ) := by
  let common (Y : Matrix ρ ι F) : Matrix ρ (Wᶜ : Finset ι) F := Y.submatrix id Subtype.val
  let bad (Y : Matrix ρ ι F) : ℝ := if (common Y).rank ≠ card (Wᶜ : Finset ι) then 1 else 0
  have nonneg (Y) : 0 ≤ bad Y := by positivity
  have rare : 𝔼 Y, bad Y ≤ (card F : ℝ) ^ Wᶜ.card / (card F : ℝ) ^ card ρ := by
    have onto : common.Surjective := fun P =>
      ⟨of fun r j => if h : j ∈ Wᶜ then P r ⟨j, h⟩ else 0, Matrix.ext fun r j => dite_eq_left j.2⟩
    refine (mean_surjective common (fun _ _ => rfl) onto fun P => if P.rank ≠ card (Wᶜ : Finset ι) then 1 else 0).trans_le ?_
    rw [← Law.pr_eq, ← Fintype.card_coe Wᶜ]
    exact pr_rank_ne_card_width_le
  have compare (V Y : Matrix ρ ι F) : 𝔼 R, δ (splice W R V) V ≤ 𝔼 R, δ (splice W R Y) V + (bad V + bad Y) := by
    by_cases full : (common V).rank = card (Wᶜ : Finset ι) ∧ (common Y).rank = card (Wᶜ : Finset ι)
    · obtain ⟨S, hS, moves⟩ := exists_unit_mul_eq full.1 full.2
      have same (R) : splice W R (S * V) = splice W R Y := Matrix.ext fun r j =>
        ite_congr rfl (fun _ => rfl) fun out => congrFun₂ moves r ⟨j, Finset.mem_compl.2 out⟩
      have equal := hδ.mean_splice W hS 1 V V
      simp only [matrix_one, Matrix.mul_one, same, one_perm, Equiv.Perm.coe_one, Finset.image_id] at equal
      linarith [nonneg V, nonneg Y]
    · have one : bad V = 1 ∨ bad Y = 1 := (not_and_or.1 full).imp (ite_eq_left ·) (ite_eq_left ·)
      have high := (unif _).ex_le_const fun R => hδ.le_one (splice W R V) V
      have low := (unif _).const_le_ex fun R => hδ.nonneg (splice W R Y) V
      rcases one with one | one <;> linarith [nonneg V, nonneg Y]
  have total := (unif _).ex_mono fun V => (unif _).const_le_ex (compare V)
  simp only [Law.ex_add, Law.ex_const, fun V => mean_mean_splice W (δ · V)] at total
  rw [hybrid, Law.ex_comm _ _ δ]
  linarith

theorem IsPairTest.blur (hδ : IsPairTest δ) : IsPairTest (blur δ W) where
  nonneg _ _ := Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => hδ.nonneg _ _
  le_one _ _ := Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => hδ.le_one _ _
  left hS g Y V := by
    refine .trans (Law.ex_congr _ fun h => ?_) (mean_mul_left g _)
    rw [mul_matrix_mul, hδ.mean_splice W hS, ← hδ.mean_splice W isUnit_one, Matrix.one_mul]
  right hS g Y V := by simp only [Short.blur, hδ.right hS]

theorem IsPairTest.hybrid_blur (hδ : IsPairTest δ) (W' : Finset ι) :
    hybrid (Short.blur δ W) W' = 𝔼 g : MonomialMap F ι, hybrid δ (W.image g.perm ∪ W') := by
  simp only [hybrid, Short.blur, Law.ex_comm (unif (Matrix ρ ι F)) (unif (MonomialMap F ι))]
  refine Law.ex_congr _ fun g => Law.ex_congr _ fun Y =>
    .trans (Law.ex_congr _ fun R' => ?_) (mean_mean_splice (W.image g.perm) _)
  rw [← Matrix.one_mul (splice W' R' Y), hδ.mean_splice W isUnit_one]
  generalize W.image g.perm = U
  refine Law.ex_congr _ fun R => congrArg (δ · Y) (Matrix.ext fun r j => ?_)
  by_cases mem : j ∈ U <;> simp [mem]

variable [Nonempty ι]

theorem IsPairTest.sensitivity_blur (hδ : IsPairTest δ) :
    sensitivity (Short.blur δ W) = 𝔼 c : ι, (hybrid δ W - hybrid δ (insert c W)) := by
  simp only [sensitivity, hδ.hybrid_blur, Finset.union_empty, hδ.hybrid_image, Law.ex_sub, Law.ex_const, sub_right_inj]
  rw [Law.ex_comm]
  refine (Law.ex_congr _ fun g : MonomialMap F ι => ?_).trans (Law.ex_const _ _)
  rw [← ex_unif_equiv g.perm]
  refine Law.ex_congr _ fun c => ?_
  rw [← hδ.hybrid_image (insert c W) g.perm, Finset.image_insert, Finset.insert_eq, Finset.union_comm]

/-- One more unrelated column makes a difference only if it is not among those that were resampled. -/
theorem IsPairTest.card_mul_sensitivity_blur (hδ : IsPairTest δ) {c : ι} (new : c ∉ W) :
    card ι * sensitivity (Short.blur δ W) = (card ι - W.card) * (hybrid δ W - hybrid δ (insert c W)) := by
  have each (c' : ι) : hybrid δ W - hybrid δ (insert c' W) = if c' ∈ W then 0 else hybrid δ W - hybrid δ (insert c W) := by
    split
    · next mem => rw [Finset.insert_eq_of_mem mem, sub_self]
    · next out =>
      have fixed : Set.EqOn (Equiv.swap c c') id W := fun j (mem : j ∈ W) =>
        Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem mem new) (ne_of_mem_of_not_mem mem out)
      rw [← hδ.hybrid_image (insert c W) (.swap c c'), Finset.image_insert, Equiv.swap_apply_left, Finset.image_congr fixed,
        Finset.image_id]
  rw [hδ.sensitivity_blur, Law.ex_congr _ each, Law.ex_ite, pr_unif_mem]
  field_simp
  ring

/-- **The hybrid argument.** If making the columns `W` unrelated lowers the mean of a test, then some blurred test is
sensitive to one column. It is the more so if many columns are outside `W`. -/
theorem IsPairTest.exists_sensitive (hδ : IsPairTest δ) {m : ℕ} (room : W.card + m ≤ card ι + 1) :
    ∃ W₀, m * (hybrid δ ∅ - hybrid δ W) ≤ card ι ^ 2 * sensitivity (Short.blur δ W₀) := by
  obtain ⟨W₀, best⟩ := Finite.exists_max fun W => sensitivity (Short.blur δ W)
  have nonneg : 0 ≤ sensitivity (Short.blur δ W₀) := le_trans (by simp [hδ.sensitivity_blur]) (best .univ)
  suffices m * (hybrid δ ∅ - hybrid δ W) ≤ W.card * (card ι * sensitivity (Short.blur δ W₀)) from
    ⟨W₀, by grw [this, W.card_le_univ, sq, mul_assoc]⟩
  induction W using Finset.induction_on with
  | empty => simp
  | insert c W new ih =>
    rw [Finset.card_insert_of_notMem new] at room ⊢
    have step : m * (hybrid δ W - hybrid δ (insert c W)) ≤ card ι * sensitivity (Short.blur δ W₀) := by
      rcases le_total (hybrid δ W - hybrid δ (insert c W)) 0 with rises | falls
      · exact (mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg rises).trans (by positivity)
      · have outside : (m : ℝ) ≤ card ι - W.card := le_sub_iff_add_le'.2 (by norm_cast; omega)
        grw [outside, ← hδ.card_mul_sensitivity_blur W new, best W]
    push_cast
    linarith [ih (by omega)]

omit [DecidableEq ρ] [Nonempty ι] in
theorem estimates_blur [Bits F] {M : Machine F} [M.Fits ρ] [M.Fits ι] {s : ℝ}
    (hδ : M.Estimates (fun x : Matrix ρ ι F × Matrix ρ ι F => δ x.1 x.2) s) :
    M.Estimates (fun x : Matrix ρ ι F × Matrix ρ ι F => blur δ W x.1 x.2) (s + 1) := by
  refine .ex _ fun g => .ex _ fun R => ?_
  have input : M.Poly (fun x : Matrix ρ ι F × Matrix ρ ι F => x) 0 := .id
  have spliced : M.Poly (fun x : Matrix ρ ι F × Matrix ρ ι F => splice W R (x.1 * g.matrix)) 14 :=
    .of_entries (a := 12) fun r j =>
      (Machine.Poly.op (fun a b => if j ∈ W then a else b) (.const (R r j)) ((input.fst.mul (.const g.matrix)).entry r j)).mono
  exact hδ.comp (spliced.pair input.snd).computes

end Short

end SearchToDecision
