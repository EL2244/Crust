import BackdooredHashes.Round.Loss
import BackdooredHashes.Round.Product
import BackdooredHashes.Round.Reprogramming
import BackdooredHashes.Round.Answer

/-!
# A round costs little

Sections 2.4 and 8.3. We bound the total cost of a chain reaction before it starts, by a potential that drops, on
average, by at least the cost of each position that is fixed. Just after an answer the potential is small, because no
bit of the other table is predictable. The number of positions that are fixed does not enter.
-/

noncomputable section
namespace BackdooredHashes
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] (P : Parameters)

/-- The loss from `σ` on is at most the potential. The potential mentions two more laws: `X₀` is the first table without
the condition that the answer imposed, and `Z` is the second table without the reprogrammed bits. -/
def PotentialPays (σ : State I) (S : Finset I) : Prop :=
  ∀ (X₀ Z : Source I) (k : ℝ), Dominated σ.X X₀ k → σ.Y.support ⊆ Z.support →
    loss P σ S ≤ 3 * P.η * S.card + productTerm P S.card σ.X Z σ.U + k * drift P X₀ σ.Y Z σ.U S

variable {σ : State I} {S : Finset I} {j : I} {X₀ Z : Source I} {k : ℝ}

omit [Fintype I] [DecidableEq I] in
/-- The cost `aⱼ² bⱼ²` splits into `aⱼ² b̃ⱼ²` and `(bⱼ - b̃ⱼ)²`, and Pinsker's inequality bounds the second part. -/
theorem cost_split (within : σ.Y.support ⊆ Z.support) (j : I) :
    σ.xorBias j ^ 2 / P.c ≤
      2 / P.c * (bias σ.X j * bias Z j) ^ 2 + (P.η⁻¹ - 1) * klDiv (symbol P.η σ.Y j) (symbol P.η Z j) := by
  have nonneg := klDiv_nonneg (support_symbol_mono P.η within j)
  have pinsker := sq_bias_sub_le_klDiv P.η_nonneg P.η_le_one within j
  set K := klDiv (symbol P.η σ.Y j) (symbol P.η Z j)
  have kept : 1 / 2 ≤ (1 - P.η) ^ 2 := by linarith [P.η_le, sq_nonneg P.η]
  have bounded : bias σ.X j ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_bias_le_one σ.X j)
  have split : σ.xorBias j ^ 2 ≤ 2 * (bias σ.X j * bias Z j) ^ 2 + 8 * K := by
    rw [State.xorBias]
    linarith [sq_nonneg (bias σ.X j * (bias σ.Y j - 2 * bias Z j)),
      mul_le_mul_of_nonneg_right bounded (sq_nonneg (bias σ.Y j - bias Z j)),
      mul_le_mul_of_nonneg_right kept (sq_nonneg (bias σ.Y j - bias Z j))]
  have rate : 8 / P.c ≤ P.η⁻¹ - 1 := by
    rw [show P.η⁻¹ - 1 = (1 - P.η) / P.η by field_simp, div_le_div_iff₀ P.c_pos P.η_pos, Parameters.c]
    linarith [P.η_pos, P.η_le_ε, mul_le_mul_of_nonneg_right P.η_le P.ε_pos.le]
  calc _ ≤ (2 * (bias σ.X j * bias Z j) ^ 2 + 8 * K) / P.c := by gcongr
    _ = 2 / P.c * (bias σ.X j * bias Z j) ^ 2 + 8 / P.c * K := by ring
    _ ≤ _ := by gcongr

/-- Fixing a position that has not been read. The product term pays for `aⱼ² b̃ⱼ²`, and the drift pays for the
difference between `bⱼ` and `b̃ⱼ`. -/
theorem pays_unread (later : ∀ s, PotentialPays P (σ.fix j s) S) (hj : j ∈ σ.U) (unread : j ∉ S)
    (below : Dominated σ.X X₀ k) (within : σ.Y.support ⊆ Z.support) (low : productTerm P S.card σ.X Z σ.U ≤ 1) :
    σ.xorBias j ^ 2 / P.c + (σ.meanUnread P j fun s => loss P (σ.fix j s) S) ≤
      3 * P.η * S.card + productTerm P S.card σ.X Z σ.U + k * drift P X₀ σ.Y Z σ.U S := by
  have k0 := zero_le_one.trans below.one_le
  have step := (symbol P.η σ.X j).ex_mono_support fun u hu => (symbol P.η σ.Y j).ex_mono_support fun w hw =>
    later (u, w) _ _ _ (below.fix hu) (support_restrict_mono within hw)
  have product := productTerm_fix P S.card σ.X Z within hj low
  have answer := ex_factor_fix (X := σ.X) (X₀ := X₀) (j := j) P.η_nonneg P.η_le_one k0 fun u =>
    (symbol P.η σ.Y j).const_le_ex_support fun w hw =>
      drift_nonneg P (restrict X₀ j u) (σ.U.erase j) S (support_restrict_mono within hw)
  have reprogramming := mul_le_mul_of_nonneg_left (drift_fix P X₀ within hj unread) k0
  have enough := mul_le_mul_of_nonneg_right below.one_le
    (mul_nonneg (inv_nonneg.2 P.η_nonneg) (klDiv_nonneg (support_symbol_mono P.η within j)))
  refine (add_le_add (cost_split P within j) step).trans ?_
  simp only [State.fix, Law.ex_add, Law.ex_const, Law.ex_const_mul]
  linarith

/-- Fixing a position at which `b` has been read. The cost is at most `3 η + bⱼ² / η`. The first part was set aside for
this position, and the drift pays for the second. -/
theorem pays_read (later : ∀ s, PotentialPays P (σ.fix j s) (S.erase j)) (hj : j ∈ σ.U) (read : j ∈ S)
    (few : S.card ≤ P.n) (below : Dominated σ.X X₀ k) (within : σ.Y.support ⊆ Z.support)
    (low : drift P X₀ σ.Y Z σ.U S ≤ 1) (b : Bit) :
    2 * P.η + |σ.xorBias j| + (σ.meanRead P j b fun s => loss P (σ.fix j s) (S.erase j)) ≤
      3 * P.η * S.card + productTerm P S.card σ.X Z σ.U + k * drift P X₀ σ.Y Z σ.U S := by
  have k0 := zero_le_one.trans below.one_le
  have still (w) : (restrict σ.Y j (some w)).support ⊆ Z.support := (σ.Y.support_cond_subset _).trans within
  have step := (σ.meanRead_le_reprogrammed P j b (fun s => loss_nonneg P (σ.fix j s) (S.erase j))
    fun s => loss_le_one P _ (card_erase_le.trans few)).trans <| add_le_add le_rfl <| σ.X.ex_mono_support fun x hx =>
      later (some (x j), some (x j + b)) _ _ _ (below.reveal hx) (still _)
  have product := productTerm_reveal P (S.erase j).card σ.X Z hj
  have answer := ex_factor_reveal (X := σ.X) (X₀ := X₀) (j := j) k0 fun u =>
    drift_nonneg P (restrict X₀ j (some u)) (σ.U.erase j) (S.erase j) (still (u + b))
  have reprogramming := mul_le_mul_of_nonneg_left (drift_reprogram P X₀ within hj read low b) k0
  have enough := mul_le_mul_of_nonneg_right below.one_le (mul_nonneg (inv_nonneg.2 P.η_nonneg) (sq_nonneg (bias σ.Y j)))
  have square : 2 * |bias σ.Y j| - P.η ≤ P.η⁻¹ * bias σ.Y j ^ 2 := by
    rw [← div_eq_inv_mul, le_div_iff₀ P.η_pos]
    linarith [sq_nonneg (|bias σ.Y j| - P.η), sq_abs (bias σ.Y j)]
  refine (add_le_add le_rfl step).trans ?_
  simp only [State.fix, Law.ex_add, Law.ex_const, ← card_erase_add_one read, Nat.cast_succ]
  linarith [σ.abs_xorBias_le j]

/-- **The potential pays for the whole chain reaction.** -/
theorem potential_pays (σ : State I) (few : S.card ≤ P.n) : PotentialPays P σ S := by
  have reserve (S : Finset I) : 0 ≤ 3 * P.η * S.card := by positivity
  induction σ using State.chain_induction (I := I) P generalizing S with
  | ended σ h =>
    intro X₀ Z k below within
    linarith [loss_of_none h S, productTerm_nonneg P S.card σ.X Z σ.U,
      mul_nonneg (zero_le_one.trans below.one_le) (drift_nonneg P X₀ σ.U S within)]
  | fixing σ j h ih =>
    intro X₀ Z k below within
    have drift0 := drift_nonneg P X₀ σ.U S within
    have := mul_le_mul_of_nonneg_right below.one_le drift0
    have := productTerm_nonneg P S.card σ.X Z σ.U
    have := reserve S
    -- There is nothing to prove unless the potential is below `1`.
    rw [loss_of_some h, min_le_iff, or_iff_not_imp_left, not_le, stepLoss]
    intro low
    split_ifs with read
    · have each := pays_read P (fun s => ih s (card_erase_le.trans few)) (State.mem_of_next h) read few below within
        (by linarith)
      exact add_le_of_le_sub_left (max_le (by linarith [each 0]) (by linarith [each 1]))
    · rw [erase_eq_of_notMem read]
      exact pays_unread P (fun s => ih s few) (State.mem_of_next h) read below within (by linarith)

/-- Between rounds, no bit is predictable and both deficiencies are at most `n`. -/
structure State.Calm (σ : State I) : Prop where
  unpredictable : ∀ j ∈ σ.U, extrinsic P.η σ.X σ.U j ≤ P.θ ∧ extrinsic P.η σ.Y σ.U j ≤ P.θ
  deficiency_le : deficiency σ.X σ.U ≤ P.n ∧ deficiency σ.Y σ.U ≤ P.n

/-- Just after an answer about `x`, the table `y` is untouched. So we may start the potential with `Z = Y`, and with the
old `X` as `X₀`. -/
theorem loss_round_aboutX (calm : σ.Calm P) (free : S ⊆ σ.U) (few : S.card ≤ P.n) (f : (I → Bit) → Bit) :
    ((σ.answer (.aboutX f)).ex fun a => loss P a.2 S) ≤ 3 * P.η * S.card + 19 * P.η := by
  have each (x) (hx : x ∈ σ.X.support) : loss P { σ with X := σ.X.cond (f · = f x) } S ≤ 3 * P.η * S.card +
      15 / 2 * P.η / P.n * deficiency (σ.X.cond (f · = f x)) σ.U + (σ.X.pr (f · = f x))⁻¹ * (2 * P.η) :=
    (potential_pays P { σ with X := σ.X.cond (f · = f x) } few σ.X σ.Y _ (dominated_cond (Law.pr_fiber_pos f hx))
      (Subset.refl _)).trans <| add_le_add
        (add_le_add le_rfl (productTerm_le P _ _ few fun j hj => (calm.unpredictable j hj).2))
        (mul_le_mul_of_nonneg_left (drift_le P σ.X few fun j hj => calm.unpredictable j (free hj))
          (inv_nonneg.2 (σ.X.pr_nonneg _)))
  have deficient : (σ.X.ex fun x => deficiency (σ.X.cond (f · = f x)) σ.U) ≤ 2 * P.n := by
    linarith [deficiency_answer σ.X f σ.U, calm.deficiency_le.1, P.one_le_n]
  have answers := ex_inv_pr_answer_le σ.X f
  refine (σ.X.ex_mono_support each).trans ?_
  rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]
  calc _ ≤ 3 * P.η * S.card + 15 / 2 * P.η / P.n * (2 * P.n) + 2 * (2 * P.η) := by gcongr
    _ = _ := by field_simp; ring

/-- **The cost of a round** is at most `19 η`, whichever backdoor is asked. -/
theorem loss_round (calm : σ.Calm P) (free : S ⊆ σ.U) (few : S.card ≤ P.n) (f : Question I) :
    ((σ.answer f).ex fun a => loss P a.2 S) ≤ 3 * P.η * S.card + 19 * P.η := by
  obtain f | f := f
  · exact loss_round_aboutX P calm free few f
  · have swapped : σ.swap.Calm P := ⟨fun j hj => (calm.unpredictable j hj).symm, calm.deficiency_le.symm⟩
    exact (σ.Y.ex_congr fun y => (loss_swap P _ S).symm).trans_le (loss_round_aboutX P swapped free few f)

end BackdooredHashes
