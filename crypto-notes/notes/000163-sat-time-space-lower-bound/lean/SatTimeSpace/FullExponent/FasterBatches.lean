import SatTimeSpace.FullExponent.Concatenation
import SatTimeSpace.SpeedupAndBatches.Lists
/-!
# Faster batches (Proposition 10.3)

Complementation on a concatenation of lists, and batch evaluation by such concatenations.
-/
namespace SatTimeSpace.Joining

open Lists
variable {c : ℚ} {W : Algorithm c}

/-- Quantify over the pairs of a string and an index. This is the paper's predicate P**. -/
theorem complement_on_pairs {γ η κ : ℚ} (hγ : 0 ≤ γ) (hη : 1 ≤ η) (enough : η ≤ γ * κ)
    (complement : Complement W γ) : JoinedComplement W η κ := by
  intro α _ _ g x u I Q hg hx hu hI hIx long hQ
  -- One case takes time at most the γ-th power of the length of the concatenation.
  have time : (fun p => η * (x p : ℚ)) ≼ fun p => γ * ((x p + u p : ℕ) : ℚ) :=
    list_time hγ enough long
  have onePair {Q : α → BitArray → ℕ → Prop} (accepted : NTime (fun z : α × BitArray × ℕ =>
      W.Correct (g z.1)) (fun z => Q z.1 z.2.1 z.2.2) fun z => η * (x z.1 : ℚ)) :=
    (on_subarray (ok := fun z : α × BitArray × ℕ => W.Correct (g z.1))
      (Q := fun z A => Q z.1 A (z.2.2 % 2 ^ x z.1)) (x := fun z => x z.1)
      (j := fun z => z.2.2 / 2 ^ x z.1) (Z := fun z => z.2.1) (n := fun z => η * (x z.1 : ℚ))
      (by pt) (by pt) (by pt) (le_mul hη _) (accepted.comp
        (φ := fun w : (α × BitArray × ℕ) × BitArray => (w.1.1, w.2, w.1.2.2 % 2 ^ x w.1.1))
        (by pt))).mono (time.comp (φ := fun z : α × BitArray × ℕ => z.1) (by pt))
  have inRange : PolyPred fun z : α × BitArray × ℕ => z.2.2 % 2 ^ x z.1 < I z.1 := by pt
  have allPairs := complement α g (fun p => x p + u p) (fun p => 2 ^ (x p + u p))
    (fun p Z t => ¬ t % 2 ^ x p < I p ∨ Q p (subarray (x p) (t / 2 ^ x p) Z) (t % 2 ^ x p))
    hg (by pt) (by pt) (fun _ => le_rfl)
    ⟨(NTime.test inRange.not).or (onePair hQ.1),
      ((NTime.test inRange).and (onePair (Q := fun p A i => ¬ Q p A i) hQ.2)).iff fun z => by
        rw [not_or, not_not]⟩
  refine allPairs.iff fun z => and_congr_right fun _ => ⟨fun all t ht => ?_, fun all j hj i hi => ?_⟩
  · exact imp_iff_not_or.1 (all _ (string_lt ht) _)
  · have inside := hi.trans_le (hIx _)
    have := all _ (position_lt hj inside)
    rw [(position_div_mod j inside).1, (position_div_mod j inside).2] at this
    exact this.resolve_left fun outside => outside hi

/-- The computation in place `i` of list `j` of sequence `k`. The last of the `H` computations is
repeated to fill the remaining places. -/
def place (x u H k j i : ℕ) : ℕ := min ((k * 2 ^ u + j) * 2 ^ x + i) (H - 1)

/-- Sequence `k` has been copied into `B`, as 2^u lists of 2^x rows of size `Z`, and all its rows are
`Correct`. -/
def SequenceCorrect {τ : Type} [Enc τ] [Data τ] (Correct : τ → Prop) (inst : ℕ → τ)
    (x u Z H k : ℕ) (B : BitArray) : Prop :=
  (∀ j < 2 ^ u, ∀ i < 2 ^ x, sz (inst (place x u H k j i)) ≤ Z ∧
    (subarray (rowDepth x Z) j B).row Z i = inst (place x u H k j i)) ∧
  B.logLength = rowDepth x Z + u ∧
    ∀ j < 2 ^ u, ∀ i < 2 ^ x, Correct ((subarray (rowDepth x Z) j B).row Z i)

/-- All results are correct if and only if each of 2^R sequences is. -/
theorem sequences_iff {τ : Type} [Enc τ] [Data τ] (Correct : τ → Prop) (inst : ℕ → τ)
    {R x u Z H : ℕ} (few : H ≤ 2 ^ (x + (u + R))) :
    (∀ t < H, sz (inst t) ≤ Z ∧ Correct (inst t)) ↔ H = 0 ∨ ∀ k < 2 ^ R,
      ∃ B : BitArray, B.logLength = rowDepth x Z + u ∧ SequenceCorrect Correct inst x u Z H k B := by
  constructor
  · refine fun all => or_iff_not_imp_left.2 fun nonempty k _ => ?_
    have each (j i) := all (place x u H k j i) (by unfold place; omega)
    obtain ⟨B, length, rows⟩ := exists_concatenation (rowDepth x Z) u
      (fun j A => ∀ i < 2 ^ x, A.row Z i = inst (place x u H k j i)) fun j _ =>
      BitArray.exists_rows (fun i => inst (place x u H k j i)) x Z (2 ^ x)
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) fun i _ => (each j i).1
    exact ⟨B, length, fun j hj i hi => ⟨(each j i).1, rows j hj i hi⟩, length,
      fun j hj i hi => by rw [rows j hj i hi]; exact (each j i).2⟩
  · intro sequences t ht
    obtain ⟨B, -, copied, -, correct⟩ :=
      sequences.resolve_left (by omega) _ (string_lt (string_lt (ht.trans_le few)))
    have hj := Nat.mod_lt (t / 2 ^ x) (Nat.two_pow_pos u)
    have hi := Nat.mod_lt t (Nat.two_pow_pos x)
    have found : place x u H (t / 2 ^ x / 2 ^ u) (t / 2 ^ x % 2 ^ u) (t % 2 ^ x) = t := by
      rw [place, Nat.div_add_mod', Nat.div_add_mod']; omega
    obtain ⟨short, row⟩ := copied _ hj _ hi
    rw [found] at short row
    exact ⟨short, row ▸ correct _ hj _ hi⟩

/-- A batch of 2^y results is 2^u lists of 2^x, where x is y / κ, rounded down. -/
theorem exists_list_length {α : Type} [Enc α] {a y : α → ℕ} {ν η κ β : ℚ} (hy : Small y)
    (hη : 0 ≤ η) (hκ : 1 ≤ κ) (hβ : ν * κ ≤ η * β)
    (fills : (fun p => β * (a p : ℚ)) ≼ fun p => (y p : ℚ)) :
    ∃ x u : α → ℕ, Small x ∧ Small u ∧ (y = fun p => x p + u p) ∧ (∀ p, κ * (x p : ℚ) ≤ y p) ∧
      (fun p => ν * (a p : ℚ)) ≼ fun p => η * (x p : ℚ) := by
  have positive : 0 < κ := one_pos.trans_le hκ
  have inverse : 0 ≤ κ⁻¹ := by positivity
  have below (p) : κ * (⌊κ⁻¹ * y p⌋₊ : ℚ) ≤ y p :=
    (le_inv_mul_iff₀ positive).1 (Nat.floor_le (by positivity))
  refine ⟨fun p => ⌊κ⁻¹ * y p⌋₊, fun p => y p - ⌊κ⁻¹ * y p⌋₊, by pt, by pt,
    funext fun p => (Nat.add_sub_cancel' ?_).symm, below, ?_⟩
  · exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg _) hκ).trans (below p)
  · refine (list_time (mul_nonneg hη inverse) ?_ fills).trans (LogLe.of_rat 0 η fun p => ?_)
    · rw [mul_right_comm]
      exact (le_mul_inv_iff₀ positive).2 hβ
    · linarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (κ⁻¹ * y p)).le hη]

/-- Divide the computations into 2^R sequences of 2^u lists of 2^x, and verify one sequence at a
time. -/
theorem batch_by_sequences (hc : 1 ≤ c) {ν η κ β : ℚ} (hη : 0 ≤ η) (hκ : 1 ≤ κ)
    (hβ : ν * κ ≤ η * β) (speedup : Speedup W ν) (joined : JoinedComplement W η κ) : Batch W β := by
  intro α ι σ τ _ _ _ _ _ _ _ g a R y Z H S start step π inst hg ha hR hy hZ hH hS hstart hstep hπ
    hinst space few fills
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨x, u, hx, hu, rfl, long, time⟩ := exists_list_length hy hη hκ hβ fills
  -- By the speedup, whether one result is correct is computed in time 2^(ν a) ≤ 2^(η x).
  have oneResult := result_singleValued speedup (α := α) (β := α × ι) (g := fun q => g q.1)
    (a := fun q => a q.1) (by pt) (by pt) hS hstart hstep space (g' := g) (a' := a)
    (n := fun p => η * (rowDepth (x p) (Z p) : ℚ))
    (fun p A i => (p, (A.row (Z p) i : ι × σ).1)) (fun p A i => (A.row (Z p) i : ι × σ).2)
    (by pt) (by pt) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (time.trans (LogLe.of_le fun p => mul_rowDepth hη _ _))
  -- So the joined lists of a sequence are verified in time 2^(c (x + u)).
  have length := joined_rows_short (x := x) (u := u) hZ.poly
  have oneSequence := joined α g (fun p => rowDepth (x p) (Z p)) u (fun p => 2 ^ x p) _ hg (by pt) hu
    (by pt) (fun p => Nat.pow_le_pow_right (by decide) (le_rowDepth _ _))
    (joined_rows_long (zero_le_one.trans hκ) hZ.poly (LogLe.of_le long)) oneResult
  have subroutine :=
    (oneSequence.comp (φ := fun w : (τ × ℕ) × BitArray => (π w.1.1, w.2)) (by pt)).mono
      (LogLe.smul hc0 (length.comp (φ := fun w : (τ × ℕ) × BitArray => π w.1.1) (by pt)))
  -- Sequence number k is guessed and compared with the input.
  have copied := all_pairs (ok := fun w : (τ × ℕ) × BitArray => W.Correct (g (π w.1.1)))
    (R := fun w j i =>
      letI p := π w.1.1
      letI original := inst w.1.1 (place (x p) (u p) (H p) w.1.2 j i)
      sz original ≤ Z p ∧ (subarray (rowDepth (x p) (Z p)) j w.2).row (Z p) i = original)
    (x := fun w => x (π w.1.1)) (u := fun w => u (π w.1.1))
    (n := fun w => c * ((x (π w.1.1) + u (π w.1.1) : ℕ) : ℚ)) (by pt) (by pt)
    (by unfold place; pt) (le_mul hc _)
  let Correct (z : τ) (result : ι × σ) : Prop :=
    (step (π z, result.1))^[2 ^ a (π z)] (start (π z, result.1)) = result.2
  let Good (z : τ) := SequenceCorrect (Correct z) (inst z) (x (π z)) (u (π z)) (Z (π z)) (H (π z))
  have guessed := NTime.guess_array (ok := fun z : τ × ℕ => W.Correct (g (π z.1)))
    (n := fun z => c * ((x (π z.1) + u (π z.1) : ℕ) : ℚ))
    (d := fun z => rowDepth (x (π z.1)) (Z (π z.1)) + u (π z.1)) (R := fun z => Good z.1 z.2)
    (copied.and subroutine) (by pt)
    ((length.comp (φ := fun z : τ × ℕ => π z.1) (by pt)).trans (le_mul hc _))
  -- This is done for each of the 2^R sequences.
  have allSequences := NTime.all (ok := fun z : τ => W.Correct (g (π z)))
    (n := fun z => c * ((x (π z) + u (π z) : ℕ) : ℚ))
    (R := fun z k => ∃ B : BitArray, B.logLength = rowDepth (x (π z)) (Z (π z)) + u (π z) ∧ Good z k B)
    (I := fun z => 2 ^ R (π z)) (j := fun z => R (π z)) guessed (by pt) (fun _ => le_rfl)
    fun z => by positivity
  have empty : PolyPred fun z : τ => H (π z) = 0 := by pt
  exact ((NTime.test empty).or allSequences).iff fun z =>
    sequences_iff (Correct z) (inst z) ((few (π z)).trans_eq (by congr 1; ring))

end SatTimeSpace.Joining
