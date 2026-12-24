import BranchingTimeSpace.Coloring
import BranchingTimeSpace.Segments

/-!
# The correlation of a program with a function (Proposition 3.3)

Fix a coloring and a trace. A player runs its own segments from the nodes of the trace; if they end where they should, it
picks `⌈pN⌉` unread positions in each of its blocks. These are blind spots in the sense of `Flips`, and every good input
with this trace has equally many. So `f` is nearly balanced on those inputs, and we add up over the traces.
-/

noncomputable section

namespace BranchingTimeSpace

open Finset Real

/-- Some `count` elements of `A`, or none if there are too few. -/
def pick {α : Type} (count : ℕ) (A : Finset α) : Finset α := if h : count ≤ #A then (exists_subset_card_eq h).choose else ∅

theorem pick_subset {α : Type} (count : ℕ) (A : Finset α) : pick count A ⊆ A := by
  unfold pick
  split_ifs with h
  exacts [(exists_subset_card_eq h).choose_spec.1, empty_subset _]

theorem card_pick {α : Type} (count : ℕ) (A : Finset α) : #(pick count A) = if count ≤ #A then count else 0 := by
  unfold pick
  split_ifs with h
  exacts [(exists_subset_card_eq h).choose_spec.2, rfl]

variable {N r : ℕ}

open Classical in
/-- The discrepancy of an event: `|Pr[A and f = 0] - Pr[A and f = 1]|`. -/
def discrepancy (f : Input N → Bit) (A : Input N → Prop) : ℝ := |(unif (Input N)).ex fun x => if A x then bitSign (f x) else 0|

/-- If the trace determines the guess, then the advantage is at most the fraction of inputs that are set aside, plus the
sum of the discrepancies of the traces. -/
theorem correlation_le_sum_discrepancy {τ : Type} [Fintype τ] (f : Input N → Bit) (trace : Input N → τ) (guess : τ → Bit)
    (good : Input N → Prop) : |(unif (Input N)).ex fun x => bitSign (f x + guess (trace x))| ≤
      ((unif (Input N)).pr fun x => ¬good x) + ∑ ν, discrepancy f fun x => trace x = ν ∧ good x := by
  classical
  have split (x) : bitSign (f x + guess (trace x)) = (if ¬good x then bitSign (f x + guess (trace x)) else 0) +
      ∑ ν, bitSign (guess ν) * if trace x = ν ∧ good x then bitSign (f x) else 0 := by
    by_cases h : good x <;> simp [h, bitSign_add, mul_comm]
  rw [Law.ex_congr _ split, Law.ex_add, Law.ex_sum, Law.pr_eq]
  refine (abs_add_le ..).trans (add_le_add ?_ ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun ν _ => ?_)))
  · exact (Law.abs_ex_le ..).trans (Law.ex_mono _ fun x => by split_ifs <;> simp)
  · rw [Law.ex_const_mul, abs_mul, abs_bitSign, one_mul, discrepancy]
    exact le_of_eq (by congr!)

namespace Program

variable (P : Program (Position N)) (h : ℕ) (χ : Fin r → Color) (ν : Fin r → Fin P.width)

/-- What each segment reads on the input `x`, when it begins where the trace `ν` says. -/
def readsFrom (x : Input N) (s : Fin r) : Finset (Position N) := reads (P.segment h s) x (P.entry ν s.castSucc)

/-- **Step 2.** `count` unread positions of block `j`, provided that the segments of its owner follow the trace. This is the
paper's `Uⱼ(x)`, except that the positions need not be the first ones, and that a shortage in one block does not empty the other. -/
def blindSpots (count : ℕ) (j : Fin 4) (x : Input N) : Finset (Fin N) :=
  if ∀ s, χ s = owner j → run (P.segment h s) x (P.entry ν s.castSucc) = ν s
  then pick count (unread χ (P.readsFrom h ν x) j) else ∅

theorem blindSpots_subset (count : ℕ) (j : Fin 4) (x : Input N) : P.blindSpots h χ ν count j x ⊆ unread χ (P.readsFrom h ν x) j := by
  unfold blindSpots
  split_ifs
  exacts [pick_subset _ _, empty_subset _]

theorem areBlindSpots (count : ℕ) : AreBlindSpots (P.blindSpots h χ ν count) := by
  intro j x y agree
  have same (s : Fin r) (own : χ s = owner j) := run_congr fun q (read : q ∈ P.readsFrom h ν x s) =>
    agree q fun j' same i blind e => mem_unread.1 (P.blindSpots_subset h χ ν count j' x blind) s (own.trans same.symm) (e ▸ read)
  refine if_congr (forall₂_congr fun s own => by rw [(same s own).1]) (congrArg _ (Finset.ext fun i => ?_)) rfl
  simp only [mem_unread]
  exact forall₂_congr fun s own => by rw [readsFrom, (same s own).2]; rfl

/-- The paper's equation (3.1): `f` is nearly balanced on the good inputs that follow one trace. -/
theorem discrepancy_trace_le [NeZero N] {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) (f : Input N → Bit) :
    (discrepancy f fun x => P.trace h r x = ν ∧ Good p χ (P.readsFrom h ν x)) ≤ Δ m f ^ (1 / 16 : ℝ) / p ^ (4 * m) := by
  classical
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  let count := ⌈p * N⌉₊
  let A (x) := P.trace h r x = ν ∧ Good p χ (P.readsFrom h ν x)
  let Has (x j) := (∀ s, χ s = owner j → run (P.segment h s) x (P.entry ν s.castSucc) = ν s) ∧
    count ≤ #(unread χ (P.readsFrom h ν x) j)
  have size (x j) : #(P.blindSpots h χ ν count j x) = if Has x j then count else 0 := by
    rw [blindSpots, apply_ite card, card_pick, ite_and, card_empty]
  have all_four (x) : A x ↔ ∀ j, Has x j := by
    simp only [A, Has, trace_eq_iff, Good, count, Nat.ceil_le, le_div_iff₀ hN, forall_and]
    refine and_congr_left' ⟨fun follows j s _ => follows s, fun follows s => ?_⟩
    obtain ⟨j, own⟩ := (by decide : ∀ c, ∃ j, c = owner j) (χ s)
    exact follows j s own
  have luck (x) : ∏ j, (#(P.blindSpots h χ ν count j x) / N : ℝ) ^ m = if A x then (count / N : ℝ) ^ (4 * m) else 0 := by
    split_ifs with member
    · simp only [size, ite_eq_left ((all_four x).1 member _), prod_const, card_univ, Fintype.card_fin, pow_mul']
    · obtain ⟨j, lacks⟩ := not_forall.1 (mt (all_four x).2 member)
      exact prod_eq_zero (mem_univ j) (by rw [size, ite_eq_right lacks, Nat.cast_zero, zero_div, zero_pow (by omega)])
  rw [le_div_iff₀ (by positivity)]
  calc discrepancy f A * p ^ (4 * m) ≤ discrepancy f A * |(count / N : ℝ) ^ (4 * m)| :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hp.le ((le_div_iff₀ hN).2 (Nat.le_ceil _)) _).trans (le_abs_self _))
          (abs_nonneg _)
    _ = |(unif (Input N)).ex fun x => bitSign (f x) * ∏ j, (#(P.blindSpots h χ ν count j x) / N : ℝ) ^ m| := by
        rw [discrepancy, ← abs_mul, ← Law.ex_mul_const]
        exact congrArg _ (Law.ex_congr _ fun x => by rw [luck]; split_ifs <;> simp)
    _ ≤ _ := abs_le_root_Δ ((P.areBlindSpots h χ ν count).pow_bias_le m f)

end Program

theorem correlationBound : CorrelationBound := by
  intro N _ P T S k r m f p runs hr hm hk
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  -- Cut the program into `r` segments of at most `h` steps.
  let h := P.layers.length / r + 1
  have covers : P.layers.length ≤ r * h := (Nat.lt_mul_div_succ _ hr).le
  have short : (h / N : ℝ) ≤ 5 * k / r := by
    have : (r * h : ℝ) ≤ P.layers.length + r := by exact_mod_cast Nat.add_le_add_right (Nat.mul_div_le P.layers.length r) r
    rw [div_le_iff₀ (by positivity)] at hk
    rw [div_le_div_iff₀ hN (by positivity)]
    linarith [runs.time]
  -- Color them so that most inputs are good.
  let R (x) := P.readsFrom h (P.trace h r x) x
  obtain ⟨χ, few_bad⟩ := exists_coloring hr (p := p) rfl R fun x s => le_trans
    (div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_reads_le ..).trans (List.length_take_le ..))) hN.le) short
  -- There are few traces, and `f` is nearly balanced on each.
  have traces : (Fintype.card (Fin r → Fin P.width) : ℝ) ≤ 2 ^ (r * S) := by
    rw [mul_comm, rpow_mul zero_le_two, rpow_natCast, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) runs.space r
  have balanced (ν) : (discrepancy f fun x => P.trace h r x = ν ∧ Good p χ (R x)) ≤ Δ m f ^ (1 / 16 : ℝ) / p ^ (4 * m) :=
    le_of_eq_of_le (congrArg _ (funext fun x => propext (and_congr_right fun e => by rw [← e])))
      (P.discrepancy_trace_le h χ ν (rpow_pos_of_pos two_pos _) hm f)
  simp only [P.eval_eq h covers]
  refine (correlation_le_sum_discrepancy f (P.trace h r) (fun ν => P.output (P.entry ν (Fin.last r))) _).trans
    (add_le_add few_bad ((sum_le_sum fun ν _ => balanced ν).trans ?_))
  rw [sum_const, card_univ, nsmul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right traces ((abs_nonneg _).trans (balanced fun _ => P.start))

end BranchingTimeSpace
