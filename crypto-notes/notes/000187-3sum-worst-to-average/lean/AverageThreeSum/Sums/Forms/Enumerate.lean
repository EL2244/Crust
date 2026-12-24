import AverageThreeSum.Cost.Exponents

/-!
# Listing the positions that have a property

A circuit cannot append to a list. Instead it counts, for each position `i`, the earlier ones that have the property.
These lie in one aligned interval of length `2 ^ l` for each binary digit `l` of `i` that is one, and a single sort
counts in all such intervals.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Finset
open scoped Classical

section
variable {n : ℕ} (p : Fin n → Prop)

/-- The number of positions before `u` that have the property `p`. -/
def countBefore (u : Fin n) : ℕ := #{v | v < u ∧ p v}

/-- The positions that have the property `p`, in order. -/
def enumerate (s : ℕ) : Option (Fin n) := first fun u => p u ∧ countBefore p u = s

theorem exists_enumerate {u : Fin n} (holds : p u) : ∃ s < #{v | p v}, enumerate p s = some u := by
  have fewer {v : Fin n} (holds : p v) (S : Finset (Fin n)) (all : ∀ w ≤ v, p w → w ∈ S) : countBefore p v < #S := by
    refine card_lt_card ((ssubset_iff_of_subset fun w mem => ?_).2 ⟨v, all v le_rfl holds, by simp⟩)
    exact all w (mem_filter.1 mem).2.1.le (mem_filter.1 mem).2.2
  refine ⟨countBefore p u, fewer holds _ (by simp), first_eq_some.2 ⟨⟨holds, rfl⟩, fun v lt ⟨earlier, same⟩ => ?_⟩⟩
  exact (fewer earlier _ fun w le h => by simp [h, le.trans_lt lt]).ne same

end

/-- A position `k` before `i` lies in exactly one of the intervals. -/
private theorem sum_intervals {L i : ℕ} (short : i < 2 ^ L) (k : ℕ) :
    (∑ l : Fin L, if i / 2 ^ l.val % 2 = 1 ∧ k / 2 ^ l.val = i / 2 ^ l.val - 1 then 1 else 0) =
      if k < i then 1 else 0 := by
  induction L generalizing k i with
  | zero => simp [show i = 0 by omega]
  | succ L ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      ← Nat.div_div_eq_div_mul]
    rw [ih (by omega)]
    split_ifs <;> omega

variable [Scale] [Model] (n : ℕ → ℕ) [Param n] {a b c : ℝ} [grows : Grows n b]

theorem fast_countBefore : Fast b fun N (p : Fin (n N) → Prop) => countBefore p := by
  obtain ⟨L, _, _, -, short⟩ := exists_two_pow_ge n grows
  have := grows.nonneg
  have inside {N : ℕ} (i : Fin (n N)) (l : ℕ) : i.val / 2 ^ l < n N := (Nat.div_le_self ..).trans_lt i.2
  -- For each length, a position reports to its own interval and asks for the total of the one before.
  have intervals := Fast.tally (a := b) (X := fun N => Fin (n N) → Prop)
    (key := fun N _ (r : Fin (n N) × Fin (L N)) => (r.2, (⟨r.1.val / 2 ^ r.2.val, inside ..⟩ : Fin (n N))))
    (value := fun _ p r => if p r.1 then 1 else 0)
    (query := fun N _ (r : Fin (n N) × Fin (L N)) => (r.2, ⟨r.1.val / 2 ^ r.2.val - 1, Nat.sub_lt_of_lt (inside ..)⟩))
    Fast.of_local Fast.of_local Fast.of_local
  have total := intervals.step fun N _ counts (i : Fin (n N)) =>
    ∑ l : Fin (L N), if i.val / 2 ^ l.val % 2 = 1 then counts (i, l) else 0
  refine total.of_eq fun N p => funext fun i => ?_
  calc _ = ∑ l : Fin (L N), ∑ k : Fin (n N),
        (if i.val / 2 ^ l.val % 2 = 1 ∧ k.val / 2 ^ l.val = i.val / 2 ^ l.val - 1 then 1 else 0) *
          if p k then 1 else 0 := by
        refine sum_congr rfl fun l _ => ?_
        by_cases one : i.val / 2 ^ l.val % 2 = 1
        · simp only [one, true_and, ite_true, Fintype.sum_prod_type, Prod.mk.injEq, Fin.mk.injEq, ite_and, sum_ite_eq',
            mem_univ, boole_mul]
        · simp only [one, false_and, ite_false, zero_mul, sum_const_zero]
    _ = _ := by
        rw [sum_comm]
        simp only [← sum_mul, sum_intervals (i.2.trans_le (short N))]
        simp only [ite_zero_mul_ite_zero, mul_one, countBefore, card_filter, Fin.lt_def]

/-- Each position is then looked up by its count. -/
theorem fast_enumerate (length : ℕ → ℕ) [Param length] [Grows length c] (le : max b c ≤ a := by exponents) :
    Fast a fun N (p : Fin (n N) → Prop) (s : Fin (length N)) => enumerate p s := by
  have places := ((fast_countBefore n).mono (b := a)).step fun N p before (u : Fin (n N)) =>
    if fits : p u ∧ before u < length N then some (⟨before u, fits.2⟩ : Fin (length N)) else none
  have queries : Fast a fun N (_ : Fin (n N) → Prop) (s : Fin (length N)) => some s :=
    Fast.of_local (.table Local.id.snd.some)
  refine (Fast.first places queries).of_eq fun N p => funext fun s => congrArg first (funext fun u => ?_)
  grind

end AverageThreeSum
