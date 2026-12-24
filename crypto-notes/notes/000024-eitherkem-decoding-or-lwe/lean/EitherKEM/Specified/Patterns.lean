import ShannonKEM.Definitions.Decoder
/-!
# The decoder tries few test patterns

Number the blocks by reliability. A pattern leaves some blocks unaltered, changes some of the others and erases the
rest. The unaltered blocks determine its budget, and the budget limits the ranks in the changed blocks. The resulting
sum over all sets of unaltered blocks is short once we split it by the first two blocks that are altered.
-/
namespace EitherKEM.Specified
open Finset
open ShannonKEM.ReedSolomon (Level TestPattern)
variable {n : ℕ} {F : Level} {I : TestPattern n}

/-! ## Allowed patterns -/

/-- An allowed pattern names only small ranks. -/
theorem rank_lt_of_allows {place : Fin n → ℕ} (allowed : F.Allows place I) (i : Fin n) : (I i).getD 0 < 2 ^ F.most := by
  rcases allowed.2 with unchanged | ⟨short, -⟩
  · rw [not_not.1 (filter_eq_empty_iff.1 (card_eq_zero.1 unchanged) (mem_univ i))]
    exact Nat.two_pow_pos _
  · exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos (Finset.sup_le_iff.1 short i (mem_univ i)))

/-- Whether a pattern is allowed depends only on what it does to the first block in the order, the second, and so on. -/
theorem allows_comp (place : Equiv.Perm (Fin n)) :
    F.Allows (fun i => place i) (fun i => I (place i)) ↔ F.Allows Fin.val I := by
  have count (p : Fin n → Prop) [DecidablePred p] : #{i | p (place i)} = #{i | p i} := card_equiv place (by simp)
  have sup (f : Fin n → ℕ) : (univ.sup fun i => f (place i)) = univ.sup f :=
    (sup_map univ place.toEmbedding f).symm.trans (by rw [map_univ_equiv])
  simp only [Level.Allows, sum_filter, count (I · ≠ none), count fun i => (I i).getD 0 ≠ 0,
    fun j : ℕ => count fun a => I a ≠ some 0 ∧ a.val < j, sup fun i => ((I i).getD 0).size,
    Equiv.sum_comp place fun i => ((I i).getD 0).size,
    Equiv.sum_comp place fun i => if I i = some 0 then min 2 #{a | I a ≠ some 0 ∧ a.val < i} else 0]

/-! ## Sets of unaltered blocks -/

/-- The number `x` of `Allows`, if of the blocks `T` those in `U` are unaltered, and `d` altered blocks came before. -/
def penalty (T : Finset (Fin n)) (d : ℕ) (U : Finset (Fin n)) : ℕ := ∑ i ∈ U, min 2 (d + #{j ∈ T \ U | j < i})

/-- The sum of `f`, at the size and the penalty, over all sets of unaltered blocks. -/
def sumOverSets : (blocks d : ℕ) → (f : ℕ → ℕ → ℕ) → ℕ
  | 0, _, f => f 0 0
  | m + 1, d, f =>
    if 2 ≤ d then ∑ u ∈ range (m + 2), (m + 1).descFactorial u / u.factorial * f u (u * 2)
    else sumOverSets m (d + 1) f + sumOverSets m d fun u x => f (u + 1) (d + x)

theorem sumOverSets_eq (T : Finset (Fin n)) (d : ℕ) (f : ℕ → ℕ → ℕ) :
    sumOverSets T.card d f = ∑ U ∈ T.powerset, f U.card (penalty T d U) := by
  induction T using Finset.induction_on_min generalizing d f with
  | empty => simp [sumOverSets, penalty]
  | insert a T first ih =>
    have new : a ∉ T := fun h => lt_irrefl a (first a h)
    rw [card_insert_of_notMem new, sumOverSets]
    split
    · have full (U : Finset (Fin n)) : penalty (insert a T) d U = U.card * 2 :=
        sum_const_nat fun _ _ => min_eq_left (by omega)
      simp only [full, sum_powerset_apply_card fun u => f u (u * 2), card_insert_of_notMem new,
        Nat.choose_eq_descFactorial_div_factorial, smul_eq_mul]
    rw [sum_powerset_insert new, ih, ih]
    refine congrArg₂ _ (sum_congr rfl fun U sub => congrArg _ (sum_congr rfl fun i hi => ?_))
      (sum_congr rfl fun U sub => ?_) <;> have outside : a ∉ U := fun h => new (mem_powerset.1 sub h)
    · rw [insert_sdiff_of_notMem _ outside, filter_insert, ite_eq_left (first i (mem_powerset.1 sub hi)),
        card_insert_of_notMem (by simp [new])]
      omega
    · rw [card_insert_of_notMem outside, penalty, penalty, sum_insert outside, insert_sdiff_insert,
        sdiff_insert_of_notMem new, filter_false_of_mem fun i hi => (first i (mem_sdiff.1 hi).1).not_gt, card_empty,
        min_eq_right (by omega), add_zero]

/-! ## The count -/

/-- The greatest rank that the budget leaves room for, in a pattern with `a` changed blocks and the penalty `x`. -/
def greatestRank (F : Level) (a x : ℕ) : ℕ := 2 ^ ((F.budget a x + 1 - a) / (F.eta + 1)) - 1

/-- A bound on the number of allowed patterns for `n` blocks. -/
def patternCount (F : Level) (n : ℕ) : ℕ := sumOverSets n 0 fun u x =>
  if u ≤ F.k then (n - u).descFactorial (F.k - u) / (F.k - u).factorial * greatestRank F (F.k - u) x ^ (F.k - u) else 0

abbrev unaltered (I : TestPattern n) : Finset (Fin n) := {i | I i = some 0}

abbrev changed (I : TestPattern n) : Finset (Fin n) := {i | (I i).getD 0 ≠ 0}

/-- The budget has to pay `η + 1` times for the longest rank, and at least 1 for each of the others. -/
theorem le_greatestRank (allowed : F.Allows Fin.val I) {i : Fin n} (hi : i ∈ changed I) :
    (I i).getD 0 ≤ greatestRank F (changed I).card (penalty univ 0 (unaltered I)) := by
  let length (i : Fin n) := ((I i).getD 0).size
  have budget : ∑ i, length i + F.eta * univ.sup length ≤ F.budget (changed I).card (penalty univ 0 (unaltered I)) := by
    refine (allowed.2.resolve_left (card_ne_zero_of_mem hi)).2.trans_eq (congrArg _ (sum_congr rfl fun j _ => ?_))
    rw [zero_add, ← filter_not, filter_filter]
    rfl
  have others : _ ≤ ∑ j ∈ (changed I).erase i, length j := card_nsmul_le_sum _ _ 1 fun j hj =>
    Nat.size_pos.2 (Nat.pos_of_ne_zero (mem_filter.1 (mem_of_mem_erase hj)).2)
  have total := (add_sum_erase _ length hi).trans_le (sum_le_sum_of_subset (subset_univ _))
  have longest := Nat.mul_le_mul_left F.eta (le_sup (f := length) (mem_univ i))
  rw [card_erase_of_mem hi, smul_eq_mul] at others
  refine Nat.le_sub_one_of_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos ?_))
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm, Nat.succ_mul]
  change F.eta * length i + length i ≤ _
  omega

/-- **There are few allowed patterns.** -/
theorem exists_patterns (F : Level) (n : ℕ) :
    ∃ T : Finset (TestPattern n), (∀ I, I ∈ T ↔ F.Allows Fin.val I) ∧ T.card ≤ patternCount F n := by
  let box (U C : Finset (Fin n)) : Finset (TestPattern n) := Fintype.piFinset fun i =>
    if i ∈ C then (Icc 1 (greatestRank F (F.k - U.card) (penalty univ 0 U))).image some
    else {if i ∈ U then some 0 else none}
  let all := (univ.powerset.filter (·.card ≤ F.k)).biUnion fun U => (Uᶜ.powersetCard (F.k - U.card)).biUnion (box U)
  have listed (I : TestPattern n) (allowed : F.Allows Fin.val I) : I ∈ all := by
    have kept : (unaltered I).card + (changed I).card = F.k := by
      rw [← allowed.1, card_filter, card_filter, card_filter, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rcases I i with _ | _ | r <;> simp
    refine mem_biUnion.2 ⟨unaltered I, mem_filter.2 ⟨by simp, by omega⟩, mem_biUnion.2 ⟨changed I,
      mem_powersetCard.2 ⟨fun i => by simp; grind, by omega⟩, Fintype.mem_piFinset.2 fun i => ?_⟩⟩
    have small := le_greatestRank allowed (i := i)
    rw [show F.k - (unaltered I).card = (changed I).card by omega]
    generalize greatestRank F _ _ = R at small
    rcases named : I i with _ | _ | r <;> simp_all
  have count : all.card ≤ patternCount F n := by
    have sets := sumOverSets_eq (univ : Finset (Fin n)) 0
    rw [card_univ, Fintype.card_fin] at sets
    rw [patternCount, sets, ← sum_filter]
    refine card_biUnion_le.trans (sum_le_sum fun U _ => (card_biUnion_le_card_mul _ _
      (greatestRank F (F.k - U.card) (penalty univ 0 U) ^ (F.k - U.card)) fun C hC => ?_).trans ?_)
    · simp [box, apply_ite card, card_image_of_injective _ (Option.some_injective ℕ), (mem_powersetCard.1 hC).2]
    · rw [card_powersetCard, card_compl, Fintype.card_fin, Nat.choose_eq_descFactorial_div_factorial]
  classical
  exact ⟨all.filter (F.Allows Fin.val), fun I => by simpa only [mem_filter] using and_iff_right_of_imp (listed I),
    (card_filter_le _ _).trans count⟩

end EitherKEM.Specified
