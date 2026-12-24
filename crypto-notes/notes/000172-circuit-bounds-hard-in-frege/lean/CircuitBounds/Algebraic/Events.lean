import Shared.Probability.Basic
/-!
# One of many small events happens

Each event prescribes at most four bits, and no bit is in more than three events. Among `12 w` such events, `w` are on
disjoint sets of bits. For uniform bits, these would all fail with probability at most `(15/16) ^ w`.
-/
noncomputable section
namespace CircuitBounds.Algebraic
open Finset
variable {Key ι Y : Type} [DecidableEq ι] {μ : Law Key} {bit : Key → ι → Bool} {I : Set ι} {k w : ℕ}

/-- Any `k` of the bits in `I` take given values with at most three times the probability that uniform bits would have. -/
def NearlyUniform (μ : Law Key) (bit : Key → ι → Bool) (I : Set ι) (k : ℕ) : Prop :=
  ∀ S : Finset ι, ↑S ⊆ I → S.card ≤ k → ∀ t : ι → Bool, (μ.pr fun key => ∀ i ∈ S, bit key i = t i) ≤ 3 / 2 ^ S.card

/-- Disjoint sets are picked greedily. -/
theorem exists_disjoint (T : Y → Finset ι) (events : Finset Y) (small : ∀ y ∈ events, (T y).Nonempty ∧ (T y).card ≤ 4)
    (sparse : ∀ i, (events.filter (i ∈ T ·)).card ≤ 3) (many : 12 * w ≤ events.card) :
    ∃ chosen ⊆ events, chosen.card = w ∧ (chosen : Set Y).PairwiseDisjoint T := by
  classical
  induction w with
  | zero => exact ⟨∅, by simp⟩
  | succ w ih =>
    obtain ⟨chosen, sub, rfl, disjoint⟩ := ih (by omega)
    let blocked := (chosen.biUnion T).biUnion fun i => events.filter (i ∈ T ·)
    have few : blocked.card ≤ chosen.card * 4 * 3 := (card_biUnion_le_card_mul _ _ _ fun i _ => sparse i).trans
      (Nat.mul_le_mul_right 3 (card_biUnion_le_card_mul _ _ _ fun y hy => (small y (sub hy)).2))
    obtain ⟨y, mem, free⟩ := exists_mem_notMem_of_card_lt_card (s := blocked) (t := events) (by omega)
    have apart (y') (hy' : y' ∈ chosen) : Disjoint (T y) (T y') := disjoint_left.2 fun i hi hi' =>
      free (mem_biUnion.2 ⟨i, mem_biUnion.2 ⟨y', hy', hi'⟩, mem_filter.2 ⟨mem, hi⟩⟩)
    have new : y ∉ chosen := fun old => let ⟨i, hi⟩ := (small y mem).1; disjoint_left.1 (apart y old) hi hi
    refine ⟨insert y chosen, insert_subset mem sub, card_insert_of_notMem new, ?_⟩
    rw [coe_insert]
    exact disjoint.insert_of_notMem new apart

/-- Events on disjoint sets of bits. For the induction, the bits in a further set `S` are prescribed. -/
theorem NearlyUniform.pr_disjoint_fail_le (uniform : NearlyUniform μ bit I k) (T : Y → Finset ι) (r : Y → ι → Bool)
    (events : Finset Y) (small : ∀ y ∈ events, (T y).card ≤ 4 ∧ ↑(T y) ⊆ I)
    (disjoint : (events : Set Y).PairwiseDisjoint T) (S : Finset ι) (t : ι → Bool)
    (inside : ↑S ⊆ I) (apart : ∀ y ∈ events, Disjoint S (T y)) (few : S.card + 4 * events.card ≤ k) :
    (μ.pr fun key => (∀ i ∈ S, bit key i = t i) ∧ ∀ y ∈ events, ¬∀ i ∈ T y, bit key i = r y i) ≤
      3 / 2 ^ S.card * (15 / 16) ^ events.card := by
  classical
  induction events using Finset.induction generalizing S t with
  | empty => simpa using uniform S inside (by simpa using few) t
  | insert y events new ih =>
    simp only [forall_mem_insert, card_insert_of_notMem new] at small apart few ⊢
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem new] at disjoint
    -- Go through the wrong values of the bits of `y`, each given by the set of its ones.
    let wrong := (T y).powerset.erase ((T y).filter (r y · = true))
    have size : (S ∪ T y).card = S.card + (T y).card := card_union_of_disjoint apart.1
    have each (ones : Finset ι) := ih small.2 disjoint.1 (S ∪ T y)
      (fun i => if i ∈ S then t i else i ∈ ones) (by simp [inside, small.1.2])
      (fun y' h => disjoint_union_left.2 ⟨apart.2 y' h, disjoint.2 y' h⟩) (by omega)
    refine ((μ.pr_mono ?_).trans (μ.pr_exists_mem_le_card_mul wrong fun ones _ => each ones)).trans ?_
    · refine fun key ⟨agrees, fails, rest⟩ => ⟨(T y).filter (bit key · = true), ?_, fun i hi => ?_, rest⟩
      · refine mem_erase.2 ⟨fun e => fails fun i hi => ?_, mem_powerset.2 (filter_subset _ _)⟩
        simpa [hi] using Finset.ext_iff.1 e i
      · split_ifs with old
        exacts [agrees i old, by simp [(mem_union.1 hi).resolve_left old]]
    · have count : (wrong.card : ℝ) + 1 = 2 ^ (T y).card := by
        exact_mod_cast (card_erase_add_one (mem_powerset.2 (filter_subset _ _))).trans (card_powerset (T y))
      have : (2 : ℝ) ^ (T y).card ≤ 2 ^ 4 := pow_le_pow_right₀ one_le_two small.1.1
      calc _ ≤ (15 / 16 * 2 ^ (T y).card : ℝ) * (3 / 2 ^ (S ∪ T y).card * (15 / 16) ^ events.card) := by gcongr; linarith
        _ = _ := by rw [size, pow_add, pow_succ]; field_simp

theorem NearlyUniform.pr_all_fail_le (uniform : NearlyUniform μ bit I (4 * w)) (T : Y → Finset ι) (r : Y → ι → Bool)
    (events : Finset Y) (small : ∀ y ∈ events, (T y).Nonempty ∧ (T y).card ≤ 4) (inside : ∀ y ∈ events, ↑(T y) ⊆ I)
    (sparse : ∀ i, (events.filter (i ∈ T ·)).card ≤ 3) (many : 12 * w ≤ events.card) :
    (μ.pr fun key => ∀ y ∈ events, ¬∀ i ∈ T y, bit key i = r y i) ≤ 3 * (15 / 16) ^ w := by
  obtain ⟨chosen, sub, rfl, disjoint⟩ := exists_disjoint T events small sparse many
  have := uniform.pr_disjoint_fail_le T r chosen (fun y h => ⟨(small y (sub h)).2, inside y (sub h)⟩) disjoint ∅
    (fun _ => false) (by simp) (by simp) (by simp)
  rw [card_empty, pow_zero, div_one] at this
  exact (μ.pr_mono fun key fail => ⟨by simp, fun y h => fail y (sub h)⟩).trans this

end CircuitBounds.Algebraic
