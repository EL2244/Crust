import Shared.Algebra.Additive.Sumsets

/-!
# The Balog–Szemerédi–Gowers theorem

A set with many additive quadruples has a large subset with few differences. Intersecting the set with a random
translate of itself leaves a large set in which almost all differences are popular. Two typical elements of it are then
joined by many paths of two popular differences, so their difference has many representations `(a - b) - (c - d)`.
-/

namespace Finset

open Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A X : Finset G} {K : ℕ}

/-- The additive quadruples of `A`, each given by three of its entries: the triples for which `c + (a - b) ∈ A`. -/
def additiveQuadruples (A : Finset G) : Finset ((G × G) × G) := {t ∈ (A ×ˢ A) ×ˢ A | t.2 + (t.1.1 - t.1.2) ∈ A}

/-- Their number is the additive energy. -/
theorem card_additiveQuadruples (A : Finset G) : #(additiveQuadruples A) = addEnergy A A := by
  have key (a b c d : G) : a + c = b + d ↔ c + (a - b) = d := by grind
  refine card_nbij' (fun t => (t.1, t.2, t.2 + (t.1.1 - t.1.2))) (fun t => (t.1, t.2.1)) ?_ ?_ (fun _ _ => rfl) ?_
  all_goals
    intro t ht
    simp only [additiveQuadruples, mem_coe, mem_filter, mem_product] at ht ⊢
  · exact ⟨⟨ht.1.1, ht.1.2, ht.2⟩, (key ..).2 rfl⟩
  · exact ⟨⟨ht.1.1, ht.1.2.1⟩, (key ..).1 ht.2 ▸ ht.1.2.2⟩
  · rw [(key ..).1 ht.2]

/-- The ways to write `x` as a difference of two elements of `A`. -/
def subReps (A : Finset G) (x : G) : Finset (G × G) := {t ∈ A ×ˢ A | t.1 - t.2 = x}

theorem card_filter_product_eq_sum {α β : Type*} (s : Finset α) (t : Finset β) (P : α × β → Prop) [DecidablePred P] :
    #{x ∈ s ×ˢ t | P x} = ∑ a ∈ s, #{b ∈ t | P (a, b)} := by
  simp only [card_filter, sum_product]

/-- A large subset in which fifteen differences out of sixteen are popular. -/
theorem exists_mostly_popular (hA : A.Nonempty) (h : #A ^ 3 ≤ K * #(additiveQuadruples A)) :
    ∃ X ⊆ A, #A ≤ 2 * K * #X ∧ 16 * #{t ∈ X ×ˢ X | 32 * K ^ 2 * #(subReps A (t.1 - t.2)) < #A} ≤ #X ^ 2 := by
  set X := fun s : G × G => {a ∈ A | a + (s.1 - s.2) ∈ A}
  set bad := fun X : Finset G => {t ∈ X ×ˢ X | 32 * K ^ 2 * #(subReps A (t.1 - t.2)) < #A}
  have pos := card_pos.2 hA
  have large : #A ^ 4 ≤ K ^ 2 * ∑ s ∈ A ×ˢ A, #(X s) ^ 2 := by
    rw [additiveQuadruples, card_filter_product_eq_sum] at h
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos pos pos)
    calc _ = (#A ^ 3) ^ 2 := by ring
      _ ≤ K ^ 2 * (∑ s ∈ A ×ˢ A, #(X s)) ^ 2 := (Nat.pow_le_pow_left h 2).trans_eq (mul_pow ..)
      _ ≤ K ^ 2 * (#(A ×ˢ A) * ∑ s ∈ A ×ˢ A, #(X s) ^ 2) := Nat.mul_le_mul_left _ sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [card_product]; ring
  -- A pair whose difference is unpopular lies in few of the intersections.
  have rarely (t : G × G) : #{s ∈ A ×ˢ A | t ∈ X s ×ˢ X s} ≤ #A * #(subReps A (t.1 - t.2)) := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun s => (s.1, t.1 + (s.1 - s.2), t.2 + (s.1 - s.2))) (fun s hs => ?_) ?_
    · simp only [mem_coe, mem_filter, mem_product, X, subReps] at hs ⊢
      exact ⟨hs.1.1, ⟨hs.2.1.2, hs.2.2.2⟩, by abel⟩
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - same
      simp only [Prod.mk.injEq] at same ⊢
      obtain ⟨rfl, same, -⟩ := same
      simpa using same
  have few : 32 * K ^ 2 * ∑ s ∈ A ×ˢ A, #(bad (X s)) ≤ #A ^ 4 :=
    calc _ = 32 * K ^ 2 * ∑ s ∈ A ×ˢ A, #{t ∈ bad A | t ∈ X s ×ˢ X s} :=
          congrArg _ (sum_congr rfl fun s _ =>
            congrArg card (by ext; simp only [bad, X, mem_filter, mem_product]; grind))
      _ = ∑ t ∈ bad A, 32 * K ^ 2 * #{s ∈ A ×ˢ A | t ∈ X s ×ˢ X s} := by
        simp only [card_filter]
        rw [sum_comm, mul_sum]
      _ ≤ ∑ _t ∈ bad A, #A * #A := sum_le_sum fun t ht =>
        (Nat.mul_le_mul_left _ (rarely t)).trans <| by
          rw [mul_left_comm]
          exact Nat.mul_le_mul_left _ (mem_filter.1 ht).2.le
      _ ≤ ∑ _t ∈ A ×ˢ A, #A * #A := sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by rw [sum_const, card_product, smul_eq_mul]; ring
  obtain ⟨s, -, hs⟩ : ∃ s ∈ A ×ˢ A, #A ^ 2 + 32 * K ^ 2 * #(bad (X s)) ≤ 2 * K ^ 2 * #(X s) ^ 2 := by
    refine exists_le_of_sum_le (hA.product hA) ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_product, smul_eq_mul]
    linarith
  have hK : 0 < K := Nat.pos_of_mul_pos_right ((Nat.pow_pos pos).trans_le h)
  refine ⟨X s, filter_subset _ _, (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_,
    Nat.le_of_mul_le_mul_left (c := 2 * K ^ 2) ?_ (by positivity)⟩
  · linarith [Nat.zero_le (K ^ 2 * #(bad (X s))), Nat.zero_le (K ^ 2 * #(X s) ^ 2)]
  · show 2 * K ^ 2 * (16 * #(bad (X s))) ≤ _
    linarith [Nat.zero_le (#A ^ 2)]

/-- If at most one pair in sixteen is bad, there are half of the elements of which any two have half of the elements as
common good partners. -/
theorem exists_many_common_neighbors {α : Type*} {X : Finset α} (bad : α → α → Prop) [DecidableRel bad]
    (h : 16 * #{t ∈ X ×ˢ X | bad t.1 t.2} ≤ #X ^ 2) :
    ∃ Y ⊆ X, #X ≤ 2 * #Y ∧ ∀ a ∈ Y, ∀ a' ∈ Y, #X ≤ 2 * #{b ∈ X | ¬(bad a b ∨ bad a' b)} := by
  classical
  refine ⟨{a ∈ X | 4 * #{b ∈ X | bad a b} ≤ #X}, filter_subset _ _, ?_, fun a ha a' ha' => ?_⟩
  · have split := card_filter_add_card_filter_not (s := X) fun a => 4 * #{b ∈ X | bad a b} ≤ #X
    have markov : ∑ a ∈ X with ¬4 * #{b ∈ X | bad a b} ≤ #X, #X ≤ ∑ a ∈ X, 4 * #{b ∈ X | bad a b} :=
      (sum_le_sum fun a ha => (not_le.1 (mem_filter.1 ha).2).le).trans (sum_le_sum_of_subset (filter_subset _ _))
    rw [card_filter_product_eq_sum] at h
    rw [sum_const, smul_eq_mul, ← mul_sum] at markov
    by_contra! small
    have := Nat.mul_lt_mul_of_pos_right (show #X < 4 * #{a ∈ X | ¬4 * #{b ∈ X | bad a b} ≤ #X} by omega)
      (show 0 < #X by omega)
    linarith
  · have split := card_filter_add_card_filter_not (s := X) fun b => bad a b ∨ bad a' b
    have union := card_union_le {b ∈ X | bad a b} {b ∈ X | bad a' b}
    rw [← filter_or] at union
    linarith [(mem_filter.1 ha).2, (mem_filter.1 ha').2]

/-- Paths `a, b, a'` give distinct representations of `a - a'` as a difference of two differences. -/
theorem sum_card_subReps_mul_le (A B : Finset G) (a a' : G) :
    ∑ b ∈ B, #(subReps A (a - b)) * #(subReps A (a' - b)) ≤
      #{t ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | t.1.1 - t.1.2 - (t.2.1 - t.2.2) = a - a'} := by
  refine le_trans (sum_le_sum fun b _ => ?_)
    ((sum_card_fiberwise_eq_card_filter _ B fun t => a - (t.1.1 - t.1.2)).trans_le (card_filter_le _ _))
  rw [← card_product]
  refine card_le_card fun t ht => ?_
  simp only [subReps, mem_product, mem_filter] at ht ⊢
  rw [ht.1.2, ht.2.2]
  exact ⟨⟨⟨ht.1.1, ht.2.1⟩, by abel⟩, by abel⟩

/-- **The Balog–Szemerédi–Gowers theorem.** -/
theorem balog_szemeredi_gowers (hA : A.Nonempty) (h : #A ^ 3 ≤ K * #(additiveQuadruples A)) :
    ∃ Y ⊆ A, #A ≤ 4 * K * #Y ∧ #(Y - Y) ≤ 2 ^ 12 * K ^ 5 * #A := by
  obtain ⟨X, subX, largeX, popular⟩ := exists_mostly_popular hA h
  obtain ⟨Y, subY, largeY, common⟩ :=
    exists_many_common_neighbors (fun a b => 32 * K ^ 2 * #(subReps A (a - b)) < #A) popular
  have half {n : ℕ} (le : #X ≤ 2 * n) : #A ≤ 4 * K * n := by linarith [Nat.mul_le_mul_left K le]
  refine ⟨Y, subY.trans subX, half largeY, ?_⟩
  have reps : ∀ x ∈ Y - Y, #A ^ 3 ≤
      2 ^ 12 * K ^ 5 * #{t ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | t.1.1 - t.1.2 - (t.2.1 - t.2.2) = x} := fun x hx => by
    obtain ⟨a, ha, a', ha', rfl⟩ := mem_sub.1 hx
    have many := half (common a ha a' ha')
    set B := {b ∈ X | ¬(32 * K ^ 2 * #(subReps A (a - b)) < #A ∨ 32 * K ^ 2 * #(subReps A (a' - b)) < #A)}
    calc #A ^ 3 ≤ 4 * K * ∑ _b ∈ B, #A * #A := by
          rw [sum_const, smul_eq_mul]
          linarith [Nat.mul_le_mul_right (#A * #A) many]
      _ ≤ 4 * K * ∑ b ∈ B, 32 * K ^ 2 * #(subReps A (a - b)) * (32 * K ^ 2 * #(subReps A (a' - b))) :=
        Nat.mul_le_mul_left _ <| sum_le_sum fun b hb => by
          have good := not_or.1 (mem_filter.1 hb).2
          exact Nat.mul_le_mul (not_lt.1 good.1) (not_lt.1 good.2)
      _ = 2 ^ 12 * K ^ 5 * ∑ b ∈ B, #(subReps A (a - b)) * #(subReps A (a' - b)) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun b _ => by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_card_subReps_mul_le A B a a')
  have total := sum_le_sum reps
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter] at total
  refine Nat.le_of_mul_le_mul_right (total.trans ((Nat.mul_le_mul_left _ (card_filter_le _ _)).trans_eq ?_))
    (Nat.pow_pos (card_pos.2 hA))
  simp only [card_product]
  ring

end Finset
