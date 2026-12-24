import ShiftConjugacy.Signs.Pieces
/-!
# Positivity is a finite list of signs (Section 14.1)

A filtered shift equivalence over ℤ has a sign at each piece, and it is an order isomorphism if all these signs are
positive. This is the direction of Lemma 14.1 that has content, and the one that the algorithm needs.

The paper passes to limiting eigenvectors. Here a single estimate, `TopPiece.eventually_nonneg` in `Signs/Decay`, takes
their place, and also shows that signs exist. So the Perron–Frobenius theorem is not needed.
-/
namespace ShiftConjugacy
open Matrix Finset Filter Components Signs
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l : ℕ}

/-- **An equivalence between primitive matrices has a sign**: exactly one of R and -R preserves the positive cone. -/
theorem negative_iff_not_positive [Nonempty ι] (hA : IsPrimitive A) (hB : IsPrimitive B) (e : IsEquivalence A B R) :
    EventuallyNonneg A (-R) ↔ ¬ EventuallyNonneg A R :=
  ⟨fun neg pos => not_positive_and_negative hA e pos neg, (positive_or_negative hA hB e).resolve_left⟩

/-- Its inverse has the same sign. -/
theorem inverse_positive (hA : IsPrimitive A) (hB : IsPrimitive B) (e : IsShiftEquivalence A B R S l)
    (pos : EventuallyNonneg A R) : EventuallyNonneg B S := by
  obtain empty | _ := isEmpty_or_nonempty ι
  · exact ⟨0, fun _ => empty.elim⟩
  refine (positive_or_negative hB hA ⟨R, l, e.symm⟩).resolve_right fun neg => ?_
  have := pos.mul e.AR neg
  rw [Matrix.mul_neg, e.RS] at this
  exact not_positive_and_negative hA (.pow A l) (Steps.pow hA.nonneg l).realizable.eventuallyNonneg this

/-- The sign of R is positive at every piece. -/
def PositiveSigns (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (l : ℕ) : Prop :=
  ∀ v w, R v w ≠ 0 → S w v ≠ 0 → EventuallyNonneg (onPiece (A ^ l) v (A ^ l)) (onPieces (A ^ l) (B ^ l) v w R)

theorem PositiveSigns.symm (signs : PositiveSigns A B R S l) (h : FilteredEquivalence A B R S l) :
    PositiveSigns B A S R l := fun w v back out =>
  have gap := Gap.of_cycle (h.edge out back)
  have gap' := Gap.of_cycle (h.symm.edge back out)
  inverse_positive (h.primitive out back gap dvd_rfl) (h.symm.primitive back out gap' dvd_rfl)
    (h.restrict out back gap gap' dvd_rfl) (signs v w out back)

/-- **Lemma 14.1.** A filtered equivalence with positive signs preserves the positive cone. Each column of A^(ln) R
becomes non-negative from the bottom of the graph upward. -/
theorem PositiveSigns.eventuallyNonneg (signs : PositiveSigns A B R S l) (h : FilteredEquivalence A B R S l) :
    EventuallyNonneg (A ^ l) R := by
  suffices ∀ j v, ∀ᶠ n : ℕ in atTop, 0 ≤ ((A ^ l) ^ n * R) v j from
    (eventually_all.2 fun v => eventually_all.2 fun j => this j v).exists
  refine fun j => induction_below (A ^ l) fun v ih => ?_
  have below : ∀ᶠ n : ℕ in atTop, ∀ i, (A ^ l) v i ≠ 0 → i ∉ component (A ^ l) v → 0 ≤ ((A ^ l) ^ n * R) i j := by
    simpa only [eventually_all, eventually_imp_distrib_left] using ih
  by_cases loop : (A ^ l) v v = 0
  · -- A vertex outside all pieces takes its entries from its successors.
    obtain ⟨m, below⟩ := eventually_atTop.1 below
    refine eventually_atTop.2 ⟨m + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_nonneg fun i _ => ?_
    by_cases edge : (A ^ l) v i = 0
    · rw [edge, zero_mul]
    exact mul_nonneg (h.nonneg_A.pow l v i)
      (below n (by omega) i edge fun hi => h.transitive.edge edge (returns_of_mem hi) loop)
  · -- On a piece, the negative entries die out because the sign is positive.
    obtain ⟨w, out, back⟩ := h.exists_partner ⟨l, h.lag_pos, loop⟩
    have := (h.topPiece out back).eventually_nonneg
      (notNegative_of_eventuallyNonneg (h.nonneg_A.pow l) self_mem_component loop (signs v w out back)) j
    simp only [mem_filter, mem_univ, true_and, h.RS] at this
    exact (this below).mono fun n hn => hn v loop

end ShiftConjugacy
