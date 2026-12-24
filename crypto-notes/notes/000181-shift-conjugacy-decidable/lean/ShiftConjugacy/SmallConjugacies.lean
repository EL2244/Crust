import ShiftConjugacy.SmallConjugacies.FiniteIndex
import ShiftConjugacy.SmallConjugacies.Bounds
import ShiftConjugacy.Arithmetic
/-!
# A conjugacy is found among finitely many shift equivalences (Section 14)

This file has the mathematics of Theorem 1.1, in two statements. Whether a filtered shift equivalence is realizable is
decided by finitely many tests (`obstructed_iff`). And if two shifts are conjugate, a filtered shift equivalence within
an explicit bound passes these tests (`exists_small_conjugacy`).

The paper finds a representative of each coset of the realizable automorphisms by a search. Here their index is bounded
in advance, and `exists_small_equivalence` then bounds a representative of each coset.
-/
namespace ShiftConjugacy
open Matrix Finset Components Signs
open Arithmetic (entriesLE_mono)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l n p q π : ℕ} {v : ι}

/-! ## Testing one equivalence -/

/-- **A filtered equivalence is realizable if and only if it is realizable on every piece**, for the powers of A and B
that preserve the piece. This puts together Theorem 13.2, Proposition 13.1 and Lemma 14.1. -/
theorem realizable_iff_pieces (h : FilteredEquivalence A B R S l) : RealizableBySteps A B R ↔
    ∀ v w π, R v w ≠ 0 → S w v ≠ 0 → Gap A v π → Gap B w π → π ∣ l →
      RealizableOn (component (A ^ l) v) (component (B ^ l) w) (A ^ π) (B ^ π) R := by
  refine ⟨fun r _ _ _ => h.realizableOn_piece r, fun r => h.realizable_of_pieces (fun v w out back => ?_) ?_⟩
  · exact (r v w l out back (.of_cycle (h.edge out back)) (.of_cycle (h.symm.edge back out)) dvd_rfl).eventuallyNonneg
  · exact fun v w out back gap gap' => r v w _ out back gap gap' (period_dvd (h.edge out back))

/-- A list of the vertices of a piece is a numbering of it. -/
theorem listsPiece_iff (h : TransitiveEdges (A ^ l)) (loop : (A ^ l) v v ≠ 0) {f : Fin n → ι} :
    ListsPiece A l π v f ↔ Gap A v π ∧ ∃ e : Fin n ≃ component (A ^ l) v, f = fun x => (e x).1 := by
  simp only [ListsPiece, ← h.mem_component loop]
  refine and_congr .rfl ⟨fun ⟨injective, range⟩ => ?_, ?_⟩
  · exact ⟨.ofBijective (fun x => ⟨f x, (range _).1 ⟨x, rfl⟩⟩)
      ⟨fun _ _ e => injective (Subtype.mk.inj e), fun i => ((range i).2 i.2).imp fun _ => Subtype.ext⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨Subtype.val_injective.comp e.injective,
      fun i => ⟨fun ⟨x, hx⟩ => hx ▸ (e x).2, fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩⟩⟩

/-- However two corresponding pieces are numbered, the test fails exactly when R is not realizable on them. -/
theorem failsTest_iff_on_piece {w : κ} {m : ℕ} (h : FilteredEquivalence A B R S l) (out : R v w ≠ 0) (back : S w v ≠ 0)
    (gap : Gap A v π) (gap' : Gap B w π) (dvd : π ∣ l) (f : Fin n ≃ component (A ^ l) v)
    (g : Fin m ≃ component (B ^ l) w) :
    FailsTest ((onPiece (A ^ l) v (A ^ π)).submatrix f f) ((onPiece (B ^ l) w (B ^ π)).submatrix g g)
        ((onPieces (A ^ l) (B ^ l) v w R).submatrix f g) ↔
      ¬ RealizableOn (component (A ^ l) v) (component (B ^ l) w) (A ^ π) (B ^ π) R := by
  have : Nonempty (Fin n) := ⟨f.symm ⟨v, self_mem_component⟩⟩
  rw [failsTest_iff (rename_primitive (h.primitive out back gap dvd) f)
    (rename_primitive (h.symm.primitive back out gap' dvd) g)
    ⟨_, _, rename_equivalence (h.restrict out back gap gap' dvd) f g⟩, realizable_rename]

/-- **A filtered equivalence fails to be realizable exactly when it has a negative sign or a non-zero class on some
piece.** -/
theorem obstructed_iff (hA : Nonneg A) (hB : Nonneg B) (e : IsShiftEquivalence A B R S l) (hl : 0 < l)
    (filtered : Filtered R S) : Obstructed A B R S l ↔ ¬ RealizableBySteps A B R := by
  have h : FilteredEquivalence A B R S l := ⟨e, hA, hB, hl, filtered⟩
  rw [realizable_iff_pieces h]
  constructor
  · rintro ⟨v, w, π, n, m, f, g, out, back, dvd, hf, hg, fails⟩ r
    obtain ⟨gap, f, rfl⟩ := (listsPiece_iff h.transitive (h.edge out back)).1 hf
    obtain ⟨gap', g, rfl⟩ := (listsPiece_iff h.symm.transitive (h.symm.edge back out)).1 hg
    exact (failsTest_iff_on_piece h out back gap gap' dvd f g).1 fails (r v w π out back gap gap' dvd)
  · refine not_imp_comm.1 fun passes v w π out back gap gap' dvd => by_contra fun fails => passes ?_
    let f := (Fintype.equivFin (component (A ^ l) v)).symm
    let g := (Fintype.equivFin (component (B ^ l) w)).symm
    exact ⟨v, w, π, _, _, _, _, out, back, dvd, (listsPiece_iff h.transitive (h.edge out back)).2 ⟨gap, f, rfl⟩,
      (listsPiece_iff h.symm.transitive (h.symm.edge back out)).2 ⟨gap', g, rfl⟩,
      (failsTest_iff_on_piece h out back gap gap' dvd f g).2 fails⟩

/-! ## Finitely many equivalences to test -/

/-- **The realizable elements of Γ have finite index.** Two elements lie in the same coset if they have the same sign
and class on every piece. The count allows for one sign and class for each vertex and each exponent π ≤ q. -/
theorem realizable_finite_index (h : Settled A p) (le : p ≤ q)
    (large : (2 * obBound q) ^ (Fintype.card ι * (q + 1)) ≤ n) :
    HasIndexLE A p (fun i j => (A ^ p) i j ≠ 0) (RealizableBySteps A A) n where
  one := (pow_zero A ▸ Steps.pow h.nonneg 0 : PositiveSteps A A 1).realizable
  delay _ := realizableBySteps_pow_mul p
  mul := fun ⟨_, _, _, e⟩ _ r r' => r.trans e.AR r'
  inv := fun ⟨_, _, _, e⟩ r => r.symm e
  pigeonhole X Y aut := by
    have : Nonempty (Fin (obBound q)) := ⟨0, obBound_pos q⟩
    choose! coset same using fun v π => h.exists_cosets_on_piece (v := v) (π := π) le
    obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i (x : ι × Fin (q + 1)) => coset x.1 x.2 (X i))
      (by simpa [Nat.lt_succ_iff] using large)
    refine ⟨i, j, ne, h.realizable_of_pieces (h.quotient (aut i) (aut j)) fun v π loop gap dvd => ?_⟩
    have short : π < q + 1 := Nat.lt_succ_of_le ((Nat.le_of_dvd h.pos dvd).trans le)
    exact same v π loop gap dvd _ _ _ _ (aut i) (aut j) (congrFun eq (v, ⟨π, short⟩))

/-- **Conjugate shifts are joined by a small shift equivalence that is realizable.** The bound on its entries and lag is
a primitive recursive function of the sizes and the entries of A and B. -/
theorem exists_small_conjugacy : ∃ bound : ℕ → ℕ, Primrec bound ∧
    ∀ (size : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℤ}
      {B : Matrix κ κ ℤ} {R₀ : Matrix ι κ ℤ}, Fintype.card ι ≤ size → Fintype.card κ ≤ size → EntriesLE size A →
      EntriesLE size B → PositiveSteps A B R₀ →
      ∃ R S l, EntriesLE (bound size) R ∧ EntriesLE (bound size) S ∧ l ≤ bound size ∧
        IsShiftEquivalence A B R S l ∧ 0 < l ∧ Filtered R S ∧ RealizableBySteps A B R := by
  obtain ⟨bound, primrec, small_in_coset⟩ := exists_small_equivalence
  refine ⟨_, primrec_delayedBound (primrec.comp primrec_indexBound), ?_⟩
  intro size ι κ _ _ _ _ A B R₀ cardA cardB entriesA entriesB steps
  -- The given conjugacy (R₁, S₁) has a pattern.
  obtain ⟨p, le, hA, hB⟩ := exists_both_settled steps.nonneg.1 steps.nonneg.2.1 cardA cardB
  obtain ⟨R₁, S₁, l₁, e₁, realizable, pattern⟩ := exists_pattern steps hA hB
  -- Among the automorphisms in this pattern, the realizable ones have bounded index.
  have index := realizable_finite_index hA le (cosets_le_indexBound cardA)
  -- So the pattern has a small (R, S) in the same coset: R S₁ is realizable.
  have large := size_le_indexBound size
  obtain ⟨R, S, l, e, hR, hS, smallR, smallS, lag, coset⟩ := small_in_coset (indexBound size) A B p _ _
    (cardA.trans large) (cardB.trans large) (entriesLE_mono entriesA large) (entriesLE_mono entriesB large)
    (exponent_le_indexBound le) pattern.trans (fun _ _ => id) (fun _ _ => id) index R₁ S₁ l₁ e₁ (fun _ _ => id)
    fun _ _ => id
  -- Then R is realizable too, and one more delay makes the pair filtered.
  have realizable := (realizable.mul_iff_left ⟨_, _, e₁.symm⟩ e.AR).1 coset
  have h := pattern.filtered hA hB e hR hS
  obtain ⟨smallR, smallS, lag⟩ := within_delayedBound cardB entriesB le smallR smallS lag
  exact ⟨R, B ^ p * S, _, smallR, smallS, lag, h.toIsShiftEquivalence, h.lag_pos, h.filtered, realizable⟩

end ShiftConjugacy
