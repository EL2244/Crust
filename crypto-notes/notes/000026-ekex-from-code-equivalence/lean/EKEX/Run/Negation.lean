import EKEX.Run.RoundHybrids

/-! # Bob's turn in eKEX is a negation -/

noncomputable section
namespace EKEX.Schedule
open Matrix Run
variable {S : Schedule} {r : ℕ} {p : ℕ} [Modulus p] {O : Observers} {T τ ε : ℝ}

theorem Valid.hidesTurn_neg (valid : S.Valid) (lt : r < S.last) (four : S.marked = 4)
    (hides : O.HidesNegation p T τ ε (S.length r + S.added r) (S.hullDim r + S.added r) (4 + S.added r + S.setAside r) (S.addedPairs r)) :
    S.HidesTurn r O (T - overhead) τ ε (-1 : Matrix _ _ (ZMod p)) 1 := by
  have steps := valid.2.2 r lt
  have card : Fintype.card (S.Wide r) = S.length r + S.added r := by
    rw [Fintype.card_congr steps.order]; simp [length, add_comm]
  have joining : (S.joining r).card = S.joined r := Fin.card_filter_val_lt.trans (min_eq_right (Nat.sub_le ..))
  let value : Finset (S.Wide r) := Finset.disjSum ∅ (Finset.disjSum ∅ (Finset.univ.disjSum ∅))
  have hidden := hides (S.Wide r) (S.wideMarked r) value (S.addedPair r) card
    (by have := steps.2.1; simp [wideMarked, joining]; omega) (by rintro (_ | _ | _ | _) <;> simp [value, wideMarked])
    (by simp [value, four]) fun k => by simp [value, wideMarked, addedPair]
  have negate (Y : Code p (S.Wide r)) : push (S.wideTurn r (-1)) Y = Run.flip (· ∈ value) Y := by
    refine Eq.trans (congrArg (push · Y) (LinearMap.ext fun z => funext ?_))
      ((push_signed (1, fun i => i ∈ value)).trans (congrArg _ (Submodule.map_id Y)))
    rintro (_ | _ | _ | _) <;> simp [wideTurn, value]
  have law : S.wideLaw r p = (randomCode p _ (S.hullDim r + S.added r)).map (ofHull (S.excess r + S.added r)) := by
    have := (valid.2.1 r lt.le).2.1
    rw [wideLaw, codeLaw, card]
    congr 2
    unfold hullDim added at *; omega
  simp only [HidesTurn, turnedPair, wideTurn_one, push_id, negate, law, Law.map_bind, ofHull]
  simp only [negateOn_eq] at hidden
  split_ifs with low
  · exact weaken (backwards hidden) (by linarith [overhead_pos]) le_rfl le_rfl
  by_cases none : S.pairs r = 0
  · -- Above rate ½ there are no pairs, and the observer takes duals.
    have all (Y : Code p (S.Wide r)) : keptBy (S.addedPair r) Y = Y :=
      Submodule.ext fun x => mem_keptBy.trans (and_iff_left fun k => absurd k.2 (by unfold addedPairs; omega))
    simpa only [all, Law.bind_bind, Law.map_bind, dual_flip, dual_restrict, ← Law.bind_pure_comp, Law.pure_bind] using
      prepared (backwards hidden) (valid.cheap_duals lt) (sub_add_cancel T _).le
  · -- At rate ½ the wide code is its own dual.
    have zero : S.excess r + S.added r = 0 := by have := steps.2.2.1; unfold added at *; omega
    have sized := valid.2.1 r lt.le
    have size : 2 * (S.hullDim r + S.added r) = Fintype.card (S.Wide r) := by unfold Sized hullDim at *; omega
    have self := (codeLaw_of_nonpos (p := p) (I := S.Wide r) (x := 0) (h := S.hullDim r + S.added r) (by omega) le_rfl).symm.trans
      (codeLaw_of_nonneg (h := S.hullDim r + S.added r) (by omega) le_rfl)
    rw [self] at hidden
    exact weaken (backwards hidden) (by linarith [overhead_pos]) le_rfl le_rfl

end EKEX.Schedule
