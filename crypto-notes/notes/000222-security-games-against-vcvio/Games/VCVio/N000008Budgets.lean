import Games.VCVio.N000008
/-! Note 000008: budgets of VCVio's forgers, and Theorem 2(b) for VCVio's advantage. -/
open OracleComp OracleSpec Sylvanite Faest Selection References.Oracle Games.N000008
namespace Games.VCVio.N000008
variable (S : Selection.Scheme) (o : S.Others) {b : Bool}

/-- A forger of VCVio keeps its budgets in the game with public presignatures, at `d + c` more calls of the hashes for each signature. -/
theorem widen_bounded (A : (onStrings S o b).unforgeableAdv) (q qs : ℕ)
    (hA : ∀ pk, (A.main pk).IsQueryBoundP (· matches .inr _) qs ∧ (A.main pk).IsQueryBoundP (· matches .inl (.inr _)) q) :
    S.Bounded (toPre S b (widen S o A)) (q + (S.d + S.c) * qs) qs := by
  refine toPre_bounded S b _ q qs fun pk => ?_
  have h := (budgets_iff (A.main pk) qs q).1 (by convert hA pk <;> rename_i x <;> rcases x with (_ | _) | _ <;> rfl)
  erw [widen, dice_lift]
  refine ⟨cost_subst ?_ h.2, cost_subst ?_ h.1⟩ <;> rintro ((⟨j, x⟩ | ⟨ι, μ, c⟩) | m) <;> exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩

/-- Theorem 2(b), if the owner samples presignatures as the box does. -/
theorem pre_bound (sim p) (h : S.preOwner = S.pre) (hp : S.Unpredictable o sim p) (A : (onStrings S o b).unforgeableAdv) (q qs : ℕ)
    (hA : ∀ pk, (A.main pk).IsQueryBoundP (· matches .inr _) qs ∧ (A.main pk).IsQueryBoundP (· matches .inl (.inr _)) q) :
    let B := toPre S b (widen S o A)
    (A.advantage (model S)).toReal ≤
      (S.probROM o (S.nmaGame (S.nmaForger sim B)) + S.advZk o sim qs (S.distinguisher sim B) + S.guessTerm (q + (S.d + S.c) * qs) qs p : ℚ) := by
  intro B; rw [pre, Rat.cast_le]
  exact Single.preFromKeyOnly S o sim p h hp _ _ _ (widen_bounded S o A q qs hA)

end Games.VCVio.N000008
