import Proofs.RomBound
import Proofs.SafetyTheorem
/-! Safe and Rare joined. -/
open Classical
namespace PrimeDesign
variable {α : Type}
theorem chance_mono {bad bad' : Env → α → Prop} (h1 : ∀ tb a, bad (lazy tb) a → bad' (lazy tb) a) (p : Pg α) : ∀ tb, p.chance bad tb ≤ p.chance bad' tb := by
  induction p with
  | done a =>
    intro tb; simp only [Pg.chance]
    by_cases h2 : bad (lazy tb) a
    · simp [h2, h1 tb a h2]
    · simp only [h2, ite_false]; split <;> norm_num
  | fail => intro tb; simp [Pg.chance]
  | ask u k ih =>
    intro tb; rw [Pg.chance, Pg.chance]; split
    · exact ih _ _
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih _ _) (by positivity)
  | sig _ _ _ _ k ih => exact ih
  | say _ _ k ih => exact ih
theorem short_mono (p : Pg α) : ∀ {q n q' n'}, p.Short q n → q ≤ q' → n ≤ n' → p.Short q' n' := by
  induction p with
  | done a => intros; trivial
  | fail => intros; trivial
  | ask u k ih => intro q n q' n' h1 h2 h3; exact ⟨by have := h1.1; omega, by have := h1.2.1; omega, fun w => ih w (h1.2.2 w) (by omega) (by omega)⟩
  | sig _ _ _ _ k ih => exact ih
  | say _ _ k ih => exact ih
theorem short_ex (p : Pg α) : ∃ q n, p.Short q n := by
  induction p with
  | done a => exact ⟨0, 0, trivial⟩
  | fail => exact ⟨0, 0, trivial⟩
  | ask u k ih =>
    choose q n h1 using ih
    have : Finite W := Finite.of_injective BitVec.toFin fun _ _ e => BitVec.eq_of_toFin_eq e
    obtain ⟨Q, hQ⟩ := (Set.finite_range q).bddAbove
    obtain ⟨M, hM⟩ := (Set.finite_range n).bddAbove
    exact ⟨Q + 1, M + u.2.length, Nat.succ_pos _, Nat.le_add_left _ _, fun w => short_mono _ (h1 w) (hQ ⟨w, rfl⟩)
      (by have := hM ⟨w, rfl⟩; omega)⟩
  | sig _ _ _ _ k ih => exact ih
  | say _ _ k ih => exact ih
theorem joined_of {hist : Cfg → Hist} (S : Safe hist) (R : Rare hist) : Joined hist := fun c A q n hc s => by
  refine le_trans (chance_mono ?_ _ _) (R c A q n hc s)
  rintro tb x ⟨vf, acc, r, h1, h2, h3⟩
  have e := (widest hist c _ acc _ _ _ r h1).2
  rcases (S c _ acc _ _ _ r hc h1 h2).2 with h4 | h4 | h4
  · exact .inl (e ▸ h4 :)
  · exact .inr (e ▸ h4 :)
  · exact absurd h4 h3
end PrimeDesign
