import OptimalRounds.General.Exponentials

/-!
# Large blocks

The theorem on the sparse cipher is about a large number `m` of columns, and about `t` up to a small exponential in `m`.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Filter

/-- `P m t` holds for all large `m` and all `t` from 1 to `w ^ m`, for some `w > 1`. -/
def ForLarge (P : ℕ → ℕ → Prop) : Prop := ∃ w : ℝ, 1 < w ∧ ∀ᶠ m in atTop, ∀ t : ℕ, 0 < t → t ≤ w ^ m → P m t

variable {P Q : ℕ → ℕ → Prop}

theorem ForLarge.mono (h : ForLarge P) (imp : ∀ m t, P m t → Q m t) : ForLarge Q :=
  h.imp fun _ h => ⟨h.1, h.2.mono fun m h t pos le => imp m t (h t pos le)⟩

theorem ForLarge.and (hP : ForLarge P) (hQ : ForLarge Q) : ForLarge fun m t => P m t ∧ Q m t := by
  obtain ⟨v, hv, hP⟩ := hP
  obtain ⟨w, hw, hQ⟩ := hQ
  have nonneg : 0 ≤ min v w := zero_le_one.trans (lt_min hv hw).le
  exact ⟨min v w, lt_min hv hw, (hP.and hQ).mono fun m h t pos le =>
    ⟨h.1 t pos (le.trans (pow_le_pow_left₀ nonneg (min_le_left _ _) m)),
      h.2 t pos (le.trans (pow_le_pow_left₀ nonneg (min_le_right _ _) m))⟩⟩

theorem forLarge_of_eventually {p : ℕ → Prop} (h : ∀ᶠ m in atTop, p m) : ForLarge fun m _ => p m :=
  ⟨2, one_lt_two, h.mono fun _ h _ _ _ => h⟩

theorem forLarge_le {w : ℝ} (hw : 1 < w) : ForLarge fun m t => 0 < t ∧ t ≤ w ^ m :=
  ⟨w, hw, .of_forall fun _ _ pos le => ⟨pos, le⟩⟩

end OptimalRounds.Sparse
