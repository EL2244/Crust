import OTThreshold.Dichotomy.Explains
import OTThreshold.Dichotomy.Forecast

/-! # Below the threshold, every protocol is trivial (Proposition 12.5)

The common value is a list of forecasts, one for each possible output of each party. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter Dichotomy

variable {A X Y : Type} [Coded A] [Coded X] [Coded Y] {J : Set ℕ} {δ : ℝ}

theorem Dichotomy.efficient_differs [Finite Y] [DecidableEq Y] {out : ℕ → A → Y} (h : Efficient out) (y : Y) :
    Efficient fun κ v => differs y (out κ v) := efficient_iff.2 (ptime_table (differs y) (efficient_iff.1 h))

/-- A numbered list explains an output if it holds, at `entry y`, a calibrated forecast of each value `y`. -/
theorem Dichotomy.explains_list {ι : Type} [Coded ι] [Finite ι] [Nonempty ι] [Fintype Y] [DecidableEq Y] {K n : ℕ} {ε : ℝ}
    {ρ : ℕ → Law (A × Y)} {F : ι → ℕ → A → Law (Fin (K + 1))} (ppt : ∀ i, PPT (F i)) (number : (ι → Fin (K + 1)) ≃ Fin n)
    (entry : Y → ι) (h : ∀ y, Calibrated J δ (fun κ => (ρ κ).map fun p => (p.1, differs y p.2)) (F (entry y)) gridPoint)
    (le : Fintype.card Y * δ ≤ 2 * ε) : Explains J ε (fun κ v => (Law.pi fun i => F i κ v).map number) ρ :=
  explains_of_calibrated (value := fun y z => gridPoint (number.symm z (entry y)))
    (fun y => ((h y).pi (ppt_sideBySide ppt) (entry y)).map (ptime_table number .self).polyTime fun _ => by simp) le

/-- **Proposition 12.5.** -/
theorem BelowThreshold.trivial [Finite X] [Finite Y] {π : ℕ → Protocol X Y}
    (below : BelowThreshold fun κ => (π κ).views () ()) (hπ : IsPPT π) (hδ : 0 < δ) :
    Often fun J => IsTrivialOn J δ π := fun I hI => by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have : Nonempty (X ⊕ Y) := ⟨.inl ((π 0).outA ⟨(), [], []⟩)⟩
  have count : (0 : ℝ) < Fintype.card (X ⊕ Y) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨δ', pos, total⟩ : ∃ δ' : ℝ, 0 < δ' ∧ Fintype.card (X ⊕ Y) * δ' = δ :=
    ⟨_, div_pos hδ count, mul_div_cancel₀ _ count.ne'⟩
  have both : Fintype.card X * δ' + Fintype.card Y * δ' = δ := by rw [← total, Fintype.card_sum, Nat.cast_add, add_mul]
  -- Alice forecasts whether Bob's output is `y`, for each `y`, and Bob whether Alice's is `x`.
  obtain ⟨I', sub', infinite', ⟨ofY⟩⟩ := Often.pi (fun y => below.exists_forecast (efficient_differs hπ.outB y) pos)
    Forecast.subset I hI
  obtain ⟨J, sub, infinite, ⟨ofX⟩⟩ := Often.pi (fun x => below.swap.exists_forecast (efficient_differs hπ.outA x) pos)
    Forecast.subset I' infinite'
  let each : X ⊕ Y → CommonValue J δ' (fun κ => (π κ).views () ()) (Grid δ') :=
    Sum.elim (fun x => (ofX x).toCommonValue.unswap) fun y => ((ofY y).subset sub).toCommonValue
  let number := Finite.equivFin (X ⊕ Y → Grid δ')
  let Z := ((CommonValue.pi each).map number).mono subset_rfl total.le
  refine ⟨J, sub.trans sub', infinite, _, Z.alice, Z.bob, Z.ppt_alice, Z.ppt_bob, Z.agree, ?_, ?_⟩
  · exact explains_list (fun i => (each i).ppt_alice) number .inr (fun y => (ofY y).calibrated.subset sub)
      (by linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card X)) pos.le])
  · exact explains_list (fun i => (each i).ppt_bob) number .inl (fun x => (ofX x).calibrated)
      (by linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card Y)) pos.le])

end OTThreshold
