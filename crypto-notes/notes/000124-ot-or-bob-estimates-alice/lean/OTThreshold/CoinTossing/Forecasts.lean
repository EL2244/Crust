import OTThreshold.CoinTossing.Views
import OTThreshold.Dichotomy.Forecast

/-! # Forecasts of the backup bits (Step 1 of Theorem 13.2)

Stop the protocol after `k` messages. Without io-OT, the next sender has a forecast of the other party's backup bit, and both
parties can compute it. For large `κ`, the sequence of these forecasts has all that the attack needs of a transcript. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter

variable {Z : Type} [Coded Z] {I J : Set ℕ} {δ : ℝ} {π : ℕ → Protocol F2 F2} {R k : ℕ}

/-- The algorithm by which the party `p` computes its copy of a common value. -/
def CommonValue.copy {μ : ℕ → Law (View Unit × View Unit)} (c : CommonValue J δ μ Z) (p : Fin 2) : ℕ → View Unit → Law Z :=
  Coins.own p (c.alice, c.bob)

theorem CommonValue.ppt_copy {μ : ℕ → Law (View Unit × View Unit)} (c : CommonValue J δ μ Z) : ∀ p, PPT (c.copy p) :=
  Fin.forall_fin_two.2 ⟨c.ppt_alice, c.ppt_bob⟩

namespace Coins

/-- A forecast of the backup bit after `k` messages, which both parties compute from their views at that time (13.1). -/
structure BackupForecast (J : Set ℕ) (δ : ℝ) (π : ℕ → Protocol F2 F2) (k : ℕ)
    extends common : CommonValue J δ (fun κ => (π κ).views () ()) (Grid δ) where
  adapted : ∀ p κ w, common.copy p κ (w.upTo k) = common.copy p κ w
  calibrated : Calibrated J δ (fun κ => ((π κ).views () ()).map fun v =>
    ((own (sender k) v).upTo k, backup (π κ) (sender k) k v)) (common.copy (sender k)) gridPoint

def BackupForecast.subset (F : BackupForecast I δ π k) (sub : J ⊆ I) : BackupForecast J δ π k :=
  ⟨F.common.mono sub le_rfl, F.adapted, F.calibrated.subset sub⟩

theorem IsCoinToss.exists_forecast (toss : IsCoinToss π R) (noOT : ¬IoOTExists) (le : k ≤ R) (hδ : 0 < δ) :
    Often fun J => Nonempty (BackupForecast J δ π k) := by
  have stopped : IsPPT fun κ => { π κ with rounds := k } := { toss.ppt with rounds := (PTime.const k).polyTime }
  have below := stopped.generated.belowThreshold noOT
  simp only [toss.views_stopped le] at below
  let resumed {J} (c : CommonValue J δ (fun κ => ((π κ).views () ()).map fun v => (v.1.upTo k, v.2.upTo k)) (Grid δ)) :
      CommonValue J δ (fun κ => (π κ).views () ()) (Grid δ) :=
    ⟨fun κ w => c.alice κ (w.upTo k), fun κ w => c.bob κ (w.upTo k), by efficient [c.ppt_alice.call],
      by efficient [c.ppt_bob.call], c.agree⟩
  have adapted {J c} (p κ) (w : View Unit) : (resumed (J := J) c).copy p κ (w.upTo k) = (resumed c).copy p κ w := by
    by_cases alice : p = 0 <;> simp [CommonValue.copy, own, resumed, alice, View.upTo_upTo]
  by_cases alice : sender k = 0
  · refine (below.exists_forecast toss.ppt.outB hδ).imp fun J ⟨F⟩ => ⟨resumed F.toCommonValue, adapted, fun T => ?_⟩
    simpa [alice, CommonValue.copy, own, backup, resumed, View.upTo_upTo] using F.calibrated T
  · refine (below.swap.exists_forecast toss.ppt.outA hδ).imp fun J ⟨F⟩ => ⟨resumed F.unswap, adapted, fun T => ?_⟩
    simpa [alice, CommonValue.copy, CommonValue.unswap, own, backup, resumed, swapped, View.upTo_upTo] using F.calibrated T

/-! ## All the forecasts together -/

variable (F : ∀ k : Fin (R + 1), BackupForecast J δ π k)

/-- The party `p` computes all its forecasts from its view `w`, with independent coins. -/
def forecasts (p : Fin 2) (κ : ℕ) (w : View Unit) : Law (Fin (R + 1) → Grid δ) := .pi fun k => (F k).copy p κ w

theorem ex_forecasts (p : Fin 2) (κ : ℕ) (w : View Unit) (k : Fin (R + 1)) (φ : Grid δ → ℝ) :
    ((forecasts F p κ w).ex fun z => φ (z k)) = ((F k).copy p κ (w.upTo k)).ex φ := by
  rw [(F k).adapted]
  exact Law.ex_pi_apply (fun k => (F k).copy p κ w) k φ

/-- An honest execution, with both parties' forecasts. -/
def execution (κ : ℕ) : Law ((View Unit × View Unit) × (Fin (R + 1) → Grid δ) × (Fin (R + 1) → Grid δ)) :=
  ((π κ).views () ()).bind fun v => ((forecasts F 0 κ v.1).prod (forecasts F 1 κ v.2)).map (v, ·)

theorem ex_execution (κ : ℕ) (p : Fin 2) (φ : View Unit × View Unit → (Fin (R + 1) → Grid δ) → ℝ) :
    ((execution F κ).ex fun ω => φ ω.1 (own p ω.2)) =
      ((π κ).views () ()).ex fun v => (forecasts F p κ (own p v)).ex (φ v) := by
  revert p
  simp [Fin.forall_fin_two, execution, own, Law.ex_prod]

/-- The forecasts up to time `k` can be computed at time `k`. -/
theorem known_forecasts (p : Fin 2) (κ : ℕ) {w : View Unit} {w' : Fin (R + 1) → View Unit}
    (same : ∀ j : Fin (R + 1), j ≤ k → (w' j).upTo j = w.upTo j) :
    (Law.pi fun j => (F j).copy p κ (w' j)).map (known k) = (forecasts F p κ w).map (known k) := by
  have each (ρ) := Law.pi_map ρ fun (j : Fin (R + 1)) (z : Grid δ) => if j.val ≤ k then some z else none
  refine (each _).symm.trans (.trans (congrArg Law.pi (funext fun j => ?_)) (each _))
  by_cases le : j.val ≤ k
  · rw [← (F j).adapted, same j le, (F j).adapted]
  · exact Law.ext' fun φ => by simp [le]

variable {F}

/-- The sender can follow a plan, so the forecast is also right on the event that the plan says to quit. -/
theorem IsCoinToss.calibrated_on_plan (toss : IsCoinToss π R) (plan : Plan R (Grid δ)) (k : Fin R) : ∀ᶠ κ in along J,
    -δ ≤ ((π κ).views () ()).ex fun v => (forecasts F (sender k) κ (own (sender k) v)).ex fun z =>
      stake (plan.move k z) * (bitSign (backup (π κ) (sender k) k v) - (gridPoint (z k.castSucc)).val) := by
  -- The test computes the next message, then the other forecasts, and looks up what the plan says.
  let seen (j : Fin (R + 1)) (κ : ℕ) (w : View Unit) := if j = k.castSucc then w else next (π κ) (sender k) w
  let test (z : Fin (R + 1) → Grid δ) : Estimate := (plan.move k z).elim (.clip 0) .ofBit
  have test_eq (z) : ((test z).val : ℝ) = stake (plan.move k z) := by
    cases h : plan.move k z <;> simp [test, stake, h, Estimate.cast_clip]
  have ppt (j) : PPT fun κ w => (F j).copy (sender k) κ (seen j κ w) := by
    unfold seen
    efficient [((F j).ppt_copy (sender k)).call, (toss.efficient_next (sender k)).call]
  have all := Calibrated.pi (ppt_sideBySide ppt) k.castSucc
    (by simpa only [seen, ite_true, Fin.val_castSucc] using (F k.castSucc).calibrated)
  refine (all ⟨fun _ w => .pure (test w.2), by efficient [ptime_table test]⟩).mono fun κ small =>
    (abs_le.1 small).1.trans_eq (((π κ).views () ()).ex_congr_support fun v hv => ?_)
  have same := known_forecasts F (k := k + 1) (sender k) κ (w := own (sender k) v)
    (w' := fun j => seen j κ ((own (sender k) v).upTo k)) fun j le => by
      by_cases eq : j = k.castSucc <;> simp [seen, eq, toss.next_upTo hv k.2, View.upTo_upTo, le]
  simpa [Predictor.mean, test_eq, Plan.move, known, mul_comm] using congrArg (·.ex fun z => stake (plan k z) *
    (bitSign (backup (π κ) (sender k) k v) - (z k.castSucc).elim 0 fun t => (gridPoint t).val)) same

/-- At the end the forecaster knows the outcome, so its forecast is the outcome. -/
theorem IsCoinToss.last_forecast (toss : IsCoinToss π R) (hδ : 0 < δ) : ∀ᶠ κ in along J,
    1 - 2 * δ ≤ ((π κ).views () ()).ex fun v => (forecasts F (sender R) κ (own (sender R) v)).ex fun z =>
      bitSign ((π κ).outA v.1) * (gridPoint (z (Fin.last R))).val := by
  let out (κ : ℕ) (w : View Unit) : F2 := if sender R = 0 then (π κ).outA w else (π κ).outB w
  have point (a b : F2) {t : ℝ} (ht : |t| ≤ 1) :
      1 - bitSign a * t - 2 * |bitSign b - bitSign a| ≤ (bitSign b - t) * bitSign a ∧
        1 - bitSign a * t - 2 * |bitSign b - bitSign a| ≤ (bitSign a - t) * bitSign b := by
    obtain ⟨lo, hi⟩ := abs_le.1 ht
    rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num <;>
      (try constructor) <;> linarith
  filter_upwards [(F (Fin.last R)).calibrated (.ofBit (X := fun κ w => out κ w.1)
    (by unfold out; efficient [toss.ppt.outA.call, toss.ppt.outB.call])),
    along_le_atTop (toss.nearly_correct (half_pos hδ))] with κ small ⟨_, apart⟩
  suffices 1 - (((π κ).views () ()).ex fun v => (forecasts F (sender R) κ (own (sender R) v)).ex fun z =>
      bitSign ((π κ).outA v.1) * (gridPoint (z (Fin.last R))).val) - 2 * ((π κ).views () ()).ex (differ (π κ)) ≤ δ by
    linarith
  rw [← ((π κ).views () ()).ex_const 1, ← Law.ex_const_mul, ← Law.ex_sub, ← Law.ex_sub]
  refine le_trans (((π κ).views () ()).ex_mono_support fun v hv => ?_) (abs_le.1 small).2
  rw [ex_forecasts F _ _ _ (Fin.last R) fun t => bitSign ((π κ).outA v.1) * (gridPoint t).val]
  simp only [Law.ex_pure, Fin.val_last, Predictor.mean_ofBit, toss.backup_last hv]
  refine le_of_eq_of_le ?_ (Law.ex_mono (φ := fun t => 1 - bitSign ((π κ).outA v.1) * (gridPoint t).val -
    2 * differ (π κ) v) _ fun t => ?_)
  · simp only [Law.ex_sub, Law.ex_const]
  have both := point ((π κ).outA v.1) ((π κ).outB v.2) (gridPoint t).abs_cast_le
  simp only [out, own]
  split_ifs
  · rw [(toss.upTo_last hv).1]
    exact both.1
  · rw [(toss.upTo_last hv).2]
    exact both.2

/-- For large `κ` the forecasts are good against all plans at once, since there are finitely many. -/
theorem IsCoinToss.eventually_good (toss : IsCoinToss π R) (hδ : 0 < δ) : ∀ᶠ κ in along J,
    GoodForecasts (execution F κ) ((R + 2) * δ) (fun z => (gridPoint z).val) (fun p ω => own p ω.2)
      (fun k ω => backup (π κ) (sender k) k ω.1) fun ω => (π κ).outA ω.1.1 := by
  have le : 2 * δ ≤ (R + 2) * δ := mul_le_mul_of_nonneg_right (by simp) hδ.le
  filter_upwards [eventually_all.2 fun plan => eventually_all.2 (toss.calibrated_on_plan (F := F) plan),
    toss.last_forecast (F := F) hδ, along_le_atTop (toss.nearly_correct hδ), eventually_mem_along]
    with κ calibrated finish ⟨unbiased, _⟩ hκ
  exact {
    bounded _ := Estimate.abs_cast_le _
    unbiased := le_trans (by simpa [execution] using unbiased) (show δ ≤ _ by linarith)
    common := ((CommonValue.pi fun k => (F k).common).agree κ hκ).trans (by simp; linarith)
    start φ := by
      simp [execution, own, Law.ex_prod, Law.ex_const_mul, Law.ex_mul_const, ex_forecasts, ProtocolWithInputs.ex_views,
        View.upTo]
    finish := by
      rw [ex_execution F κ _ fun v z => bitSign ((π κ).outA v.1) * (gridPoint (z (Fin.last R))).val]
      linarith
    calibrated plan k := ((neg_le_neg (by linarith)).trans (calibrated plan k)).trans_eq (ex_execution F κ _ _).symm }

end Coins
end OTThreshold
