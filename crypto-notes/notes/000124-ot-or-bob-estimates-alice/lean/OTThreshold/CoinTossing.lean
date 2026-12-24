import OTThreshold.CoinTossing.Adversaries

/-! # Very fair coin tossing needs OT (Theorem 13.2)

Without io-OT, both parties can follow one sequence of forecasts of the backup bits (`Forecasts`). The attack of Cleve and
Impagliazzo, run on that sequence, gives a plan that gains about `3 / (64 √R)` in the mean of the sign (`Martingale`,
`Gain`). Four efficient adversaries share that gain (`Adversaries`), and so one of them has a bias of about `3 / (512 √R)`.

The paper passes to a limit law along the `κ`. Here one large `κ` is enough: there are finitely many plans, so the protocol
is fair there against the adversaries of all of them, and the plan may depend on `κ`. -/

namespace OTThreshold
open Coins

/-- How far a forecast has to be from the martingale before a cheater quits. -/
private theorem exists_distance {R : ℕ} (pos : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ d ^ 3 * R = d / 16 ∧ 1 / (250 * √R) = 4 / 250 * d := by
  have root : 0 < √R := Real.sqrt_pos.2 (Nat.cast_pos.2 pos)
  refine ⟨1 / (4 * √R), by positivity, ?_, by field_simp⟩
  nth_rw 2 [← Real.sq_sqrt R.cast_nonneg]
  field_simp
  norm_num

theorem fair_coin_toss_needs_ot : FairCoinTossNeedsOT := by
  rintro R pos ⟨π, ppt, rounds, correct, fair⟩
  by_contra noOT
  have toss : IsCoinToss π R := ⟨ppt, rounds, correct⟩
  obtain ⟨d, hd, cube, bias⟩ := exists_distance pos
  obtain ⟨δ, hδ, small⟩ : ∃ δ : ℝ, 0 < δ ∧ (9 / 4 * d + 5 * R) * ((R + 2) * δ) = d / 100 :=
    ⟨d / 100 / (9 / 4 * d + 5 * R) / (R + 2), by positivity, by field_simp⟩
  -- On some infinite set, all the backup bits have forecasts with the error `δ`.
  obtain ⟨J, -, hJ, ⟨F⟩⟩ :=
    Often.pi (fun k : Fin (R + 1) => toss.exists_forecast noOT k.is_le hδ) BackupForecast.subset _ Set.infinite_univ
  -- At a large `κ` in that set, some plan gains more than fairness allows.
  obtain ⟨κ, -, good, gain_le⟩ :=
    exists_of_eventually hJ ((toss.eventually_good (F := F) hδ).and
      (along_le_atTop (toss.gain_le F (η := d / 1000) (by positivity) fair)))
  obtain ⟨plan, once, le_gain⟩ := good.exists_gain hd.le
  linarith [gain_le plan once]

end OTThreshold
