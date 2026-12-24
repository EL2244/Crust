import OTThreshold.Dichotomy.Calibration
import OTThreshold.Dichotomy.CommonValue
import OTThreshold.Dichotomy.Rounding

/-! # A forecast that both parties can compute (Theorem 12.1)

Alice rounds her nearly best estimate, and Bob rounds his copy of it. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter Dichotomy

variable {A B : Type} [Coded A] [Coded B] {I J : Set ℕ} {δ : ℝ}

/-- The possible forecasts, for the error `δ`. The forecast `z` stands for the number `gridPoint z`. -/
abbrev Grid (δ : ℝ) := Fin (⌈3 / δ⌉₊ + 1)

/-- Alice's forecast of Bob's sign `Y`, which she cannot improve and he can compute too. -/
structure Forecast (J : Set ℕ) (δ : ℝ) (μ : ℕ → Law (A × B)) (Y : ℕ → B → F2) extends CommonValue J δ μ (Grid δ) where
  calibrated : Calibrated J δ (fun κ => (μ κ).map fun v => (v.1, Y κ v.2)) alice gridPoint

def Forecast.subset {μ : ℕ → Law (A × B)} {Y : ℕ → B → F2} (F : Forecast I δ μ Y) (sub : J ⊆ I) : Forecast J δ μ Y :=
  ⟨F.toCommonValue.mono sub le_rfl, F.calibrated.subset sub⟩

/-- **Theorem 12.1.** -/
theorem BelowThreshold.exists_forecast {μ : ℕ → Law (A × B)} {Y : ℕ → B → F2} (below : BelowThreshold μ) (hY : Efficient Y)
    (hδ : 0 < δ) : Often fun J => Nonempty (Forecast J δ μ Y) := fun I hI => by
  let K := ⌈3 / δ⌉₊
  have pos : 0 < K := Nat.ceil_pos.2 (by positivity)
  have one_le : (1 : ℝ) ≤ K := mod_cast pos
  have fine : 3 / K ≤ δ := (div_le_comm₀ (by positivity) hδ).2 (Nat.le_ceil _)
  obtain ⟨I', sub, infinite, f, g, best, close⟩ :=
    below.exists_common_estimate (.ofBit hY) (δ := 1 / K ^ 4) (by positivity) hI
  -- There is a good shift for every `κ`, so one shift is good for infinitely many.
  obtain ⟨u, often⟩ : ∃ u : Fin K, ∃ᶠ κ in atTop,
      κ ∈ I' ∧ (bothRun (μ κ) (f.run κ) (g.run κ)).pr (fun t => cell u t.1 ≠ cell u t.2) ≤ δ :=
    frequently_exists.1 <| (Nat.frequently_atTop_iff_infinite.2 infinite).mono fun κ hκ =>
      (exists_shift pos (close κ hκ)).imp fun _ small => ⟨hκ, small.trans fine⟩
  -- Rounding moves Alice's estimate too little to spoil its calibration.
  have unrounded := (nearlyBest_of_gain best).calibrated (s := 1 / K ^ 2) (by push_cast; ring) (by push_cast; positivity)
  have rounded := unrounded.perturb (ε := δ) fun t => (abs_sub_cell_le u t).trans <| by
    have : (1 / K ^ 2 : ℝ) ≤ 1 / K := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ one_le two_ne_zero)
    push_cast
    linarith [show (2 / K + 1 / K : ℝ) = 3 / K by ring]
  have ppt {V : Type} [Coded V] (f : Predictor V) : PPT fun κ v => (f.run κ v).map (cell u) :=
    ppt_iff.2 (.map (ppt_iff.1 f.ppt) ((polyTime_cell u).call .var))
  refine ⟨_, fun _ hκ => sub hκ.1, Nat.frequently_atTop_iff_infinite.1 often, ⟨⟨_, _, ppt f, ppt g, fun _ hκ => hκ.2⟩, ?_⟩⟩
  exact (rounded.map (polyTime_cell u) fun _ => rfl).subset fun _ hκ => hκ.1

end OTThreshold
