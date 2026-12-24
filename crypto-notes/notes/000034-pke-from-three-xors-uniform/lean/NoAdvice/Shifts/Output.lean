import NoAdvice.Shifts.Tables
import NoAdvice.Shifts.Views

/-! # Computing the output

The reduction computes the seed and the noise from its coins ω and the public data y, without the hidden bits. This is
the last claim of Lemma 19.5. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Fast
fold_notions
seal UPoly Routed.Print.datum

variable {α : Type} {e : α → Unif.Tree} {S : α → Whole} [∀ a, (S a).toSetting.IsCoded]
  [∀ a s, ((S a).τ.fall s).IsCoded] [∀ a, Coded (S a).Pb]

namespace UMaps
variable {ρ : α → Routes} {μ : ∀ a, Shift.Maps (S a) 0 1} [∀ a, MapsCoded (μ a)] (h : UMaps e ρ μ)
  {ω : ∀ a, (μ a).Coins} (hω : PTime e ω)
include h hω

theorem laneKey : PTime e fun a => (μ a).laneKey (ω a) :=
  .pair (.lam h.whole.lanes.geo.pRoots (hω.fst.weaken.app _ _ (h.whole.weaken.pRoot .var))) hω.snd.snd.fst

/-! ## The seed -/
section Seed
variable {y : ∀ a, (S a).Open} (hy : PTime e y)
include hy

/-- First come the ciphertexts of the trees. They determine the error terms and the final tables. -/
theorem firstData : PTime e fun a => (μ a).data₁ (ω a) (y a) := by
  have engine := h.whole.engine; have := engine.points
  unfold Shift.Maps.data₁
  exact h.slotPub hy (by ptimes)

/-- Then come the other ciphertexts. -/
theorem allData : PTime e fun a => Routed.Maps.data (ρ a) (μ a) (ω a) (y a) := by
  have engine := h.whole.engine; have := engine.points
  have sides : PTime (ext (ext e fun a => Leaf (S a).toSetting) fun _ => F2) fun q =>
      Routed.Maps.sides (ρ q.1.1) (μ q.1.1) (ω q.1.1) (y q.1.1) q.1.2 q.2 := by
    have := h.tools; have := h.laneKey hω; have := h.final hω.fst hω.snd.fst (h.firstData hω hy)
    have := (engine.weaken (ι := fun a => Final (S a).toSetting)).ledger.fewFinal.dec .var
    have := engine.ledger.setting.B.sized
    unfold Routed.Maps.sides Routed.Maps.fin; shift_time engine
  unfold Routed.Maps.data
  exact h.slotPub hy (by ptime)

/-- The noise factors read the final tables and the coefficients of the wires, but no value of a wire. -/
theorem laneTabs : PTime e fun a => Routed.Maps.tabs (ρ a) (μ a) (ω a) (y a) := by
  have engine := h.whole.engine; have := h.parts; have := h.allData hω hy
  have := h.final hω.fst hω.snd.fst (h.firstData hω hy)
  unfold Routed.Maps.tabs
  refine h.whole.tabs (.lam (ULedger.sinks engine.ledger) ?_) (by unfold Routed.Maps.laneCoef; ptime)
  unfold Routed.Maps.sinkTable Routed.Maps.fin; shift_time engine

/-- The aggregates of the first component. -/
theorem aggregate : PTime (ext e fun a => (S a).Letter) fun p =>
    (S p.1).ev (ω p.1).1 (Routed.Maps.letterP (ρ p.1) (μ p.1) (ω p.1) (y p.1) p.2) := by
  have engine := h.whole.engine; have := engine.points; have := h.print
  have := h.datum hω.fst hω.snd.fst (h.firstData hω hy)
  refine ptime_letterCases (fun a l => (S a).ev (ω a).1 (Routed.Maps.letterP (ρ a) (μ a) (ω a) (y a) l))
    ?_ ?nrm ?_ ?_ ?_ ?_
  case nrm => dsimp only [Routed.Maps.letterP]; unfold Engine.dataOf Routed.Maps.dat; ptime [UEngine.normLetter]
  all_goals dsimp only [Routed.Maps.letterP]; ptime [UEngine.windows]

/-- The public seed is computed. -/
theorem seed : PTime e fun a => Routed.Maps.seed (ρ a) (μ a) (ω a) (y a) := by
  unfold Routed.Maps.seed
  exact ptime_elim (.lam h.whole.letters (h.aggregate hω hy)) (h.tools.letter (h.laneKey hω) (h.laneTabs hω hy))

end Seed

/-! ## The noise -/

/-- The candidate for the shift. -/
theorem shift : PTime e fun a => (μ a).shift (ω a) :=
  have engine := h.whole.engine
  have lane : PTime (ext e fun a => (S a).B.chart.Lane) fun p => (μ p.1).shift (ω p.1) (some p.2) :=
    h.weaken.tools.shift (h.laneKey hω).weaken .var
  .lam (engine.ledger.setting.B.chart.planes.prod (.const _)).option <|
    .optionCases (f := fun p : Σ a, Option (S a).B.chart.Lane => (μ p.1).shift (ω p.1)) .var
      (engine.ev hω.fst engine.shiftP).weaken (by ptime)

/-- The tables that the distinguisher is given. -/
theorem given : PTime e fun a => (μ a).given (ω a) := by
  have engine := h.whole.engine
  have := engine.ledger.setting.A.chart.planes
  have lane : PTime e fun a (l : (S a).B.chart.Lane) => (μ a).lane.w ((μ a).laneKey (ω a)) l :=
    .lam (engine.ledger.setting.B.chart.planes.prod (.const _)) (h.weaken.tools.w (h.laneKey hω).weaken .var)
  refine PTime.congr (f := fun a => Sum.elim (fun g => (μ a).given (ω a) (.inl g)) <|
    Sum.elim (fun l => (μ a).given (ω a) (.inr (.inl l))) <|
    Sum.elim (fun x => (μ a).given (ω a) (.inr (.inr (.inl x)))) fun l => (μ a).given (ω a) (.inr (.inr (.inr l))))
    (ptime_elim ?_ (ptime_elim ?_ (ptime_elim ?_ lane))) fun _ => funext (by rintro (_ | _ | _ | _) <;> rfl)
  all_goals dsimp only [Shift.Maps.given]; shift_time engine

variable {m₀ : ∀ a, (S a).Tb} (hm : PTime e m₀)
include hm

theorem frames : PTime e fun a => (μ a).frames (ω a) (m₀ a) := ptime_withFrame (h.given hω) hm

/-- The first component of the noise, without the shift. -/
theorem known {ϱ : ∀ a, Noise.Frame → (S a).Tb} (hϱ : PTime e ϱ) : PTime e fun a => (μ a).known (ω a) (m₀ a) (ϱ a) := by
  have engine := h.whole.engine; have := engine.planted; have := engine.finals; have := engine.inputs
  have := engine.ledger.setting.A.chart.planes; have frames := h.frames hω hm; have ⟨_, _, _⟩ := h.whole.owes
  have : Unif.Listed e fun a => (S a).lanes.PRoot := h.whole.lanes.geo.pRoots
  have := h.tools; have := h.laneKey hω
  have := ptime_chartLane engine.points engine.ledger.setting.A.chart (p := fun a => (μ a).mask (ω a)) frames
    (by unfold Shift.Maps.mask; shift_time engine)
  unfold Shift.Maps.known Shift.Maps.slotM BiasedNoise.Chart.Tables.m
  shift_time engine

/-- **The output of the reduction is computed** (Lemma 19.5(d)). -/
theorem output {y : ∀ a, (S a).Open} {β : α → F2} {f : ∀ a, Free (S a).A.chart (S a).B.chart} (hy : PTime e y)
    (hβ : PTime e β) (hf : PTime e f) :
    PTime e fun a => Routed.Maps.outputAt (ρ a) (μ a) (ω a) (m₀ a) (β a) (f a) (y a) := by
  have := h.whole.engine.points; have := h.whole.engine.ledger.setting.B.chart.planes
  have := h.seed hω hy; have := h.shift hω; have := h.frames hω hm
  have free : PTime e fun a g => ((f a).1 g : (S a).Tb) := .pi_const fun g => (hf.fst.app _ _ (.const g)).subtypeVal
  have := h.known hω hm free
  have := h.tools; have := h.laneKey hω
  unfold Routed.Maps.outputAt Routed.Maps.output; ptime [ULaneTools.known]

end UMaps
end NoAdvice.Shifts
