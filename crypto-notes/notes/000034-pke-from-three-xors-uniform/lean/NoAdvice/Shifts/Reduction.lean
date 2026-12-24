import NoAdvice.Circuits.Hardness
import NoAdvice.Shifts.Gadgets
import NoAdvice.Shifts.Hybrid
import NoAdvice.Shifts.Output
import NoAdvice.Shifts.Unselected

/-! # From a distinguisher to the hidden bit

From an instance of the hint problem and a bit β, the reduction draws a string. It looks like the noise without or with
a shift, according to whether β is the hidden bit. So a distinguisher would predict that bit. This is the step
*Prediction* in the proof of Proposition 19.7. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Whole WeakPrfs Fast
fold_notions
seal UPoly Routed.Maps.outputAt Routed.Maps.shown

reuse Pke.IndependentFactors.Shift in ThreeXors.IndependentFactors.Shifts.Reduction.ViewOfDistinguisher : law_viewOf

/-- The noise with its seed, shifted if β is 1. -/
def noiseLaw (S : Whole) (m₀ : S.Tb) (β : F2) : Law (View S.Seed S.A.chart S.B.chart) :=
  law fun p : (∀ i, S.space i) × Free S.A.chart S.B.chart => viewOf none m₀ β p.2 fun i => p.1 i

theorem noiseLaw_eq (S : Whole) (m₀ : S.Tb) (β : F2) {V : S.Shown → Keys.Sub S.X} (eq : S.space = V) :
    noiseLaw S m₀ β = law fun p : (∀ i, V i) × Free S.A.chart S.B.chart => viewOf none m₀ β p.2 fun i => p.1 i := by
  subst eq; rfl

variable {α : Type} {e : α → Unif.Tree} {S : α → Whole} [∀ a, (S a).toSetting.IsCoded] [∀ a s, ((S a).τ.fall s).IsCoded]

/-- The free parts of the hidden tables can be drawn. -/
theorem UWhole.free (h : UWhole e S) : Coins e fun a => Free (S a).A.chart (S a).B.chart := by
  have setting := h.engine.ledger.setting
  have hZ := h.engine.points
  have outputs : USpan e fun a => (S a).A.chart.S := uSpan_few hZ (setting.A.sized.fewIdx (by ptime)) (by ptime)
  have base : USpan (ext e fun a => (S a).B.chart.Lane) fun p => (S p.1).B.chart.B p.2 :=
    uSpan_few (hZ.pull _ ptree_ext) (setting.weaken.B.sized.fewIdx (by ptime)) (by ptime)
  have := setting.B.chart.planes
  ptime

variable [∀ a, Coded (S a).Pb] [HasInput α]

section
variable {ρ : α → Routes} {μ : ∀ a, Shift.Maps (S a) 0 1} [∀ a, MapsCoded (μ a)] (h : UMaps e ρ μ)
  (hides : MapsHide e μ) {m₀ : ∀ a, (S a).Tb} {β : α → F2} {c : ∀ a, (S a).Vec} (hm : PTime e m₀)
include h hides hm

/-- With uniform pads on the unselected ciphertexts, the output is a function of the revealed tables, and these look
uniform. -/
theorem output_unselected {y : ∀ a, (S a).Open} (active : ∀ a, (S a).Active (c a) (y a)) (hβ : PTime e β)
    (hc : PTime e c) (hy : PTime e y) :
    Secure e (fun a => law fun p : ((μ a).Coins × Free (S a).A.chart (S a).B.chart) × (S a).Idle =>
        Routed.Maps.outputAt (ρ a) (μ a) p.1.1 (m₀ a) (β a) p.1.2 ((y a).1, (y a).2.1, (S a).idle (c a) (y a).2.2 p.2))
      fun a => noiseLaw (S a) (m₀ a) (β a + c a (S a).v₀) := by
  have setting := h.whole.engine.ledger.setting
  have := h.whole.engine.points; have := setting.A.chart; have := setting.B.chart; have := h.whole.seeds
  have := setting.v₀
  refine ((shown_hidden h hides active hc hy).step (e := e)
    (fun a (f : Free (S a).A.chart (S a).B.chart) => viewOf none (m₀ a) (β a + c a (S a).v₀) f) h.whole.free
    (by ptime [ptime_viewOf])).congr (fun a => ?_) fun a => law_eq_of_swap fun _ => rfl
  have each (p : (μ a).Coins × (S a).Idle) :=
    Routed.Maps.law_outputAt (ρ a) (μ a) p.1 (m₀ a) (β a) ((active a).idle p.2)
  rw [law_right_comm, Pke.law_prod, Pke.law_prod']
  exact Law.bind_congr _ each

variable {Ω : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
  {P : ∀ a, Ω a → Pke.V (S a).κ → Addr (S a) → Pke.V (S a).π} (hΩ : Coins e Ω)
  (hP : PTime (ext (ext e Ω) fun p => Pke.V (S p.1).κ) fun q => P q.1.1 q.1.2 q.2)
  (secure : Secure e (fun a => law (datum (P a)))
    fun a => law fun p : (Ω a × Pke.V (S a).κ) × (Addr (S a) → F2) => (P a p.1.1 p.1.2, p.2))
include hΩ hP secure

/-- For a given instance, the output looks like the noise that belongs to the sum of β and the hidden bit. -/
theorem output_instance {r : ∀ a, (S a).Pb → F2} (hβ : PTime e β) (hr : PTime e r) (hc : PTime e c) :
    Secure e (fun a => law fun p : ((μ a).Coins × Free (S a).A.chart (S a).B.chart) ×
          ((S a).KeyIx → F2 → Ω a) × (S a).Lab =>
        Routed.Maps.outputAt (ρ a) (μ a) p.1.1 (m₀ a) (β a) p.1.2
          (opened' (P a) p.2.1 (r a, plant₂ ((S a).labels (r a, c a)) (c a) p.2.2)))
      fun a => noiseLaw (S a) (m₀ a) (β a + c a (S a).v₀) := by
  have engine := h.whole.engine; have := h.parts.κ
  have pads := (unselected_hidden h.parts hP hr hc hΩ secure).step (e := e)
    (fun a (ξ : (μ a).Coins × Free (S a).A.chart (S a).B.chart) =>
      Routed.Maps.outputAt (ρ a) (μ a) ξ.1 (m₀ a) (β a) ξ.2)
    (h.coins.prod h.whole.free) (by ptime [UMaps.output])
  have each := output_unselected (h.weaken (ι := fun a => ((S a).KeyIx → Ω a) × ((S a).KeyIx → Ω a × Pke.V (S a).κ)))
    hides.weaken hm.weaken (c := fun p => c p.1) (y := fun p => selectedData (P p.1) (r p.1) (c p.1) p.2)
    (fun _ => active_mixed _ _ _ _ _) hβ.weaken hc.weaken (ptime_selectedData h.parts hP hr hc)
  have rest := secure_each (Ω := fun a => ((μ a).Coins × Free (S a).A.chart (S a).B.chart) × (S a).Idle)
    (ν := fun a => noiseLaw (S a) (m₀ a) (β a + c a (S a).v₀)) each
  refine pads.trans (rest.congr (fun _ => ?_) fun _ => rfl)
  exact law_eq_of_inverse (fun q => (q.2.1, q.1, q.2.2)) fun q => (q.2.1, q.1, q.2.2)

/-- **A shift goes unnoticed,** if the hint problem is hard on average. -/
theorem noise_invariant (hint : HardOnAverage e (fun a => (S a).labels) fun a => (S a).v₀) :
    Secure e (fun a => noiseLaw (S a) (m₀ a) 0) fun a => noiseLaw (S a) (m₀ a) 1 := by
  obtain ⟨Ξ, _, _, _, draw, hΞ, hdraw, hard⟩ := hint
  have engine := h.whole.engine; have := engine.ledger.setting.v₀
  have := ptime_opened h.parts hP
  refine hard.secure (D := fun a => noiseLaw (S a) (m₀ a))
    (fun a (ξ : ((μ a).Coins × Free (S a).A.chart (S a).B.chart) × ((S a).KeyIx → F2 → Ω a)) x β =>
      Routed.Maps.outputAt (ρ a) (μ a) ξ.1.1 (m₀ a) β ξ.1.2 (opened' (P a) ξ.2 x)) (fun t => ?_)
    ((h.coins.prod h.whole.free).prod (by ptime)) (by ptime [UMaps.output])
  -- The instance is drawn first, together with its hidden bits.
  have each := output_instance (Ω := fun p : Σ a, Ξ a => Ω p.1) (P := fun p => P p.1)
    (β := fun p => (draw p.1 p.2).2 (S p.1).v₀ + t) (h.weaken (ι := Ξ)) hides.weaken hm.weaken hΩ.weaken
    (by ptime) (secure.weaken (Ξ := Ξ) :) (by ptime) hdraw.fst hdraw.snd
  simp only [add_right_comm _ t, ZModModule.add_self, zero_add] at each
  refine (secure_each (ν := fun a => noiseLaw (S a) (m₀ a) t)
    (Ω := fun a => ((μ a).Coins × Free (S a).A.chart (S a).B.chart) × ((S a).KeyIx → F2 → Ω a) × (S a).Lab)
    each hΞ).congr (fun a => ?_) fun _ => rfl
  exact law_eq_of_inverse (fun q => (q.2.1, q.1.1, q.1.2, q.2.2)) fun p => ((p.2.1, p.2.2.1), p.1, p.2.2.2)

end

/-- Invariance under shifts, once all the names have been chosen. -/
theorem whole_shifts {idx : α → ℕ} (h : UWhole e S) (shape : Time.UCirc e fun a => (S a).Γ)
    (laws : ShiftLaws e (fun a => (S a).toSetting) (fun a => (S a).τ) idx) (hard : HardParts e fun a => (S a).Γ)
    (few : ∀ a, Fintype.card (S a).Tri ≤ 2 ^ (S a).n) :
    SecureShifts e (fun a => (S a).seedSpace) (fun a => (S a).A.chart) (fun a => (S a).B.chart) none := by
  have hZ := h.engine.points
  have size : PTime e fun a => 2 ^ (S a).n := (PTime.fintypeCard hZ).congr fun _ => by simp
  obtain ⟨ρ, μ, _, maps, hides⟩ := exists_maps h
    ⟨h.engine, shape, hard.bits, hard.κ, hard.π, hard.e₀, hard.d, hard.top, hard.labels, hard.pad⟩ laws
  -- The weak pseudorandom function has an evaluation point for every bit of every pad.
  obtain ⟨Ω, _, _, _, P, hΩ, hP, -, secure⟩ := hard.function.fewer (A' := fun a => Addr (S a))
    (.fin (size.two_pow_mul 2)) (h.engine.pairs.prod hZ) fun a => by
      simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (few a)).trans_eq (by rw [two_mul, pow_add])
  -- The table m₀ is added to the parameter.
  have hint : HardOnAverage (ext e fun a => (S a).Tb) (fun p => (S p.1).labels) fun p => (S p.1).v₀ := by
    obtain ⟨Ξ, _, _, _, draw, hΞ, hdraw, unknown⟩ := hard.hint
    exact ⟨fun p => Ξ p.1, inferInstance, inferInstance, inferInstance, fun p => draw p.1, hΞ.weaken, by ptime,
      (Secure.weaken (Ξ := fun a => (S a).Tb) unknown :)⟩
  have invariant := noise_invariant (Ω := fun p : Σ a, (S a).Tb => Ω p.1) (P := fun p => P p.1)
    (maps.weaken (ι := fun a => (S a).Tb)) hides.weaken .var hΩ.weaken (by ptime)
    (secure.weaken (Ξ := fun a => (S a).Tb) :) hint
  unfold SecureShifts
  refine invariant.congr (fun p => ?_) fun p => ?_ <;> rw [noiseLaw_eq _ _ _ (Whole.space_eq_listed _)] <;>
    simp only [law_viewOf, zero_smul, one_smul]
  exact (law_fst fun q : _ × _ × _ =>
    BiasedNoise.Chart.view (S p.1).seedSpace (S p.1).A.chart (S p.1).B.chart none p.2 q.1 q.2 0).symm

end NoAdvice.Shifts
