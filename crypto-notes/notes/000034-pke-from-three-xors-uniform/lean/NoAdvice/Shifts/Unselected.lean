import NoAdvice.Shifts.Wires
import NoAdvice.Shifts.Rules

/-! # The pads of the unselected ciphertexts

A label that the hidden bits do not select is a uniform key of the weak pseudorandom function. So the values of the
function under these labels can be replaced by uniform bits, one key at a time. This is the step *Open data* in the
proof of Proposition 19.7. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Whole WeakPrfs
fold_notions

section Laws
variable {S : Whole} {Ω : Type} [Finite Ω] [Nonempty Ω] (P : Ω → Pke.V S.κ → Addr S → Pke.V S.π)
  (ρ : S.Pb → F2) (c : S.Vec)

/-- In the public data, the unselected labels are independent uniform keys. -/
theorem law_opened : (law fun p : (S.KeyIx → F2 → Ω) × S.Lab => opened' P p.1 (ρ, plant₂ (S.labels (ρ, c)) c p.2)) =
    law fun p : (S.KeyIx → Ω) × (S.KeyIx → Ω × Pke.V S.κ) =>
      WeakPrfs.view (ρ, mixed P ρ c p.1 fun x => datum P (p.2 x)) := by
  have keys : (law fun (Z : S.Lab) (x : S.KeyIx) o => Z x.1 (c x.1 + 1) (x.2, o)) = unif _ :=
    law_of_surjective (.mk' (fun (Z : S.Lab) (x : S.KeyIx) o => Z x.1 (c x.1 + 1) (x.2, o)) fun _ _ => rfl)
      fun k => ⟨fun v _ x => k (v, x.1) x.2, rfl⟩
  have split : Function.Bijective fun p : (S.KeyIx → F2 → Ω) × (S.KeyIx → Pke.V S.κ) =>
      ((fun x => p.1 x (c x.1), fun x => (p.1 x (c x.1 + 1), p.2 x)) :
        (S.KeyIx → Ω) × (S.KeyIx → Ω × Pke.V S.κ)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun q => (plant₂ q.1 (fun x => c x.1) fun x _ => (q.2 x).1,
      fun x => (q.2 x).2), fun p => Prod.ext (funext₂ fun x b => ?_) rfl, fun q => ?_⟩
    · by_cases e : b = c x.1
      · simp [plant₂, e]
      · simp [plant₂, e, F2.add_one_eq_of_ne e]
    · simp [plant₂]
  rw [← law_comp (law_bijective split), ← law_comp_snd fun _ => keys]
  refine law_congr fun p => congrArg (fun W => WeakPrfs.view (ρ, W)) (funext₂ fun x b => ?_)
  by_cases e : b = c x.1
  · simp [WeakPrfs.enc, mixed, plant₂, e]
  · simp [WeakPrfs.enc, mixed, plant₂, e, F2.add_one_eq_of_ne e]

/-- The public data, with zeros for the values of the function under the unselected labels. -/
def selectedData (ξ : (S.KeyIx → Ω) × (S.KeyIx → Ω × Pke.V S.κ)) : S.Open :=
  WeakPrfs.view (ρ, mixed P ρ c ξ.1 fun x => (P (ξ.2 x).1 (ξ.2 x).2, 0))

/-- Uniform values under the unselected labels make the pads of the unselected ciphertexts uniform. -/
theorem law_unselected : (law fun p : _ × S.Idle =>
      ((selectedData P ρ c p.1).1, (selectedData P ρ c p.1).2.1, S.idle c (selectedData P ρ c p.1).2.2 p.2)) =
    law fun p : (S.KeyIx → Ω) × (S.KeyIx → (Ω × Pke.V S.κ) × (Addr S → F2)) =>
      WeakPrfs.view (ρ, mixed P ρ c p.1 fun x => (P (p.2 x).1.1 (p.2 x).1.2, (p.2 x).2)) := by
  let e : ((S.KeyIx → Ω) × (S.KeyIx → Ω × Pke.V S.κ)) × (S.KeyIx → Addr S → F2) ≃
      (S.KeyIx → Ω) × (S.KeyIx → (Ω × Pke.V S.κ) × (Addr S → F2)) :=
    ⟨fun p => (p.1.1, fun x => (p.1.2 x, p.2 x)), fun q => ((q.1, fun x => (q.2 x).1), fun x => (q.2 x).2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← law_equiv e]
  refine law_prod_congr fun ξ => ?_
  have := law_comp_congr (law_sums P ρ c ξ.1 fun x => P (ξ.2 x).1 (ξ.2 x).2)
    fun pd => (ρ, points (pts (mixed P ρ c ξ.1 fun x => (P (ξ.2 x).1 (ξ.2 x).2, 0))), pd)
  refine this.symm.trans (law_congr fun u => Prod.ext rfl (Prod.ext ?_ rfl))
  refine congrArg points (funext fun q => funext fun x => funext₂ fun j z => ?_)
  simp only [pts, mixed, plant₂, e, Equiv.coe_fn_mk]
  split_ifs <;> rfl

end Laws

variable {α : Type} {e : α → Unif.Tree} {S : α → Whole} [∀ a, (S a).toSetting.IsCoded] [∀ a, Coded (S a).Pb]
  {Ω : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
  {P : ∀ a, Ω a → Pke.V (S a).κ → Addr (S a) → Pke.V (S a).π} {ρ : ∀ a, (S a).Pb → F2} {c : ∀ a, (S a).Vec}

namespace UParts
variable (h : UParts e (S := fun a => (S a).toEngine) fun a => (S a).Γ)
include h

@[ptime] theorem prf {k : ∀ a, Pke.V (S a).κ} {x : ∀ a, Pke.V (S a).π} (hk : PTime e k) (hx : PTime e x) :
    PTime e fun a => (S a).prf (k a) (x a) :=
  (ptime_wireValues (by ptime) (by ptime) h.shape.padInp h.pad hx hk h.d).app _ _ h.top

@[ptime] theorem activeLabels {p : ∀ a, ((S a).Pb → F2) × (S a).Vec} (hp : PTime e p) :
    PTime e fun a => (S a).labels (p a) := by
  have := ptime_wireValues (by ptime) (by ptime) h.shape.dcInp h.labels hp.fst hp.snd h.e₀
  have := h.engine; have := h.shape.out; have := h.κ
  unfold Whole.labels; ptime

@[ptime] theorem view {p : ∀ a, ((S a).Pb → F2) × WeakPrfs.Data (S a)} (hp : PTime e p) :
    PTime e fun a => WeakPrfs.view (p a) := by
  have engine := h.engine; have := engine.pairs; have := h.π
  unfold WeakPrfs.view Whole.points pts sums zeroOn Finset.piecewise; shift_time engine

end UParts

variable (h : UParts e (S := fun a => (S a).toEngine) fun a => (S a).Γ)
  (hP : PTime (ext (ext e Ω) fun p => Pke.V (S p.1).κ) fun q => P q.1.1 q.1.2 q.2)
include h hP

/-- The public data are computed from an instance of the hint problem and the coins of the evaluation points. -/
theorem ptime_opened : PTime (ext (ext e fun a => (S a).KeyIx → F2 → Ω a) fun p => ((S p.1).Pb → F2) × (S p.1).Lab)
    fun q => opened' (P q.1.1) q.1.2 q.2 := by
  have engine := h.engine; have := engine.pairs; have := h.κ
  unfold opened' WeakPrfs.enc datum; shift_time engine

variable (hρ : PTime e ρ) (hc : PTime e c)
include hρ hc

theorem ptime_selectedData : PTime (ext e fun a => ((S a).KeyIx → Ω a) × ((S a).KeyIx → Ω a × Pke.V (S a).κ))
    fun p => selectedData (P p.1) (ρ p.1) (c p.1) p.2 := by
  have engine := h.engine; have := engine.pairs; have := h.κ
  unfold selectedData mixed plant₂ datum; shift_time engine

/-- **The pads of the unselected ciphertexts look uniform,** beside the rest of the public data. -/
theorem unselected_hidden [HasInput α] (hΩ : Coins e Ω)
    (secure : Secure e (fun a => law (datum (P a)))
      fun a => law fun p : (Ω a × Pke.V (S a).κ) × (Addr (S a) → F2) => (P a p.1.1 p.1.2, p.2)) :
    Secure e (fun a => law fun p : ((S a).KeyIx → F2 → Ω a) × (S a).Lab =>
        opened' (P a) p.1 (ρ a, plant₂ ((S a).labels (ρ a, c a)) (c a) p.2))
      fun a => law fun p : _ × (S a).Idle => ((selectedData (P a) (ρ a) (c a) p.1).1,
        (selectedData (P a) (ρ a) (c a) p.1).2.1, (S a).idle (c a) (selectedData (P a) (ρ a) (c a) p.1).2.2 p.2) := by
  have engine := h.engine; have := engine.pairs; have := h.κ; have := engine.points
  have values := Secure.pi (e := e) (fun a (_ : (S a).KeyIx) => datum (P a))
    (fun a _ (p : (Ω a × Pke.V (S a).κ) × (Addr (S a) → F2)) => (P a p.1.1 p.1.2, p.2)) secure.weaken
    (hX := by unfold datum; ptime)
  exact (values.step (fun a (ω : (S a).KeyIx → Ω a) y => WeakPrfs.view (ρ a, mixed (P a) (ρ a) (c a) ω y))
    (hΦ := by unfold mixed plant₂ datum; ptime)).congr (fun _ => law_opened ..) fun _ => law_unselected ..

end NoAdvice.Shifts
