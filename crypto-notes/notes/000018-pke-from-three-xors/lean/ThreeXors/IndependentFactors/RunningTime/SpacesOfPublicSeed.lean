import ThreeXors.IndependentFactors.RunningTime.AggregatesOfFirstComponent
import ThreeXors.IndependentFactors.RunningTime.NoiseFactorNames
import Foundations.PolyTime.Search.Reach

/-! # The spaces of all aggregates

The factor data that the first component hands to the noise factors (Construction 26.38) are computable in polynomial
time. This joins the two halves of the reduction and gives the last row of Table 4: all aggregates can be listed in
polynomial time, with generators of their spaces (`uSpaces_seedSpace`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Unif

noncomputable instance (S : Engine) [S.toSetting.IsCoded] (Γ : S.Circ) : (S.wires Γ).IsCoded := {}
noncomputable instance (S : Engine) [S.toSetting.IsCoded] (Γ : S.Circ) (h pa) : (S.laneData Γ h pa).IsCoded := {}

end Pke.IndependentFactors.Shift

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Noise Shift Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree}

/-- The wiring of the two circuits is computable in polynomial time: which input each wire reads, and which wires output
the labels. Their coefficients are not needed, so the scheme never has to know the hard problem. -/
structure UCirc (e : α → Unif.Tree) {T : α → Setting} [∀ a, (T a).IsCoded] (Γ : ∀ a, (T a).Circ) : Prop where
  /-- The hidden bit that each wire of the label circuit reads. -/
  dcInp : PTime e fun a => (Γ a).dc.inp
  /-- The key bit that each wire of the pad circuit reads. -/
  padInp : PTime e fun a => (Γ a).pad.inp
  /-- The wire that outputs each bit of each label. -/
  out : PTime (ext e fun a => (T a).V × Fin ((T a).R + 2) × Fin (T a).κ) fun q => (Γ q.1).out q.2.1 q.2.2
  v₀ : PTime e fun a => (Γ a).v₀

/-- Attaching a proof to an optional value takes no time. -/
private theorem ptime_pmap {β : α → Type} [∀ a, Coded (β a)] {P : ∀ a, β a → Prop} {o : ∀ a, Option (β a)}
    {good : ∀ a x, o a = some x → P a x} (ho : PTime e o) :
    PTime e fun a => (o a).pmap (fun x h => (⟨x, good a x h⟩ : {x // P a x})) fun _ h => h :=
  PTree.congr ho fun a => by
    dsimp only
    generalize good a = good
    revert good
    cases o a <;> exact fun _ => rfl

namespace ULedger

variable {S : α → Engine} [∀ a, (S a).toSetting.IsCoded] (h : ULedger e fun a => (S a).toLedger)
include h

/-- The edges of the circuit can be listed. -/
theorem edges : Unif.Listed e fun a => Edge (S a).toSetting := by
  have := h.setting.slotWires
  have := h.setting.vecs
  refine .of_surjective (ι := fun a => (S a).Cmp ⊕ (S a).Ty × (S a).Cmp × (S a).Cmp ⊕ (Fin (S a).t → F2) ⊕
    Option (S a).DecWire × Option (S a).DecWire)
    (f := fun _ => Sum.elim .first (Sum.elim (fun x => .prod x.1 x.2.1 x.2.2) (Sum.elim .vec fun x => .pair x.1 x.2)))
    (by ptime) (by ptime) fun a => ?_
  rintro (w | ⟨ty, w, w'⟩ | b | ⟨w, w'⟩)
  exacts [⟨.inl w, rfl⟩, ⟨.inr (.inl (ty, w, w')), rfl⟩, ⟨.inr (.inr (.inl b)), rfl⟩, ⟨.inr (.inr (.inr (w, w'))), rfl⟩]

/-- So can the sinks. -/
theorem sinks : Unif.Listed e fun a => (S a).Sink := h.fewFinal.listed.subtype (by ptime)

variable {Γ : ∀ a, (S a).Circ} (hΓ : UCirc e Γ)
  (few : PBound e fun a =>
    (2 * (2 ^ (S a).t * (((S a).E + 1) * Fintype.card (S a).DecWire) + 1) + 2) ^ ((S a).E + 1 + 2))
include hΓ few

/-- The circuit of the reduction is a computable wire system, if it has polynomially many stacks. The descendants of a
wire are found as a transitive closure. -/
theorem wires : UWires e fun a => (S a).descendantWires (Γ a) := by
  have wires : Unif.Listed e fun a => (S a).Wr := h.fewWire.listed
  have edges := h.edges
  have kid : PTime (ext e fun a => (S a).Wr) fun q => ((S q.1).wires (Γ q.1)).kid q.2 :=
    .lam (by ptime) (.lam (.const _) (ptime_pmap (by ptime)))
  have level : PTime (ext e fun a => (S a).Wr) fun q => q.2.1.level := by ptime
  refine ⟨edges, h.setting.E.succ, level, ?_, kid, ?_, few⟩
  · obtain ⟨_, _, _, _⟩ := hΓ
    have := h.setting.order
    unfold Engine.wires Parts.slot Parts.keyWire places
    ptimes
  · classical
    exact .finsetFilter (.univ (by ptime)) (.reflTransGen (rk := fun _ g => g.1.level) (by ptime) (by ptime)
      (fun q _ _ ⟨_, _, eq⟩ => (((S _).wires _).kid_level _ _ _ _ eq).le) level.weaken PTime.var.weaken .var)

/-- The factor data of Construction 26.38 are computable. -/
theorem programs {ok : ∀ a, (S a).Inp} {pa : ∀ a, (S a).ProgramEdge → ℕ} :
    UPrograms e fun a => (S a).laneData (Γ a) (ok a) (pa a) := by
  have sinks := h.sinks
  refine ⟨h.setting.B, h.setting.J, h.wires hΓ few, h.setting.v₀, .lam sinks (.lam (.const _) (ptime_pmap ?_)),
    .lam sinks (Final.ptime_g PTime.var.subtypeVal.subtypeVal), .lam sinks (ptime_atomGrid ?_), h.setting.inp,
    .lam (h.setting.B.conts.prod h.setting.bits) (.lam h.weaken.setting.cores (.lam (.const _) ?_))⟩
  · unfold Engine.sinkWire
    ptimes
  · unfold Engine.sinkOut
    ptime
  · exact Wire.ptime_leaf (Leaf.ptime_lane (PTree.fst PTime.var.weaken.weaken) (PTree.snd PTime.var.weaken.weaken)
      PTime.var.weaken .var)

end ULedger

/-- The family of the spaces of all aggregates (Definition 26.41) is computable in polynomial time, as Proposition
29.9(b) requires. -/
theorem uSpaces_seedSpace {S : α → Whole} [∀ a, (S a).toSetting.IsCoded] [∀ a s, ((S a).τ.fall s).IsCoded]
    (h : ULedger e fun a => (S a).toLedger) (hD : UData e fun a => (S a).D) (hτ : UTools e fun a => (S a).τ)
    (hν : UNames e fun a => (S a).ν) (points : PBound e fun a => 2 ^ Fintype.card (S a).X) :
    USpaces e fun a => (S a).seedSpace :=
  (ULedger.uSpaces_firstAggregateSpace (S := fun a => (S a).toEngine) h points).sum (hD.seedSpace hτ hν points)

end Pke.IndependentFactors.Time
