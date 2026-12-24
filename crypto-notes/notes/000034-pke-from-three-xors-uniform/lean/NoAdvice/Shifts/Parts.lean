import NoAdvice.Shifts.Entries
import NoAdvice.Shifts.Owners

/-! # The parts of the revealed tables

Every revealed table is a sum of parts: entries, aggregates of sharings, and tables of the noise factors. Here the parts
are listed, with their spaces, their ranks and the tables to which they are added. This also gives generators for the
spaces of the public seed, which completes Lemma 19.3(a). -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Fast
fold_notions

variable {α : Type} {e : α → Unif.Tree} {S : α → Whole} [∀ a, (S a).toSetting.IsCoded]

@[ptime] theorem ptime_side {c : ∀ a, (S a).Vec} {π : ∀ a, Payee (S a).toSetting} (hc : PTime e c) (hπ : PTime e π) :
    PTime e fun a => (S a).side (c a) (π a) := by unfold Whole.side; ptimes

namespace UWhole
variable [∀ a s, ((S a).τ.fall s).IsCoded] (h : UWhole e S) {c : ∀ a, (S a).Vec}
include h

theorem sharedParts : Unif.Listed e fun a => ((S a).In × (S a).Ty) × Option (Fin 3) :=
  (h.engine.inputs.prod h.engine.ledger.setting.types).prod (.const _)

theorem parts : Unif.Listed e fun a => (S a).Part := h.entries.sum (h.sharedParts.sum h.lanes.shown)

theorem seeds : Unif.Listed e fun a => (S a).Seed := h.letters.sum h.lanes.letters

theorem shown : Unif.Listed e fun a => (S a).Shown :=
  have := h.engine.ledger.setting.A.chart.planes
  have := h.engine.ledger.setting.B.chart.planes
  h.seeds.sum (by ptime)

theorem passWidth : PTime e fun a => (S a).passWidth := by
  have engine := h.engine
  unfold Whole.passWidth; ptime [ptime_sup]

theorem entryRank (hc : PTime e c) : PTime (ext e fun a => (S a).Entry) fun p => p.2.rank (c p.1) := by
  have engine := h.engine; have := h.passWidth
  refine ptime_entryCases (fun a x => x.rank (c a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [Whole.Entry.rank, Whole.start, Whole.top, Whole.levelWidth] <;> ptime

/-- The order of the hybrids is computed from the hidden bits c. -/
theorem partRank (hc : PTime e c) : PTime e fun a => Shifts.partRank (S a) (c a) := by
  have engine := h.engine; have := h.passWidth
  unfold Shifts.partRank Whole.start Whole.levelWidth
  exact ptime_elim (.lam h.entries (h.entryRank hc))
    (ptime_elim (.lam h.sharedParts (by ptime)) (.lam h.lanes.shown (by ptime)))

/-- Generators for the space of every part are computed. -/
theorem partSpace : USpan (ext e fun a => (S a).Part) fun p => (S p.1).partSpace p.2 := by
  have entry : USpan (ext e fun a => (S a).Entry) (W := fun p => (S p.1).Tb) fun p =>
      ⨆ i, Bl ((S p.1).F.rootWin (p.2.root i)) :=
    .iSup h.entryRoot.listed <|
      uSpan_blind h.weaken.weaken.engine.points (h.weaken.weaken.engine.rootWin h.entryRoot.unlam)
  have shared := (h.engine.weaken (ι := fun a => ((S a).In × (S a).Ty) × Option (Fin 3))).shareSpace
    PTime.var.fst.fst PTime.var.fst.snd PTime.var.snd
  exact uSpan_sumCases (X := fun a => (S a).X) (V := fun p : Σ a, (S a).Part => (S p.1).partSpace p.2) entry <|
    uSpan_sumCases (X := fun a => (S a).X)
      (V := fun p : Σ a, ((S a).In × (S a).Ty) × Option (Fin 3) ⊕ (S a).lanes.Shown => (S p.1).partSpace (.inr p.2))
      shared h.lanes.space

theorem partCoins : Coins (ext e fun a => (S a).Part) fun p => (S p.1).partSpace p.2 :=
  have := h.engine.points
  .subspace h.partSpace (by ptime)

theorem entryTarget : PTime (ext e fun a => (S a).Entry) fun p => p.2.target := by
  have engine := h.engine
  refine ptime_entryCases (fun _ x => x.target) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 5
    dsimp only [Whole.Entry.target]
    exact .inl (.inl (ptime_letter (by dsimp only [Engine.Letter.toSum]; ptime)))
  · dsimp only [Whole.Entry.target]; ptime
  · refine PTime.constCases (I := Noise.Sym) (f := fun V (p : Σ a, (S a).A.chart.Lane × Noise.Sym) =>
      (Whole.Entry.cell p.2.1 V).target) (fun V => ?_) PTime.var.snd
    cases V <;> dsimp only [Whole.Entry.target] <;> ptime
  · dsimp only [Whole.Entry.target]; ptime

/-- The revealed table to which a part is added is computed. -/
theorem partTarget : PTime e fun a => (S a).partTarget := by
  have lane (a) : (S a).laneTarget = Sum.elim (fun l => .inl (.inr l))
      (Sum.elim (fun l => .inr (.inl (.inr (.inr (.inr l))))) <| Sum.elim (fun l => .inr (.inr (.inl (some l)))) <|
        Sum.elim (fun g => .inr (.inr (.inr (.inl g)))) fun x => .inr (.inr (.inr (.inr (.inl x))))) := by
    funext l
    rcases l with _ | _ | _ | _ | _ <;> rfl
  simp only [Whole.partTarget, lane]
  exact ptime_elim (.lam h.entries h.entryTarget) <|
    ptime_elim (.lam h.sharedParts (.inl (.inl (ptime_letter (by dsimp only [Engine.Letter.toSum]; ptime)))))
      (.lam h.lanes.shown (by ptime))

/-- The space of a table of the seed is the sum of the spaces of its parts. -/
theorem seedSpace : USpan (ext e fun a => (S a).Seed) fun p => (S p.1).seedSpace p.2 :=
  ((uSpan_fibers (X := fun a => (S a).X) h.partTarget h.partSpace).pull (fun p : Σ a, (S a).Seed => ⟨p.1, .inl p.2⟩)
    (ptree_ext.node PTime.var.inl)).congr fun p => Whole.space_eq (.inl p.2)

end UWhole
end NoAdvice.Shifts
