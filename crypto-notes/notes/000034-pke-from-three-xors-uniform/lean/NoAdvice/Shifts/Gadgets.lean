import NoAdvice.Shifts.LaneTools
import NoAdvice.Shifts.OnePart
import NoAdvice.Shifts.Stairs

/-! # The tools of the reduction

The reduction needs a route, a sharing for every use in the chain of the inputs, and the five tools of the noise
factors. Here they are put together. This is the step *Realizations* in the proof of Proposition 19.7. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Fast
fold_notions
seal UPoly

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {idx : α → ℕ}

/-- The sharings of all the uses have secure realizations. -/
theorem exists_sharings {S : α → Engine} [∀ a, (S a).toSetting.IsCoded] {u : ∀ a, (S a).In} {ty : ∀ a, (S a).Ty}
    (h : UEngine e S) (hu : PTime e u) (hty : PTime e ty)
    (laws : FallLaws e (fun a => ((S a).stair (u a).1.1.pass).toFall) idx) :
    ∃ (M : ∀ a, ((S a).share (u a).1 (ty a)).Maps 0 1) (_ : ∀ a o, Coded ((M a).K o)),
      USharing e M ∧ SharingHides e M := by
  have setting := h.ledger.setting; have := h.points
  have pass := Use.ptime_pass hu.subtypeVal.subtypeVal
  have targets := h.targets hu.subtypeVal
  have spaces : Coins (ext e fun _ => Option (Fin 3)) fun p => ((S p.1).share (u p.1).1 (ty p.1)).space p.2 :=
    .subspace (h.weaken.shareSpace hu.weaken hty.weaken .var) (by ptime)
  have := h.ledger; have := setting.topProds pass; have := setting.outs pass
  unfold Engine.share Ledger.sharing at spaces ⊢
  exact secure_sharing (F := fun a => (S a).stair (u a).1.1.pass) (setting.stair pass) laws setting.height
    (fun a r => ((.shr (u a).1.1.pass r, []) : (S a).Cl)) (fun _ _ _ eq => (RC.shr.inj (Prod.mk.inj eq).1).2)
    (left := fun a (y : (S a).Tgs (u a).1) => (S a).shLeft (u a).1.1 (ty a) y.1)
    (right := fun a y => (S a).shRight (u a).1.1 (ty a) y.1)
    (nt := fun a x => (S a).nm.top (u a).1.1.pass (x.1.1, x.2))
    (nm := fun a x => (S a).nm.out (u a).1.1.pass (x.1.1, x.2)) targets setting.shorts setting.nodeSets
    (.lam targets (.lam setting.weaken.shorts (by ptime))) (.lam targets (.lam setting.weaken.nodeSets (by ptime)))
    (.lam (targets.prod (setting.topProds pass)) (by ptime)) (.lam (targets.prod (setting.outs pass)) (by ptime)) spaces

variable {S : α → Whole} [∀ a, (S a).toSetting.IsCoded] [∀ a s, ((S a).τ.fall s).IsCoded] [∀ a, Coded (S a).Pb]

/-- **Pads, rows and the quadratic generator give all the tools of the reduction.** -/
theorem exists_maps (h : UWhole e S) (parts : UParts e (S := fun a => (S a).toEngine) fun a => (S a).Γ)
    (laws : ShiftLaws e (fun a => (S a).toSetting) (fun a => (S a).τ) idx) :
    ∃ (ρ : α → Routes) (μ : ∀ a, Shift.Maps (S a) 0 1) (_ : ∀ a, MapsCoded (μ a)), UMaps e ρ μ ∧ MapsHide e μ := by
  have engine := h.engine
  obtain ⟨ρ, route⟩ := engine.exists_routes
  obtain ⟨ν, c₀, hν, opening⟩ := secure_opening h.coding h.cuts laws.full
  obtain ⟨μ₁, c₁, hμ₁, norm⟩ := secure_norm h.coding h.cuts laws.full
  obtain ⟨μ₂, c₂, hμ₂, second⟩ := secure_second h.coding h.cuts laws.upper
  obtain ⟨η, c, hη, share⟩ := secure_laneShare h.coding engine.points laws.falls
  obtain ⟨μ₃, c₃, hμ₃, third⟩ := secure_third h.coding h.cuts laws.upper
  have pass : PTime (ext e fun a => (S a).In × (S a).Ty) fun p => p.2.1.1.1.pass := by ptime
  obtain ⟨M, cM, hM, sharings⟩ := exists_sharings (engine.weaken (ι := fun a => (S a).In × (S a).Ty))
    PTime.var.fst PTime.var.snd (laws.stairs.pull (e' := ext e fun a => (S a).In × (S a).Ty)
      (φ := fun p => ⟨p.1, p.2.1.1.1.pass⟩) ⟨ptree_ext.node pass, fun _ => rfl⟩)
  let μ (a) : Shift.Maps (S a) 0 1 :=
    ⟨⟨fun u ty => M ⟨a, u, ty⟩⟩, ν a, μ₁ a, μ₂ a, η a, μ₃ a, fun _ _ _ _ => close_one _ _ _⟩
  let coded (a) : MapsCoded (μ a) :=
    { shares := fun u ty => cM ⟨a, u, ty⟩, cell := c₀ a, debt := c₁ a, pair := c₂ a, share := c a, side := c₃ a }
  -- The roots of the noise factors are roots of the first component.
  have each := engine.weaken (ι := fun a => (S a).lanes.PRoot)
  have root := (h.weaken (ι := fun a => (S a).lanes.PRoot)).pRoot .var
  have keys := each.coins_key root
  have values :=
    (each.weaken (ι := fun p => (S p.1).F.Key (S p.1).depth ((S p.1).pRoot p.2))).rootValue root.weaken .var
  have hidden := secure_root each (secure_along laws.law (Extends.fst (ι := fun a => (S a).lanes.PRoot)) :) root
  have hide : LanesHide e fun a => (μ a).lane := ⟨opening, norm, second, share, third,
    hidden.congr (fun _ => rfl) fun p => congrArg (unifOn <| Bl ·) ((S p.1).rootWin_pRoot p.2).symm⟩
  exact ⟨ρ, μ, coded, mk% ⟨h, parts, mk% ⟨engine, hM⟩, mk% ⟨h.lanes, hν, hμ₁, hμ₂, hη, hμ₃, keys, values⟩, route⟩,
    laws.law, sharings, hide⟩

end NoAdvice.Shifts
