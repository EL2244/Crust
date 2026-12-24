import NoAdvice.Shifts.ErrorTerms
import NoAdvice.Shifts.LaneTables
import NoAdvice.Shifts.Parts

/-! # Computing the hybrids

In the hybrid arguments the reduction knows the hidden bits. It draws the keys, and computes from them the ciphertexts,
the values of the wires and each part of the revealed tables. This is Lemma 19.5, and the step *Tables* in the proof of
Proposition 19.6. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Fast
fold_notions
seal UPoly Routed.Print.datum

open Pke.IndependentFactors.Shift.Maps (regroup)

section
variable {S : Whole} [S.toSetting.IsCoded] [∀ s, (S.τ.fall s).IsCoded]

/-- Codes for the keys of all the tools. -/
class MapsCoded (μ : Shift.Maps S 0 1) : Type where
  [shares : ∀ u ty y, Coded ((μ.maps u ty).K y)] [cell : ∀ x, Coded (μ.ν.Key x)] [debt : ∀ d, Coded (μ.μ₁.Key d)]
  [pair : ∀ v, Coded (μ.μ₂.Key v)] [share : Coded μ.η.Ω] [side : ∀ j, Coded (μ.μ₃.Key j)]

attribute [instance_reducible, instance] MapsCoded.shares MapsCoded.cell MapsCoded.debt MapsCoded.pair MapsCoded.share
  MapsCoded.side

variable (μ : Shift.Maps S 0 1) [MapsCoded μ]

instance : KeysCoded μ.lane := {}

instance : ∀ o, Coded (μ.HKey o)
  | .inl r => inferInstanceAs (Coded (S.F.Key S.depth r))
  | .inr (.inl x) => inferInstanceAs (Coded (∀ y, (μ.maps x.1 x.2).K y))
  | .inr (.inr _) => inferInstanceAs (Coded μ.lane.Own)

end

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {S : α → Whole} [∀ a, (S a).toSetting.IsCoded]
  [∀ a s, ((S a).τ.fall s).IsCoded] [∀ a, Coded (S a).Pb]

omit [∀ a s, ((S a).τ.fall s).IsCoded] [∀ a, Coded (S a).Pb] in
theorem UEngine.outs (h : UEngine e fun a => (S a).toEngine) :
    Unif.Listed (ext e fun a => (S a).In) fun p => (S p.1).Out p.2.1 := h.weaken.ledger.setting.outs (by ptime)

omit [∀ a, Coded (S a).Pb] in
/-- The hybrid argument treats all the keys as one family, which is computed from the coins. -/
theorem ptime_regroup {μ : ∀ a, Shift.Maps (S a) 0 1} [∀ a, MapsCoded (μ a)] {p : ∀ a, (μ a).Coins × (S a).Idle}
    (h : UWhole e S) (hp : PTime e fun a => (p a).1) : PTime e fun a => (regroup (μ a) (p a)).2 := by
  have shares : PTime (ext e fun a => (S a).In × (S a).Ty) fun q => (p q.1).1.2.1 q.2.1 q.2.2 :=
    (hp.snd.fst.weaken.app _ _ PTime.var.fst).app _ _ PTime.var.snd
  have own : PTime (ext e fun _ => Unit) fun q => (p q.1).1.2.2.1 := hp.snd.snd.fst.weaken
  exact .lam (h.engine.roots.sum ((h.engine.inputs.prod h.engine.ledger.setting.types).sum (.const _))) <|
    ptree_sumCases (f := fun q : Σ a, (S a).Holder => enc ((regroup (μ q.1) (p q.1)).2 q.2)) hp.fst.unlam <|
    ptree_sumCases (f := fun q : Σ a, (S a).In × (S a).Ty ⊕ Unit => enc ((regroup (μ q.1) (p q.1)).2 (.inr q.2)))
      shares own

/-- Everything from which the reduction is built is computed. -/
structure UMaps (e : α → Unif.Tree) (ρ : α → Routes) (μ : ∀ a, Shift.Maps (S a) 0 1) [∀ a, MapsCoded (μ a)] : Prop where
  whole : UWhole e S
  parts : UParts e (S := fun a => (S a).toEngine) fun a => (S a).Γ
  print : UPrint e fun a => (μ a).toPrint
  tools : ULaneTools e fun a => (μ a).lane
  route : URoute e fun a => ρ a (S a).toEngine

namespace UMaps
variable {ρ : α → Routes} {μ : ∀ a, Shift.Maps (S a) 0 1} [∀ a, MapsCoded (μ a)] (h : UMaps e ρ μ)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UMaps e' (fun a => ρ (φ a)) fun a => μ (φ a) :=
  ⟨h.whole.pull φ hφ, h.parts.pull φ hφ, h.print.pull φ hφ, h.tools.pull φ hφ,
    fun _ _ ψ _ _ _ hψ => h.route (fun a => φ (ψ a)) (hφ.pull ψ hψ)⟩

theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UMaps (ext e ι) (fun p => ρ p.1) fun p => μ p.1 := h.pull _ ptree_ext

/-- The public inputs of the decryption circuits, for the ciphertexts t. -/
theorem slotPub {y : ∀ a, (S a).Open} {t : ∀ a, (S a).Tri → (S a).Tb} (hy : PTime e y)
    (ht : PTime (ext e fun a => (S a).Tri) fun p => t p.1 p.2) :
    PTime e (β := fun a => (S a).Data) fun a q => Shift.slotPub (fun b _ => (y a).1 b) ((y a).2.1 q) (t a q) := by
  obtain ⟨engine, -, _, -, _, -⟩ := h.parts
  have := engine.pairs
  unfold Shift.slotPub; shift_time engine

/-- The polynomials of the error terms (Lemma 19.5(b)). -/
theorem datum {k : ∀ a, (S a).FKey} {κ : ∀ a, (μ a).SKey} {δ : ∀ a, (S a).Data} (hk : PTime e k) (hκ : PTime e κ)
    (hδ : PTime e δ) : UPoly (ext e fun a => (S a).Ent) fun p =>
      Routed.Print.datum (ρ p.1) (μ p.1).toPrint (S p.1).Γ (S p.1).owes (k p.1) (κ p.1) (δ p.1) p.2 :=
  (uPoly_datum (O := fun a => (S a).owes) (ρ := ρ) h.print h.parts h.route h.whole.start hk hκ hδ :)

/-- The final tables (Lemma 19.5(b)). -/
theorem final {k : ∀ a, (S a).FKey} {κ : ∀ a, (μ a).SKey} {δ : ∀ a, (S a).Data} (hk : PTime e k) (hκ : PTime e κ)
    (hδ : PTime e δ) :
    PTime e fun a => Routed.Print.final (ρ a) (μ a).toPrint (S a).Γ (S a).owes (k a) (κ a) (δ a) := by
  have engine := h.whole.engine; have := engine.finals; have := h.datum hk hκ hδ
  unfold Routed.Print.final; ptime

/-! ## Drawing the keys (Lemma 19.5(a)) -/

theorem rootKeys : Coins e fun a => (S a).FKey := .pi h.whole.engine.roots (h.whole.engine.weaken.coins_key .var)

theorem halves : Coins e fun a => (S a).Halves :=
  have engine := h.whole.engine
  .pi engine.finals (by shift_time engine)

theorem idle : Coins e fun a => (S a).Idle :=
  have engine := h.whole.engine
  .pi engine.pairs (by shift_time engine)

theorem coins : Coins e fun a => (μ a).Coins := h.rootKeys.prod (h.print.coins.prod (h.tools.own.prod h.halves))

theorem keys : Coins e fun a => (μ a).Keys :=
  (h.coins.prod h.idle).map (fun a p => (regroup (μ a) p).2) (ptime_regroup h.whole.weaken PTime.var.fst) fun a =>
    (law_comp (law_bijective (regroup (μ a)).bijective) Prod.snd).trans (law_snd id)

/-! ## From the keys to the wires (Lemma 19.5(c))

Beside the keys k, a hybrid knows f: the hidden bits, the public data, the selected halves of the final tables and the
unselected ciphertexts. -/

variable {k : ∀ a, (μ a).Keys} {f : ∀ a, (S a).Fixed} (hk : PTime e k)
  (hf : PTime e fun a => ((f a).c, (f a).y, (f a).W, (f a).v))
include hk

theorem roots : PTime e fun a => (k a).roots := .lam h.whole.engine.roots (hk.weaken.app _ _ PTime.var.inl)

theorem shares : PTime e fun a => (k a).shares := .lam h.whole.engine.inputs
  (.lam h.whole.weaken.engine.ledger.setting.types (hk.weaken.weaken.app _ _ (PTime.var.weaken.pair .var).inl.inr))

theorem lane : PTime e fun a => (k a).lane :=
  .pair (.lam h.whole.lanes.geo.pRoots (hk.weaken.app _ _ (h.whole.weaken.pRoot .var).inl))
    (hk.app _ _ (PTime.const ()).inr.inr)

include hf

/-- The selected plaintexts and all the ciphertexts, if ℓ stands for the selected products of the noise factors. -/
theorem ct {ℓ : ∀ a, (S a).lanes.Live} (hℓ : PTime e ℓ) :
    PTime (ext e fun a => Leaf (S a).toSetting) (fun p => (k p.1).live (f p.1) (ℓ p.1) p.2) ∧
      PTime (ext e fun a => (S a).Tri) fun p => (k p.1).ct (f p.1) (ℓ p.1) p.2 := by
  have engine := h.whole.engine; have := h.roots hk
  have := hf.fst; have := hf.snd.fst; have := hf.snd.snd.fst; have := hf.snd.snd.snd
  have := (engine.weaken (ι := fun a => Final (S a).toSetting)).ledger.fewFinal.dec .var
  have := engine.ledger.setting.B.sized
  have live : PTime (ext e fun a => Leaf (S a).toSetting) fun p => (k p.1).live (f p.1) (ℓ p.1) p.2 := by
    unfold Shift.Maps.Keys.live; shift_time engine
  exact ⟨live, by unfold Shift.Maps.Keys.ct; shift_time engine⟩

omit hk hf in
/-- The first component does not read the selected products of the noise factors, so zeros can stand in for them. -/
theorem noItems : PTime e fun a => (0 : (S a).lanes.Live) :=
  have lanes := h.whole.lanes; have := lanes.points
  show PTime e (β := fun a => (S a).lanes.Live) fun _ _ _ _ _ => 0 by ptime

theorem data₁ : PTime e fun a => (k a).data₁ (f a) :=
  have := (h.ct hk hf h.noItems).2; have := h.whole.engine.points
  h.slotPub hf.snd.fst (by ptimes)

/-- The values of the wires. -/
theorem wval {ℓ : ∀ a, (S a).lanes.Live} (hℓ : PTime e ℓ) :
    PTime (ext e fun a => Wire (S a).toSetting) fun p => (k p.1).wval (f p.1) (ℓ p.1) p.2 := by
  have engine := h.whole.engine; have := h.parts; have := h.roots hk; have := hf.fst
  obtain ⟨_, ct⟩ := h.ct hk hf hℓ
  have : PTime e fun a => (k a).data (f a) (ℓ a) := h.slotPub hf.snd.fst ct
  unfold Shift.Maps.Keys.wval; ptimes [UParts.val]

/-- What the noise factors read of the wires. -/
theorem tabs_vals {ℓ : ∀ a, (S a).lanes.Live} (hℓ : PTime e ℓ) :
    PTime e (fun a => Routed.Maps.Keys.tabs (ρ a) (k a) (f a) (ℓ a)) ∧
      PTime e fun a => Routed.Maps.Keys.vals (ρ a) (k a) (f a) (ℓ a) := by
  have engine := h.whole.engine; have := h.parts
  have := h.final (h.roots hk) (h.shares hk) (h.data₁ hk hf)
  have : PTime e fun a => (k a).data (f a) (ℓ a) := h.slotPub hf.snd.fst (h.ct hk hf hℓ).2
  have sink : PTime e fun a => Routed.Maps.Keys.sinkTable (ρ a) (k a) (f a) := .lam (ULedger.sinks engine.ledger)
    (by unfold Routed.Maps.Keys.sinkTable Routed.Maps.Keys.fin; shift_time engine)
  exact ⟨h.whole.tabs sink (by ptime),
    h.whole.vals sink ((h.wval hk hf hℓ).pull (fun p : Σ a, (S a).Wr => ⟨p.1, p.2.1⟩) .self)⟩

/-! ## From the keys to the parts -/

/-- The revealed tables of the noise factors. -/
theorem onLanes : PTime e fun a => Routed.Maps.Keys.onLanes (ρ a) (k a) (f a) :=
  have ⟨tabs, vals⟩ := h.tabs_vals hk hf (h.tools.live (h.lane hk) hf.fst)
  h.tools.shown (h.lane hk) hf.fst tabs vals

theorem cellMsg {x : ∀ a, (S a).Shares} {l : ∀ a, (S a).A.chart.Lane} {V : α → Noise.Sym} (hl : PTime e l)
    (hV : PTime e V) : PTime e fun a => Routed.Maps.Keys.msg (ρ a) (k a) (f a) (x a) (.cell (l a) (V a)) := by
  have engine := h.whole.engine; have := h.roots hk; have := engine.points; have := engine.planted
  have := h.wval hk hf h.noItems
  refine PTime.constCases (f := fun V a => Routed.Maps.Keys.msg (ρ a) (k a) (f a) (x a) (.cell (l a) V))
    (fun V => ?_) hV
  cases V <;> dsimp only [Routed.Maps.Keys.msg, Shift.Maps.Keys.hat] <;> ptime

theorem keyMsg {x : ∀ a, (S a).Shares} {u : ∀ a, (S a).Us} {ty : ∀ a, (S a).Ty} {z : α → F2} {b : α → Bool}
    {y : ∀ a, (S a).Tgs (u a)} (valid : ∀ a, z a = 0 ∨ (u a).1.chain = .inp) (hx : PTime e x) (hu : PTime e u)
    (hty : PTime e ty) (hz : PTime e z) (hb : PTime e b) (hy : PTime e y) : PTime e fun a =>
      Routed.Maps.Keys.msg (ρ a) (k a) (f a) (x a) (.key (u a) (ty a) (z a) (b a) (y a) (valid a)) := by
  have engine := h.whole.engine; have := h.print; have := h.roots hk; have := h.shares hk
  have : PTime e fun a => (f a).c := hf.fst
  have second : PTime (ext e fun a => (S a).In) fun p ty (o : (S p.1).Tgs p.2.1 × (S p.1).Out p.2.1) =>
      x p.1 (p.2, ty) o.1 o.2 1 := by have := engine.outs; shift_time engine
  have use : PTime (sub e fun a => (u a).1.chain = .inp ∧ z a = (S a).side (f a).c (y a).1.2)
    fun p => (⟨u p.1, p.2.1⟩ : (S p.1).In) := hu.restrict
  dsimp only [Routed.Maps.Keys.msg]
  refine .dite (by ptime) (engine.restrict.ev (h.roots hk).restrict ?_) (by ptime)
  exact engine.restrict.inOut (x := fun p u ty o => x p.1 (u, ty) o.1 o.2 1)
    (second.pull (fun p : {a // _ ∧ _} => ⟨p.1, u p.1, p.2.1⟩) (ptree_sub.node use))
    use hty.restrict hz.restrict hb.restrict hy.restrict

/-- The message of every entry is computed, if x stands for the selected products of the sharings. -/
theorem msg {x : ∀ a, (S a).Shares} (hx : PTime e x) :
    PTime (ext e fun a => (S a).Entry) fun p => Routed.Maps.Keys.msg (ρ p.1) (k p.1) (f p.1) (x p.1) p.2 := by
  have engine := h.whole.engine; have := h.print; have := h.roots hk; have := h.shares hk
  have : PTime e fun a => (f a).c := hf.fst
  have := engine.points
  have := h.datum (h.roots hk) (h.shares hk) (h.data₁ hk hf)
  refine ptime_entryCases (fun a => Routed.Maps.Keys.msg (ρ a) (k a) (f a) (x a)) ?_ ?nrm ?_ ?key ?_ ?_
    (h.weaken.cellMsg hk.weaken hf.weaken PTime.var.fst PTime.var.snd) ?_
  case key =>
    exact (h.weaken (ι := fun a => KeyCode (S a))).keyMsg hk.weaken hf.weaken (fun p => p.2.1.2) hx.weaken (by ptime)
      (by ptime) (by ptime) (by ptime) (by ptime)
  case nrm => dsimp only [Routed.Maps.Keys.msg]; unfold Engine.dataOf Routed.Maps.Keys.dat; ptime
  all_goals dsimp only [Routed.Maps.Keys.msg]; ptime [UEngine.windows]

theorem entry {x : ∀ a, (S a).Shares} (hx : PTime e x) :
    PTime (ext e fun a => (S a).Entry) fun p => Routed.Maps.Keys.entry (ρ p.1) (k p.1) (f p.1) (x p.1) p.2 := by
  have engine := h.whole.engine; have := h.roots hk; have := h.msg hk hf hx
  have root := h.whole.entryRoot
  have := root.listed
  unfold Routed.Maps.Keys.entry; shift_time engine

/-- The selected products of all the sharings. -/
theorem products : PTime e fun a => (k a).products (f a) := by
  have engine := h.whole.engine; have := h.print; have := h.roots hk; have := h.shares hk
  have : PTime e fun a => (f a).c := hf.fst
  have : Unif.Listed (ext e fun a => (S a).In × (S a).Ty) fun p => (S p.1).Out p.2.1.1 :=
    engine.weaken.ledger.setting.outs (by ptime)
  unfold Shift.Maps.Keys.products onSide; shift_time engine

theorem partWith {x : ∀ a, (S a).Shares} (hx : PTime e x) :
    PTime e fun a => Shifts.partWith (ρ a) (k a) (f a) (x a) := by
  have engine := h.whole.engine; have := h.print; have := h.roots hk; have := h.shares hk
  unfold Shifts.partWith Shift.Maps.Keys.shared
  exact ptime_elim (.lam h.whole.entries (h.entry hk hf hx))
    (ptime_elim (.lam h.whole.sharedParts (by ptime)) (h.onLanes hk hf))

/-- **All the parts of the revealed tables are computed from the keys.** -/
theorem allParts : PTime e fun a => Shifts.parts (ρ a) (k a) (f a) := h.partWith hk hf (h.products hk hf)

end UMaps
end NoAdvice.Shifts
