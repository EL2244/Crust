import NoAdvice.Shifts.LaneHybrid
import NoAdvice.Shifts.Tables

/-! # Each part is hidden by its own keys

Fix all the keys except those that one part owns. An entry is then hidden by its roots, the aggregates of a sharing by
its keys and its roots, and the tables of the noise factors by theirs. This is the first half of Proposition 19.6. The
reduction knows the hidden bits here, because whoever drew the instance of the hint problem drew them too. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Whole Shift.Maps Fast
fold_notions
seal UPoly Routed.Print.datum

reuse Pke.IndependentFactors.Shift.Maps.Keys in ThreeXors.IndependentFactors.Shifts.Hybrids.HybridForNoiseFactors :
  law_lane

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {S : α → Whole} [∀ a, (S a).toSetting.IsCoded]
  [∀ a s, ((S a).τ.fall s).IsCoded] {ρ : α → Routes} {μ : ∀ a, Shift.Maps (S a) 0 1}

theorem ptime_curry {ι κ β : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]
    [∀ a, Coded (β a)] {v : ∀ a, ι a × κ a → β a} (hι : Unif.Listed e ι) (hκ : Unif.Listed e κ) (hv : PTime e v) :
    PTime e fun a i j => v a (i, j) := by ptime

variable [HasInput α] [HasInput α']

/-- The generator, the sharings and the tools of the noise factors are secure. -/
structure MapsHide (e : α → Unif.Tree) (μ : ∀ a, Shift.Maps (S a) 0 1) : Prop where
  law : SecureLaw e fun a => (S a).law
  sharings : SharingHides (ext e fun a => (S a).In × (S a).Ty) fun p => (μ p.1).maps p.2.1 p.2.2
  lanes : LanesHide e fun a => (μ a).lane

theorem MapsHide.pull (h : MapsHide e μ) {φ : α' → α} (hφ : Extends e' e φ) : MapsHide e' fun a => μ (φ a) where
  law := (secure_along h.law hφ :)
  sharings _ _ _ _ hψ := (h.sharings (hψ.trans (hφ.ext_map (ι := fun a => (S a).In × (S a).Ty))) :)
  lanes := (h.lanes.pull hφ :)

theorem MapsHide.weaken (h : MapsHide e μ) {ι : α → Type} [∀ a, Coded (ι a)] : MapsHide (ext e ι) fun p => μ p.1 :=
  (h.pull (Extends.fst (ι := ι)) :)

variable [∀ a, Coded (S a).Pb] [∀ a, MapsCoded (μ a)] (h : UMaps e ρ μ) (hides : MapsHide e μ)
include h hides

/-- Independent roots look uniform together. -/
theorem secure_roots {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {r : ∀ a, ι a → (S a).Rt}
    (hr : PTime e r) :
    Secure e (fun a => law fun (b : ∀ i, (S a).F.Key (S a).depth (r a i)) i => rootValue (S a).toEngine (r a i) (b i))
      fun a => law fun (t : ∀ i, Bl ((S a).F.rootWin (r a i))) i => (t i : (S a).Tb) := by
  have engine := h.whole.engine
  have each := engine.weaken (ι := ι)
  have root : PTime (ext e ι) fun p => r p.1 p.2 := hr.unlam
  exact Secure.pi (e := e) (fun a i => rootValue (S a).toEngine (r a i))
    (fun a i (t : Bl ((S a).F.rootWin (r a i))) => (t : (S a).Tb))
    (secure_root each (hides.weaken (ι := ι)).law root :) hr.listed (each.coins_key root :)
    (by shift_time engine) (by ptime) (by ptime)

variable {f : ∀ a, (S a).Fixed} (hf : PTime e fun a => ((f a).c, (f a).y, (f a).W, (f a).v))
  {k : ∀ a, (μ a).Keys} (hk : PTime e k)
include hf hk

/-- An entry is its message plus a sum of fresh roots, and the message lies in the span of these roots. -/
theorem entry_hidden {y : ∀ a, (S a).Entry} (hy : PTime e y) :
    Secure e (fun a => law fun c => parts (ρ a) (replace (k a) ((S a).ownEntry (y a)) c) (f a) (.inl (y a)))
      fun a => unifOn (y a).space := by
  have root : PTime e fun a => (y a).root := (h.whole.entryRoot.pull (fun a => ⟨a, y a⟩) hy.ptree_ext :)
  obtain ⟨msg, time, eq⟩ : ∃ msg : ∀ a, (S a).Tb, PTime e msg ∧
      ∀ a, Routed.Maps.Keys.msg (ρ a) (k a) (f a) ((k a).products (f a)) (y a) = msg a :=
    ⟨_, ((h.msg hk hf (h.products hk hf)).pull (fun a => ⟨a, y a⟩) hy.ptree_ext :), fun _ => rfl⟩
  have := h.whole.engine.points; have := root.listed
  refine (secure_image (secure_roots h hides root) fun a t => ∑ i, t i + msg a).congr (fun a => ?_) fun a => ?_
  · rw [← eq, ← law_entry]
    exact law_congr fun c => congrFun (parts_replace (ρ a) (k a) (f a) (i := .inl (y a)) nofun c) (.inl (y a))
  · have mem : msg a ∈ (y a).space := eq a ▸ Routed.Maps.Keys.msg_mem (ρ a) (products_fit (k a) (f a)) (y a)
    exact ((law_comp_congr (law_sum_iSup fun i => Bl ((S a).rootWin ((y a).raw i))) (· + msg a)).trans
      (law_comp (law_add_right (⟨msg a, mem⟩ : (y a).space)) Subtype.val)).symm

/-- Once its roots are replaced by uniform tables, a sharing hides its factors, even beside its selected products. -/
theorem sharing_hidden {x : ∀ a, (S a).In × (S a).Ty} (hx : PTime e x) :
    Secure e (fun a => law fun c => (Keys.shared (replace (k a) ((S a).ownShare (x a)) c) (x a),
        Keys.products (replace (k a) ((S a).ownShare (x a)) c) (f a) (x a)))
      fun a => law fun q : (∀ l, ((S a).share (x a).1.1 (x a).2).space l) × SharingCoins ((μ a).maps (x a).1 (x a).2) =>
        (fun l => (q.1 l : (S a).Tb), selected ((μ a).maps (x a).1 (x a).2) (fun y => (S a).side (f a).c y.1.2)
          (fun o => (q.2 o).1) fun o ν => (q.2 o).2 ν) := by
  have engine := h.whole.engine; have := engine.points; have := h.roots hk
  have : PTime e fun a => (f a).c := hf.fst
  have targets := engine.targets hx.fst.subtypeVal
  have symbols := engine.ledger.setting.idxs (Use.ptime_pass hx.fst.subtypeVal.subtypeVal)
  have sharing := h.print.sharing hx.fst hx.snd
  have left : PTime e fun a y => (S a).ev (k a).roots (((S a).norm (x a).1.1).left y (x a).2) := by ptime
  have right : PTime e fun a y => (S a).ev (k a).roots (((S a).norm (x a).1.1).right y (x a).2) := by ptime
  have sides : PTime e fun a (y : (S a).Tgs (x a).1.1) => (S a).side (f a).c y.1.2 := by ptime
  have named : PTime e fun a => symbolRoot (x a) := .lam (targets.prod symbols) <|
    show PTime (ext e fun a => (S a).Tgs (x a).1.1 × (S a).SIdx (x a).1.1.1.pass)
      fun p => Root.shr (x p.1).1.1.1 (x p.1).2 p.2.1.1 p.2.2 by ptime
  have := engine.sides (ty := fun a => (x a).2) hx.fst
  have keys : Coins e fun a => ∀ y, ((μ a).maps (x a).1 (x a).2).K y := by have := sharing.coins; ptime
  have : PTime (ext (ext e fun a => ∀ y, ((μ a).maps (x a).1 (x a).2).K y)
      fun p => (S p.1).Tgs (x p.1).1.1 × (S p.1).SIdx (x p.1).1.1.1.pass → (S p.1).Tb) fun q y ν => q.2 (y, ν) :=
    ptime_curry ((targets.pull _ ptree_ext).pull _ ptree_ext) ((symbols.pull _ ptree_ext).pull _ ptree_ext) .var
  have roots := (secure_roots h hides named).step (e := e) (fun a => sharingView (k a) (f a) (x a))
    keys (by unfold sharingView; ptime [USharing.aggregates, USharing.selected])
  have factors := hides.sharings (φ := fun a => ⟨a, x a⟩) ⟨hx.ptree_ext, fun _ => rfl⟩ _ _ _ sides left right
    (fun a y => Symbols.eval_mem_iSup ((S a).F.valid_value _) (Engine.left_mem_shLeft (x a).1 (x a).2 y))
    fun a y => Symbols.eval_mem_iSup ((S a).F.valid_value _) (Engine.right_mem_shRight (x a).1 (x a).2 y)
  refine (roots.congr (fun a => law_sharing (k a) (f a) (x a)) fun a => ?_).trans factors
  exact law_eq_of_inverse (fun ω => (fun y => (ω y).1, fun i => (ω i.1).2 i.2)) fun p y => (p.1 y, fun ν => p.2 (y, ν))

/-- The wires that feed the noise factors depend on their keys only through the selected products. -/
theorem lanes_hidden :
    Secure e (fun a => law fun c => Routed.Maps.Keys.onLanes (ρ a) (replace (k a) (S a).ownLanes c) (f a))
      fun a => unifIn (S a).lanes.space := by
  obtain ⟨tabs, vals⟩ := (h.weaken (ι := fun a => (S a).lanes.Live)).tabs_vals (f := fun p => f p.1)
    hk.weaken hf.weaken .var
  have all := lanes_hide (tab := fun a => Routed.Maps.Keys.tabs (ρ a) (k a) (f a))
    (val := fun a => Routed.Maps.Keys.vals (ρ a) (k a) (f a)) (c := fun a => (f a).c) h.tools
    (fun a => (S a).lanes_good) hf.fst tabs vals hides.lanes
    fun a κ => ⟨_, Routed.Maps.Keys.lane_runs (ρ a) (k a) (f a) fun u => (μ a).lane.item_mem (S a).lanes_good κ u _⟩
  refine all.congr (fun a => law_eq_of_unif _ (law_lane (k a)) fun c => ?_) fun _ => rfl
  obtain ⟨tabs, vals⟩ := Routed.Maps.Keys.tabs_vals_congr (ρ a) (f := f a) (k := replace (k a) (S a).ownLanes c)
    (k' := k a) fun o lt => replace_of_notMem (k a) c fun mem => lt.ne' (rank_ownLanes (f a).c o mem)
  rw [Routed.Maps.Keys.onLanes, tabs, vals]

end NoAdvice.Shifts
