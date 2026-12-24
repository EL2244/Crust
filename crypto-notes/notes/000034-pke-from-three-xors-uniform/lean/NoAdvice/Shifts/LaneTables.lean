import NoAdvice.Shifts.LaneIndices

/-! # Computing the tables of the noise factors

All the tables of the noise factors are sums and products of what the five tools compute from their keys. We compute
them in the order of Proposition 19.2(b). -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

/-- Codes for the keys of the tools. -/
class KeysCoded {X : Type} [Fintype X] [DecidableEq X] {T : Lane.Setting X} (m : Lane.Print T 0 1) : Type where
  [root : ∀ r, Coded (m.PKey r)] [cell : ∀ x, Coded (m.ν.Key x)] [debt : ∀ d, Coded (m.μ₁.Key d)]
  [pair : ∀ v, Coded (m.μ₂.Key v)] [share : Coded m.η.Ω] [side : ∀ j, Coded (m.μ₃.Key j)]

attribute [instance_reducible, instance] KeysCoded.root KeysCoded.cell KeysCoded.debt KeysCoded.pair KeysCoded.share
  KeysCoded.side

/-- The atoms under the keys k, if the sharing has the products U on the selected sides. -/
def summand {X : Type} [Fintype X] [DecidableEq X] {T : Lane.Setting X} (m : Lane.Print T 0 1) (c : T.V → F2)
    (tab : T.Live → T.Tabs) (val : T.Live → T.Vals) (k : m.Key) (U : T.share.J → Fin 2 → Table X) (i : T.Atom) :
    Table X := m.atom c tab val k i + Lane.sidePart U i

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]

section Copy
variable {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {σ : ∀ a, Copy (P a)} [∀ a o, Coded ((σ a).Post o)]
  {d : ∀ a, (P a).Data} (hZ : Unif.Listed e fun a => X a → F2) (src : PTime e fun a => (σ a).src) (hd : PTime e d)
include hZ src hd

theorem ptime_datum : PTime (ext e fun a => (P a).O) fun p => (σ p.1).datum (d p.1) p.2 := by
  have := src.unlam.listed
  unfold Copy.datum
  ptime

/-- The posts of a copy are computed from its keys and its data. -/
theorem ptime_posts [∀ a, Coded (σ a).Comp] {μ : ∀ a, (σ a).Maps 0 1} [∀ a o, Coded ((μ a).Key o)]
    {k : ∀ a o, (μ a).Key o} (h : UCopy e μ) (hk : PTime e k) :
    PTime (ext e fun a => (P a).O) fun p => (μ p.1).post p.2 (k p.1 p.2) (d p.1) := by
  have := ptime_datum hZ src hd
  have := this.listed
  unfold Copy.Maps.post
  ptime

end Copy

variable [∀ a, DecidableEq (X a)] {T : ∀ a, Lane.Setting (X a)} [∀ a, LanesCoded (T a)]

/-- What the products U contribute to the atoms. -/
theorem ULanes.sidePart (h : ULanes e T) {U : ∀ a, (T a).share.J → Fin 2 → Table (X a)} (hU : PTime e U) :
    PTime e fun a => Lane.sidePart (U a) := by
  have zero : PTime e fun a => (0 : Table (X a)) := .lam h.points (.const 0)
  have sides : PTime e fun a => Lane.sides (U a) := by unfold Lane.sides; ptime
  have none {ι : α → Type} [∀ a, Coded (ι a)] (t : ∀ a, ι a → (T a).Slot) (ht : PTime (ext e ι) fun p => t p.1 p.2) :
      PTime (ext e ι) fun p (_ : (T p.1).Part (t p.1 p.2)) => (0 : Table (X p.1)) :=
    .lam (h.partClass.listed.pull (fun p : Σ a, ι a => ⟨p.1, t p.1 p.2⟩) (ptree_ext.node ht) :) zero.weaken.weaken
  have slots := slotCases T (fun ι _ t => PTime (ext e ι) fun p i => Lane.sidePart (U p.1) (.inl ⟨t p.1 p.2, i⟩))
    (fun t => ptree_sumCases (f := fun p => enc fun i => Lane.sidePart (U p.1) (.inl ⟨t p.1 p.2, i⟩)))
    (none (fun _ x => .root x) PTime.var.inl) (none (fun _ x => .cell x) PTime.var.inl.inr)
    (none (fun _ x => .debt x) PTime.var.inl.inr.inr) (none (fun _ x => .pair x) PTime.var.inl.inr.inr.inr)
    (ptime_datum h.points h.thirdSrc sides :) (none (fun _ x => .frame x) PTime.var.inl.inr.inr.inr.inr.inr)
    (none (fun _ x => .lane x) PTime.var.inr.inr.inr.inr.inr.inr)
  exact .lam h.atoms <| ptree_sumCases (f := fun p : Σ a, (T a).Atom => enc (Lane.sidePart (U p.1) p.2))
    (slots.unlam.pull _ (ptree_ext_sigma (δ := fun a => (T a).Part))) zero.weaken

/-- The keys of the five tools and of the roots can be drawn, and their tables are computed. -/
structure ULaneTools (e : α → Unif.Tree) (m : ∀ a, Lane.Print (T a) 0 1) [∀ a, KeysCoded (m a)] : Prop where
  lanes : ULanes e T
  opening : UOpen e fun a => (m a).ν
  norm : UCopy e fun a => (m a).μ₁
  second : UCopy e fun a => (m a).μ₂
  share : UShare e fun a => (m a).η
  third : UCopy e fun a => (m a).μ₃
  rootKey : Coins (ext e fun a => (T a).PRoot) fun p => (m p.1).PKey p.2
  rootValue : PTime (ext (ext e fun a => (T a).PRoot) fun p => (m p.1).PKey p.2) fun q => (m q.1.1).p q.1.2 q.2

namespace ULaneTools
variable {m : ∀ a, Lane.Print (T a) 0 1} [∀ a, KeysCoded (m a)] (h : ULaneTools e m) {k : ∀ a, (m a).Key}
  {c : ∀ a, (T a).V → F2} {lam : ∀ a, (T a).Core} {b : α → Bool} {z : α → F2} {u : ∀ a, (T a).Prim}
  {n : ∀ a, (T a).Name} {l : ∀ a, (T a).Ln}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : ULaneTools e' fun a => m (φ a) :=
  have one := hφ.ext_map fun a => (T a).PRoot
  ⟨h.lanes.pull φ hφ, h.opening.pull φ hφ, h.norm.pull φ hφ, h.second.pull φ hφ, h.share.pull φ hφ, h.third.pull φ hφ,
    h.rootKey.pull _ one, h.rootValue.pull _ (one.ext_map fun p => (m p.1).PKey p.2)⟩

attribute [ptime] opening norm second share third

set_option hygiene false in
/-- `ptime`, with the indices of the noise factors and the points of the tables at hand. -/
local macro "lane_time" : tactic => `(tactic| (have := h.lanes; have := this.points; ptime))

theorem own : Coins e fun a => (m a).Own := by have := h.lanes.H₀; have := h.lanes.Q₀; lane_time

/-- All the keys can be drawn. -/
theorem coins : Coins e fun a => (m a).Key := (Coins.pi h.lanes.geo.pRoots h.rootKey).prod h.own

variable (hk : PTime e k)
include hk

/-! ## What each key gives, and the merged factors -/

@[ptime] theorem cell {x : ∀ a, (T a).Cell} (hx : PTime e x) : PTime e fun a => (m a).cell (k a) (x a) := by
  unfold Lane.Print.cell; ptime

@[ptime] theorem root {r : ∀ a, (T a).PRoot} (hr : PTime e r) : PTime e fun a => (m a).root (k a) (r a) :=
  h.rootValue.pull (fun a => ⟨⟨a, r a⟩, (k a).1 (r a)⟩) (hr.ptree_ext.node (hk.fst.app _ _ hr))

@[ptime] theorem out₂ {v : ∀ a, (T a).Pair} (hv : PTime e v) (hl : PTime e lam) (hb : PTime e b) :
    PTime e fun a => (m a).out₂ (k a) (v a) (lam a) (b a) := by
  have := h.lanes.secondComp.app _ _ hl
  unfold Lane.Print.out₂ Lane.Setting.ix; ptime

@[ptime] theorem out₃ (hu : PTime e u) (hz : PTime e z) (hl : PTime e lam) (hb : PTime e b) :
    PTime e fun a => (m a).out₃ (k a) (u a) (z a) (lam a) (b a) := by
  have := h.lanes.thirdComp.app _ _ hl
  unfold Lane.Print.out₃ Copy.Maps.merged Lane.Setting.ix Lane.Setting.side; lane_time

@[ptime] theorem item (hu : PTime e u) (hz : PTime e z) (hl : PTime e lam) (hb : PTime e b) :
    PTime e fun a => (m a).item (k a) (u a) (z a) (lam a) (b a) := by unfold Lane.Print.item; ptime

@[ptime] theorem live (hc : PTime e c) : PTime e fun a => (m a).live (k a) (c a) :=
  show PTime e fun a u lam b => (m a).item (k a) u (c a u.2) lam b by lane_time

@[ptime] theorem midTable {i : ∀ a, (T a).norm.Comp} {s : α → Fin 2} (hn : PTime e n) (hi : PTime e i)
    (hs : PTime e s) : PTime e fun a => (m a).midTable (k a) (n a) (i a) (s a) := by
  unfold Lane.Print.midTable Copy.Maps.merged; lane_time

/-! ## The data of the copies and of the sharing -/

theorem debtTable {tab : ∀ a, (T a).Tabs} (ht : PTime e tab) :
    PTime (ext e fun a => (T a).Debt) fun p => (m p.1).debtTable (k p.1) (tab p.1) p.2 () := by
  have := h.lanes.geo.root
  have := h.lanes.geo.leg
  refine ptree_sumCases (f := fun p : Σ a, (T a).Debt => enc ((m p.1).debtTable (k p.1) (tab p.1) p.2 ()))
    (Lane.Geo.VDebt.ptimeCases (f := fun (p : Σ a, (T a).VDebt × (T a).Ed) y =>
      (m p.1).debtTable (k p.1) (tab p.1) (.inl (y, p.2.2)) ()) PTime.var.fst ?_ ?_ ?_ ?_)
    (Lane.Geo.IDebt.ptimeCases (f := fun (p : Σ a, (T a).IDebt) y => (m p.1).debtTable (k p.1) (tab p.1) (.inr y) ())
      .var ?_ ?_ ?_) <;> dsimp only [Lane.Print.debtTable, Lane.Geo.VDebt.site] <;> lane_time

@[ptime] theorem normData {tab : ∀ a, (T a).Tabs} (ht : PTime e tab) :
    PTime e fun a => (m a).normData (k a) (tab a) := by
  have := h.debtTable hk ht
  have cell : PTime (ext e fun a => (T a).Debt) fun p => (T p.1).debts.cell p.2 := UGeo.cell .var
  have pair := (h.opening.pull _ ptree_ext).pair cell (hk.snd.fst.weaken.app _ _ cell) .var
  exact PTime.congr (f := fun a => (fun i : (T a).Debt × Unit × (T a).opening.Comp =>
      (m a).debtTable (k a) (tab a) i.1 () * (m a).ν.pair _ ((k a).2.1 ((T a).debts.cell i.1)) i.1 i.2.2 0,
    fun j : (T a).Debt × (T a).opening.Comp => (m a).ν.pair _ ((k a).2.1 ((T a).debts.cell j.1)) j.1 j.2 1))
    (by lane_time) fun a => by simp [Lane.Print.normData, Debts.data]

@[ptime] theorem pairData : PTime e fun a => (m a).pairData (k a) := by unfold Lane.Print.pairData; lane_time

@[ptime] theorem primData : PTime e fun a => (m a).primData (k a) := by unfold Lane.Print.primData; lane_time

/-- The products of the sharing on the selected sides. -/
theorem products (hc : PTime e c) : PTime e fun a => ((m a).shared (c a) (k a) (k a).2.2.2.2.1).2 := by
  dsimp only [Lane.Print.shared]
  unfold Share.live; lane_time

/-- The products on the other sides, as data of the third copy. -/
theorem otherSides (hc : PTime e c) : PTime e fun a =>
    Lane.sides ((T a).share.live (fun u => c a u.2 + 1) ((m a).η.prod (k a).2.2.2.2.1 ((m a).primData (k a)))) := by
  unfold Lane.sides Share.live; lane_time

/-! ## Masks, and what is planted under them -/

@[ptime] theorem mask (hn : PTime e n) (hb : PTime e b) : PTime e fun a => (m a).mask (k a) (n a) (b a) := by
  unfold Lane.Print.mask; lane_time

@[ptime] theorem maskH {g : ∀ a, (T a).G} (hg : PTime e g) : PTime e fun a => (m a).maskH (k a) (g a) := by
  unfold Lane.Print.maskH; lane_time

theorem w (hl : PTime e l) : PTime e fun a => (m a).w (k a) (l a) := by unfold Lane.Print.w; lane_time

theorem shift (hl : PTime e l) : PTime e fun a => (m a).z (k a) (l a) := by unfold Lane.Print.z; lane_time

/-- The terms that do not depend on the hidden bits are computed without them. -/
theorem known {ϱ : ∀ a, (T a).G → Table (X a)} (hϱ : PTime e ϱ) (hl : PTime e l) :
    PTime e fun a => (m a).known (k a) (ϱ a) (l a) := by
  have := h.w hk hl
  unfold Lane.Print.known; lane_time

@[ptime] theorem hat {val : ∀ a, (T a).Vals} (hc : PTime e c) (hv : PTime e val) (hn : PTime e n) (hl : PTime e lam)
    (hb : PTime e b) : PTime e fun a => (m a).hat (k a) (c a) (val a) (n a) (lam a) (b a) := by
  refine .constCases (f := fun b a => (m a).hat (k a) (c a) (val a) (n a) (lam a) b) (fun b => ?_) hb
  refine .sumCases (f := fun a n => (m a).hat (k a) (c a) (val a) n (lam a) b) hn ?_ ?_ <;> cases b <;>
    dsimp only [Lane.Print.hat, Lane.Setting.bit, Lane.Setting.tailVal] <;> lane_time

theorem under : PTime (ext e fun a => (T a).PRoot) fun p => (m p.1).under (k p.1) p.2 := by
  unfold Lane.Print.under; ptime

variable {tab : ∀ a, (T a).Live → (T a).Tabs} {val : ∀ a, (T a).Live → (T a).Vals} (hc : PTime e c)
include hc

theorem underCell (hv : PTime e fun a => val a ((m a).live (k a) (c a))) :
    PTime (ext e fun a => (T a).Cell) fun p => (m p.1).underCell (c p.1) (val p.1) (k p.1) p.2 := by
  have zero : PTime e fun a => (0 : Table (X a)) := .lam h.lanes.points (.const 0)
  exact PTime.var.sumElim zero.weaken.weaken (PTime.var.sumElim zero.weaken.weaken.weaken (by ptime))

/-! ## The atoms and the revealed tables -/

/-- The parts of each slot, under the key of that slot. -/
theorem entry (ht : PTime e fun a => tab a ((m a).live (k a) (c a)))
    (hv : PTime e fun a => val a ((m a).live (k a) (c a))) : PTime (ext e fun a => (T a).Slot)
      fun p => (m p.1).entry (c p.1) (tab p.1) (val p.1) (k p.1) p.2 ((m p.1).coin (k p.1) p.2) := by
  have root : PTime (ext e fun a => (T a).PRoot)
      fun p (_ : Unit) => (m p.1).root (k p.1) p.2 + (m p.1).under (k p.1) p.2 := by have := h.under hk; lane_time
  have cell : PTime (ext e fun a => (T a).Cell) fun p (o : Option ((T p.1).opening.Post p.2)) =>
      o.elim ((m p.1).cell (k p.1) p.2) ((m p.1).ν.post p.2 ((k p.1).2.1 p.2)) +
        o.elim ((m p.1).underCell (c p.1) (val p.1) (k p.1) p.2) fun _ => 0 := by
    have := h.underCell hk hc hv
    have := h.lanes.opening.win.listed
    lane_time
  have frame : PTime (ext e fun a => (T a).G) fun p (_ : Unit) => ((k p.1).2.2.2.2.2.2.1 p.2).1 := by ptime
  have lane : PTime (ext e fun a => (T a).Ln × Bool) fun p (_ : Unit) => ((k p.1).2.2.2.2.2.2.2 p.2).1 := by ptime
  let F (a) (t : (T a).Slot) := (m a).entry (c a) (tab a) (val a) (k a) t ((m a).coin (k a) t)
  exact slotCases T (fun ι _ t => PTime (ext e ι) fun p => F p.1 (t p.1 p.2))
    (fun t => ptree_sumCases (f := fun p => enc (F p.1 (t p.1 p.2)))) root cell
    (ptime_posts h.lanes.points h.lanes.normSrc (h.normData hk ht) h.norm hk.snd.snd.fst :)
    (ptime_posts h.lanes.points h.lanes.secondSrc (h.pairData hk) h.second hk.snd.snd.snd.fst :)
    (ptime_posts h.lanes.points h.lanes.thirdSrc (h.otherSides hk hc) h.third hk.snd.snd.snd.snd.snd.fst :) frame lane

theorem summand {U : ∀ a, (T a).share.J → Fin 2 → Table (X a)} (ht : PTime e fun a => tab a ((m a).live (k a) (c a)))
    (hv : PTime e fun a => val a ((m a).live (k a) (c a))) (hU : PTime e U) :
    PTime e fun a => summand (m a) (c a) (tab a) (val a) (k a) (U a) := by
  have : PTime (ext e fun a => (T a).Atom) fun p => (m p.1).atom (c p.1) (tab p.1) (val p.1) (k p.1) p.2 :=
    ptree_sumCases (f := fun p : Σ a, (T a).Atom => enc ((m p.1).atom (c p.1) (tab p.1) (val p.1) (k p.1) p.2))
      ((h.entry hk hc ht hv).unlam.pull _ (ptree_ext_sigma (δ := fun a => (T a).Part)))
      (h.share.pub hk.snd.snd.snd.snd.fst (h.primData hk)).unlam
  have := (h.lanes.sidePart hU).unlam
  exact .lam h.lanes.atoms (by unfold Shifts.summand; lane_time)

/-- The revealed tables are computed from the keys, the hidden bits and the wire tables. -/
theorem shown {tab : ∀ a, (T a).Tabs} {val : ∀ a, (T a).Vals} (ht : PTime e tab) (hv : PTime e val) :
    PTime e fun a => (m a).shown (k a) (c a) (tab a) (val a) := by
  have all := h.summand (tab := fun a _ => tab a) (val := fun a _ => val a) hk hc ht hv (h.products hk hc)
  have sums := ptime_fiberSum (dec := fun _ _ => Classical.dec _) (e := ext e fun a => (T a).Shown)
    (h.lanes.points.pull _ ptree_ext) h.lanes.atomClass.weaken all.weaken .var
  refine .lam h.lanes.shown (sums.congr fun p => ?_)
  unfold Shifts.summand
  convert (m p.1).shown_eq (c p.1) (fun _ => tab p.1) (fun _ => val p.1) (k p.1) p.2

omit hc in
/-- The aggregates need neither the hidden bits nor the values of the wires. -/
theorem letter {tab : ∀ a, (T a).Tabs} (ht : PTime e tab) : PTime e fun a => (m a).letter (k a) (tab a) :=
  have all := h.shown (c := fun _ _ => 0) (val := fun _ _ => 0) hk (by lane_time) ht (by lane_time)
  .lam h.lanes.letters (all.weaken.app _ (fun p : Σ a, (T a).Letter => .inl p.2) PTime.var.inl :)

end ULaneTools

end NoAdvice.Shifts
