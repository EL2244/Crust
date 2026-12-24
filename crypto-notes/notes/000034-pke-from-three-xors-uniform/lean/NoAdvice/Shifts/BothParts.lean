import NoAdvice.Method.FastTime
import NoAdvice.Shifts.Forest
import NoAdvice.Shifts.LaneBoards

/-! # The first component and the noise factors together

The first component hands its final tables and its wires to the noise factors, and takes over their roots. Both
directions are computed. These are the maps of Lemma 19.3(c) that connect the two. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Fast
fold_notions
seal UPoly

section
variable (S : Whole) [S.toSetting.IsCoded]

instance : (S.D.geo (Lane.Data.outputs S.B)).IsCoded := Lane.Data.instIsCodedGeo S.D _
instance [c : ∀ s, (S.τ.fall s).IsCoded] : (S.D.coding S.τ S.ν).IsCoded := { fall := c }
instance [∀ s, (S.τ.fall s).IsCoded] : LanesCoded S.lanes := codingCoded (S.D.coding S.τ S.ν)

end

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {S : α → Whole} [∀ a, (S a).toSetting.IsCoded]
  [∀ a s, ((S a).τ.fall s).IsCoded]

/-- All the indices, names and windows of the reduction are computed. This does not need the gates of the circuits. -/
structure UWhole (e : α → Unif.Tree) (S : α → Whole) [∀ a, (S a).toSetting.IsCoded] [∀ a s, ((S a).τ.fall s).IsCoded] :
    Prop where
  engine : UEngine e fun a => (S a).toEngine
  data : UData e fun a => (S a).D
  coding : UCoding e fun a => (S a).D.coding (S a).τ (S a).ν
  node : PTime e fun a => (S a).ν.node
  debt : PTime e fun a => (S a).ν.debt
  blank : PTime e fun a => (S a).ν.blank

/-- Polynomially many computed windows span a space whose generators are computed. -/
theorem uSpan_few {X β : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (β a)]
    {P : ∀ a, β a → Prop} {W : ∀ a, β a → Finset (X a)} (hZ : Unif.Listed e fun a => X a → F2) (hP : UFew e P)
    (hW : PTime (ext e β) fun p => W p.1 p.2) : USpan e fun a => ⨆ (x) (_ : P a x), Bl (W a x) := by
  have ⟨l, _, mem⟩ := hP
  have finite (a) : Finite {x // P a x} :=
    .of_injective (fun x => (⟨x.1, List.mem_toFinset.2 ((mem a _).2 x.2)⟩ : (l a).toFinset))
      fun _ _ eq => Subtype.ext (Subtype.mk.inj eq)
  simp only [iSup_subtype']
  exact .iSup hP.listed (uSpan_blind (hZ.pull _ ptree_ext) (by ptime))

theorem pdec_exists_some {β : α → Type} [∀ a, Coded (β a)] {o : ∀ a, Option (β a)} {P : ∀ a, β a → Prop}
    (ho : PTime e o) (hP : PDec (ext e β) fun p => P p.1 p.2) : PDec e fun a => ∃ x, o a = some x ∧ P a x :=
  PDec.congr (p := fun a => ((o a).elim false fun x => decide (P a x)) = true) (by ptime) fun a => by
    cases o a <;> simp

theorem ptime_weightOr {β : α → Type} [∀ a, Coded (β a)] {l : ∀ a, Option (List (β a))} {n : α → ℕ} {w : ∀ a, β a → ℕ}
    (hl : PTime e l) (hn : PTime e n) (hw : PTime (ext e β) fun p => w p.1 p.2) :
    PTime e fun a => (l a).elim (n a) fun l => (l.map (w a)).sum := by ptime

namespace UWhole
variable (h : UWhole e S)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UWhole e' fun a => S (φ a) :=
  ⟨h.engine.pull φ hφ, h.data.pull φ hφ, h.coding.pull φ hφ, h.node.pull φ hφ, h.debt.pull φ hφ, h.blank.pull φ hφ⟩

theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UWhole (ext e ι) fun p => S p.1 := h.pull _ ptree_ext

/-- The rank of a stack of wires is exponential in the depth of the circuits, which is logarithmic. -/
theorem siteRank : PTime e fun a (σ : (S a).D.Site) => ((S a).D.geo (Lane.Data.outputs (S a).B)).rank σ := by
  have setting := h.engine.ledger.setting
  obtain ⟨k, le⟩ := setting.low (i := fun a => (S a).d₀) (fun p => p.R - 1) fun _ => le_rfl
  have small : PBound e fun a => 3 ^ ((S a).E + 3 + k) := (h.data.wires.few.mul (.const (3 ^ k))).of_le fun a =>
    (pow_add ..).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 3 ≤ 2 * (_ + 1) + 2 by omega) _))
  have top : PTime e fun a => 3 ^ ((S a).E + 1 + 1) := .powNat (.const 3) setting.E.succ.succ
    (small.of_le fun _ => Nat.pow_le_pow_right (by omega) (by omega))
  have each : PTime (ext e fun a => (S a).Wr) fun p => 3 ^ p.2.1.level := .powNat (.const 3) h.data.wires.level <|
    (small.pull _ ptree_ext).of_le fun ⟨a, g⟩ => Nat.pow_le_pow_right (by omega) <| by
      have : (S a).d₀ ≤ k := le a
      obtain ⟨_ | _ | _, valid⟩ := g <;> simp only [Wire.level, Setting.L₀]
      exacts [by omega, by omega, by have := valid.2.2; omega]
  have stack : PTime (ext e fun a => (S a).D.Site) fun p => p.2.1.x := by ptime
  refine .lam h.data.sites ((ptime_weightOr (w := fun (p : Σ a, (S a).D.Site) (g : (S p.1).Wr) => 3 ^ g.1.level)
    stack top.weaken (each.pull _ (PTree.ext_map ptree_ext _))).congr ?_)
  rintro ⟨a, ⟨_, _ | _, _, _⟩, _⟩ <;> rfl

/-- The noise factors are constructible (Proposition 19.2(a)). -/
theorem lanes : ULanes e fun a => (S a).lanes := by
  have data := h.data
  have sys := data.sys
  have := sys.me
  have := (data.geo fun a => Lane.Data.outputs (S a).B).names
  refine uLanes_coding h.coding h.engine.points h.siteRank ?_ ?_ (.lam data.cores .var) <;>
  refine uSpan_few (h.engine.points.pull _ ptree_ext) ((sys.sized.pull _ ptree_ext).fewHCell.filter ?_) (by ptime) <;>
  simp only [Set.mem_range] <;> ptime

/-- The cuts at which the noise factors ask for pads are computed. -/
theorem cuts : UCuts e fun a => (S a).D.coding (S a).τ (S a).ν := by
  have data := h.data
  have sys := data.sys
  have := sys.me; have world := sys.world; have := sys.sized.datum; have := world.sys
  have := world.sys.zone; have := world.high
  refine ⟨h.node, h.debt, h.blank, ?_, fun i => ?_⟩ <;>
  dsimp only [Lane.Data.coding, Lane.Data.target, Code.target, Lane.Data.helperOf] <;> ptime

/-- Every root of the noise factors is a root of the first component. -/
@[ptime] theorem pRoot {r : ∀ a, (S a).lanes.PRoot} (hr : PTime e r) : PTime e fun a => (S a).pRoot (r a) := by
  have data := h.data
  have := data.sys
  replace hr : PTime e (β := fun a => ((S a).D.geo (Lane.Data.outputs (S a).B)).PRoot) r := hr
  refine Root.ptime_lane ?_ ?_ ?_ <;> dsimp only [Whole.owes, Lane.Data.pCell] <;> ptime

/-- For each such root, the first component knows the frame and the selector with which it has to cancel it. -/
theorem owes : PTime (ext e fun a => (S a).lanes.PRoot) (fun p => (S p.1).owes.root p.2) ∧
    PTime (ext e fun a => (S a).lanes.PRoot) (fun p => (S p.1).owes.frame p.2) ∧
    PTime (ext e fun a => (S a).lanes.PRoot) fun p => (S p.1).owes.sel p.2 := by
  have engine := h.engine
  have data := h.data
  have lanes := h.lanes
  have sys := data.sys
  have := sys.me
  have root : PTime (ext e fun a => (S a).lanes.PRoot) fun p => (S p.1).owes.root p.2 := h.weaken.pRoot .var
  have frame : PTime (ext e fun a => (S a).lanes.PRoot) fun p => (S p.1).owes.frame p.2 := by
    have cell : PTime (ext e fun a => (S a).lanes.PRoot) fun p => (S p.1).owes.cell p.2 := (PTree.snd root).fst
    unfold Owed.frame; ptime
  have sel : PTime (ext e fun a => (S a).lanes.PRoot) fun p => (S p.1).owes.sel p.2 := by
    have bits := engine.ledger.setting.bits
    refine ptree_sumCases (PTime.optionMap ((lanes.geo.scal.weaken.app _ _ PTime.var.fst.fst).app _ _ PTime.var.fst.snd)
      (engine.weaken.weaken.ledger.setting.selBit .var)) (PTime.some (PTime.congr
      (f := fun p : Σ a, (Lane.Conts (S a).B × (S a).V) × Lane.Cores (S a).w (S a).J × F2 =>
        Sel.ofOnes {p.2.1.2} {fun v => if v = p.2.1.2 then p.2.2.2 else 0}) (by ptime) fun p => ?_))
    refine congrArg (Sel.mk _) (funext fun c => if_congr ?_ rfl rfl)
    simp only [Finset.mem_singleton, Obf.restrictTo, funext_iff]
    exact ⟨fun eq v => by split_ifs with same <;> simp [*], fun eq => by simpa using eq p.2.1.2⟩
  exact ⟨root, frame, sel⟩

/-- What the first component owes for the shift and for the roots of the noise factors. -/
theorem start : UPoly (ext e fun a => Bin (S a).toSetting) fun p => (S p.1).toEngine.start (S p.1).owes p.2 := by
  have engine := h.engine; have ⟨_, _, _⟩ := h.owes
  have : Unif.Listed e fun a => (S a).lanes.PRoot := h.lanes.geo.pRoots
  have shift : UPoly e fun a => (S a).shiftP := by unfold Engine.shiftP; shift_time engine
  unfold Engine.start
  ptime [pdec_exists_some]

variable {C : ∀ a, (S a).Sink → (S a).Tb} (hC : PTime e C)
include hC

/-- The tables on the edges of the programs, from the final tables C and the coefficients of the wires. -/
theorem tabs {coef : ∀ a, (S a).Wr → Edge (S a).toSetting → (S a).Tb}
    (hcoef : PTime (ext (ext e fun a => (S a).Wr) fun p => Edge (S p.1).toSetting) fun q => coef q.1.1 q.1.2 q.2) :
    PTime e (β := fun a => (S a).lanes.Tabs) fun a => (S a).D.tabs (C a) (coef a) := by
  have engine := h.engine
  have := engine.points; have := h.data.sites; have := ULedger.edges engine.ledger
  refine PTime.congr (f := fun a (σ : (S a).D.Site) (d : Option (Edge (S a).toSetting)) =>
    σ.1.x.elim (d.elim (σ.1.ρ.elim (C a) fun _ => 1) fun _ => 0) fun r => r.head?.elim 0 fun g =>
      d.elim (if g.1.level = 0 then 1 else 0) fun d => if g.1.level = 0 then 0 else coef a g d) (by ptime)
    fun a => funext₂ ?_
  rintro ⟨⟨_, _ | _ | _, _, _⟩, _⟩ (_ | _) <;> rfl

/-- The values at the vertices of the programs, from the final tables C and the values of the wires. -/
theorem vals {val : ∀ a, (S a).Wr → (S a).Tb} (hval : PTime (ext e fun a => (S a).Wr) fun p => val p.1 p.2) :
    PTime e (β := fun a => (S a).lanes.Vals) fun a => (S a).D.vals (C a) (val a) := by
  have := h.engine.points; have := h.data.sites; have := h.data.toUPrograms
  refine PTime.congr (f := fun a (σ : (S a).D.Site) => σ.1.x.elim ((σ.1.ρ.elim (C a) fun _ => 1) *
      ((((S a).D.heads σ.1.ρ).wire false).elim 1 (val a) * (((S a).D.heads σ.1.ρ).wire true).elim 1 (val a)))
    fun r => (r.map (val a)).prod) (by ptime) fun a => funext ?_
  rintro ⟨⟨_, _ | _, _, _⟩, _⟩ <;> rfl

end UWhole

end NoAdvice.Shifts
