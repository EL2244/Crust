import ThreeXors.Compression.NoiseSpaces.NoiseProductsAndNames
import ThreeXors.Compression.RunningTime.ColorsAndValidGrids
import ThreeXors.Compression.RunningTime.ListingFeasibleSets

/-! # Computable configurations

`UWorld` says that a family of configurations (Definition 24.21) is computable in polynomial time. Then their output
grids and sheet-feasible sets can be listed (`UWorld.ground`), which is all that the listing of feasible sets, states
and moves needs to know about grids. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Pke.IndependentFactors.Noise Pke.IndependentFactors.Pass Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- The set system, the palette and the helper codes of the configuration `w a` are computed from the input `e a` in
polynomial time, and its constants do not depend on the input. -/
structure UWorld (e : α → Unif.Tree) (w : ∀ a, World (Nd a) (C a) (X a)) : Prop where
  palette : UPalette e fun a => (w a).L
  sys : USystem e fun a => (w a).σ
  /-- The orders of the regions and the chunks. -/
  marks : UMarks e C
  /-- The flags of the sources. This and the next four fields are the helper codes. -/
  own : PTime e fun a => (w a).codes.own
  low : PTime e fun a => (w a).codes.low
  high : PTime e fun a => (w a).codes.high
  part : PTime e fun a => (w a).codes.part
  cell : PTime e fun a => (w a).codes.cell
  nP : ∃ k, ∀ a, (w a).nP = k

namespace UWorld

variable {w : ∀ a, World (Nd a) (C a) (X a)} (h : UWorld e w)
include h

omit [∀ a, DecidableEq (X a)] in
theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UWorld e' fun a => w (φ a) :=
  ⟨h.palette.pull φ hφ, h.sys.pull φ hφ, h.marks.pull φ hφ, h.own.pull φ hφ, h.low.pull φ hφ, h.high.pull φ hφ,
    h.part.pull φ hφ, h.cell.pull φ hφ, h.nP.imp fun _ eq a => eq (φ a)⟩
omit [∀ a, DecidableEq (X a)] in
theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UWorld (ext e ι) fun q => w q.1 := h.pull _ ptree_ext

attribute [ptime] palette sys

omit [∀ a, DecidableEq (X a)] in
@[ptime] theorem consts : UConsts e fun a => (w a).p := h.palette.consts

/-- The set of an atom is computable. -/
@[ptime] theorem real {y : ∀ a, (w a).At} (hy : PTime e y) : PTime e fun a => (w a).real (y a) :=
  ptime_atomSet h.sys hy

/-- So is the set of a set of atoms. -/
@[ptime] theorem meet {θ : ∀ a, Finset (w a).At} (hθ : PTime e θ) : PTime e fun a => (w a).meet (θ a) :=
  ptime_inf h.sys.points hθ (h.weaken.real .var)

/-- Everything that the noise spaces use of a computable configuration is computable. -/
@[ptime] theorem ground : UGround e fun a => (w a).ground := by
  obtain ⟨k, hk⟩ := h.nP
  obtain ⟨k', le⟩ := h.consts.exists_le fun p => p.nB + p.n₁
  refine ⟨h.sys, ptime_atomLit .var, h.weaken.real .var, h.palette.weaken.chain PTime.var.fst PTime.var.snd, h.own,
    h.low, h.high, h.part, h.cell, h.marks, fun c => h.palette.few_sheetFeasible h.sys (.const c),
    fun c => (h.palette.few_output (.const c)).image (ptime_atomGrid .var), (PTime.const k).congr hk, h.consts.nB,
    ⟨k + k', fun a => ⟨(hk a).trans_le (Nat.le_add_right ..), ?_, fun c θ hθ => hθ.card.trans ?_⟩⟩,
    h.consts.fixed.elim fun p eq => ⟨p.n₀, fun a => congrArg Consts.n₀ (congrFun eq a)⟩⟩
  exacts [le_add_left ((Nat.le_add_right ..).trans (le a)), le_add_left ((Nat.le_add_left ..).trans (le a))]

end UWorld

end Pke.IndependentFactors.Time
