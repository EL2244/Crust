import NoAdvice.Shifts.LaneIndices

/-! # The indices of the five tools

The noise factors use one opening, three copies and one sharing. Their posts can be listed, and the aggregate and the
window of each post are computed. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

section Codes
variable {Nd X : Type} {C : Codes} [Coded Nd] [Fintype Nd] [Fintype X] [DecidableEq X] {g : Lane.Geo X} [g.IsCoded]
  {σ : System Nd C X} (κ : Lane.Coding g σ) [κ.IsCoded]

/-- Three XORs compares cells classically, and the type of the opening depends on this choice. -/
instance : DecidableEq g.Cell := fun _ _ => Classical.propDecidable _

instance : Coded κ.share.J := inferInstanceAs (Coded (Σ s, (κ.listed s).J))
instance : Coded κ.share.L := inferInstanceAs (Coded (Σ s, (κ.listed s).L))
instance : Coded κ.opening.L := inferInstanceAs (Coded (Σ _ : κ.Sr, Unit × Bool ⊕ Unit × Bool))
instance (x) : Coded (κ.opening.Post x) :=
  inferInstanceAs (Coded (((κ.chain (κ.sort (g.cellLane x))).opening κ.bits).Post ⟨x, rfl⟩))

instance codingCoded : LanesCoded κ.setting := {}

end Codes

variable {α : Type} {e : α → Unif.Tree} {X Nd : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)]

/-! ## Any copy, and any opening along words -/
section Plans
variable {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {T : ∀ a, PadTree (X a)} {Cl Ta Nm : α → Type}
  [∀ a, Fintype (Cl a)] (hP : UPairs e P) (π : ∀ a, Plan (P a) (T a) (Cl a) (Ta a) (Nm a))
include hP

theorem ptime_src : PTime e fun a => (π a).copy.src := by
  dsimp only [Plan.copy, Sum.map, Function.comp_def]; ptime

theorem uBoard_plan [∀ a, Coded (Cl a)] (hCl : Unif.Listed e Cl) (cls : PTime e fun a => (π a).cls) :
    UBoard e fun a => (π a).board :=
  ⟨hCl.sum hCl, by dsimp only [Plan.board, Sum.map, Function.comp_def]; ptime, by dsimp only [Plan.board]; ptime⟩

end Plans

section Openings
variable {Cell Name : α → Type} [∀ a, Coded (Cell a)]

/-- The posts of a cell are those of one copy, at all the steps. -/
theorem uBoard_renaming [∀ a, Fintype (Cell a)] [∀ a, DecidableEq (Cell a)] {T : ∀ a, PadTree (X a)}
    [∀ a, (T a).IsCoded] {m : α → ℕ} {Ta Nm : α → Type} (ρ : ∀ a, Renaming (T a) (Cell a) (m a) Unit (Ta a) (Nm a))
    (nm : ∀ a, Name a → IndependentFactors.Word (m a)) (hT : UPadTree e T) (cells : Unif.Listed e Cell)
    (steps : Unif.Listed e fun a => Step (m a))
    (win : PTime (ext e fun a => Cell a × IndependentFactors.Word (m a)) fun p => (ρ p.1).win p.2.1 p.2.2) :
    UBoard e fun a => ((ρ a).opening (nm a)).toBoard := by
  have parent : PTime (ext e fun a => Cell a × Step (m a)) fun p => p.2.2.parent :=
    show PTime _ fun p : Σ a, Cell a × Step (m a) => p.2.2.1.1 by ptime
  have pairs : UPairs e fun a => rounds (ρ a).win := uPairs_ofComps (by ptime) (by ptime) (by ptime)
  have cls : PTime e fun a (o : Cell a × Step (m a)) => ((), o.2.2) := by ptime
  have copy := uBoard_plan pairs (fun a => (ρ a).plan) (.const _) cls
  have origin : PTree (ext (ext e Cell) fun p => Step (m p.1))
      fun q => ext e (fun a => Cell a × Step (m a)) ⟨q.1.1, q.1.2, q.2⟩ := by ptree
  have letter := copy.letter.pull _ origin
  have window := copy.win.pull _ origin
  let Post (p : Σ a, Cell a) (st : Step (m p.1)) := (ρ p.1).plan.board.Post (p.2, st)
  have posts := Unif.Listed.sigma (e := ext e Cell) (δ := Post) (steps.pull _ ptree_ext) window.listed
  exact ⟨copy.letters, .lam posts (letter.unlam.pull _ (ptree_ext_sigma (δ := Post)) :),
    .lam posts (window.unlam.pull _ (ptree_ext_sigma (δ := Post)) :)⟩

omit [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] in
/-- Each cell has the posts of the opening of its class. -/
theorem UBoard.glue {S Comp : α → Type} [∀ a, Coded (S a)] [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    [∀ a, Fintype (Comp a)] {cls : ∀ a, Cell a → S a} (ο : ∀ a s, Open (X a) {x // cls a x = s} (Name a))
    [∀ a s, Coded (ο a s).L] [∀ a s x, Coded ((ο a s).Post x)] (h : UBoard (ext e S) fun p => (ο p.1 p.2).toBoard)
    (f : ∀ a s, Comp a ≃ (ο a s).Comp) (hS : Unif.Listed e S) (hcls : PTime (ext e Cell) fun p => cls p.1 p.2) :
    UBoard e fun a => (Open.glue (cls a) (ο a) (f a)).toBoard :=
  have own : PTree (ext e Cell)
      fun p => ext (ext e S) (fun s => {x // cls s.1 x = s.2}) ⟨⟨p.1, cls p.1 p.2⟩, p.2, rfl⟩ :=
    (ptree_ext.node hcls).node PTree.self.snd
  have letter := h.letter.pull _ own
  ⟨hS.sigma h.letters, .lam letter.listed (PTree.node hcls.weaken letter.unlam :), (h.win.pull _ own :)⟩

end Openings

/-! ## The five tools -/

variable [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] {C : α → Codes} [∀ a, (C a).IsCoded] {g : ∀ a, Lane.Geo (X a)}
  [∀ a, (g a).IsCoded] {σ : ∀ a, System (Nd a) (C a) (X a)} {κ : ∀ a, Lane.Coding (g a) (σ a)} [∀ a, (κ a).IsCoded]

/-- The names and cuts that the scheme does not need and the reduction does. -/
structure UCuts (e : α → Unif.Tree) (κ : ∀ a, Lane.Coding (g a) (σ a)) [∀ a, (κ a).IsCoded] : Prop where
  node : PTime e fun a => (κ a).node
  debt : PTime e fun a => (κ a).debt
  blank : PTime e fun a => (κ a).blank
  plus : PTime (ext (ext e fun a => (g a).G) fun p => (g p.1).Name) fun q => ((κ q.1.1).target q.1.2).plus q.2
  marks : ∀ i, PTime (ext (ext e fun a => (g a).G) fun p => Lane.Wd (C p.1)) fun q => ((κ q.1.1).target q.1.2).g i q.2

variable (h : UCoding e κ)
include h

theorem uPairs_second : UPairs e fun a => .ofComps (g a).Pair _ fun v => (κ a).mid (.inl v) :=
  have := h.geo; have := h.mid
  uPairs_ofComps (by ptime) (h.full.nodes.prod h.full.nodes) (by ptime)

theorem uPairs_prims : UPairs e fun a => (κ a).prims :=
  have := h.geo; have := h.mid
  uPairs_ofComps (by ptime) (h.full.nodes.prod h.full.nodes) (by ptime)

/-- The origin, the side, the windows and the kind of each product of the sharing are computed. -/
theorem ptime_products : PTime e fun a (j : Σ s, ((κ a).listed s).J) =>
    let τ := (κ a).listed j.1
    (τ.org j.2, τ.side j.2, τ.win j.2, τ.kind j.2) :=
  have each := h.listed.pull (fun p : Σ a, Σ s, ((κ a).listed s).J => ⟨p.1, p.2.1⟩)
    (ptree_ext.node (PTime.sigmaFst .var))
  have j : PTime (ext e fun a => Σ s, ((κ a).listed s).J) fun p => p.2.2 := PTree.self.snd.snd
  .lam (h.sorts.sigma h.listed.prods)
    ((each.org.app _ _ j).pair ((each.side.app _ _ j).pair ((each.win.app _ _ j).pair (each.kind.app _ _ j))))

theorem uPairs_sides : UPairs e fun a => (κ a).share.sides :=
  have all := ptime_products h
  have products : Unif.Listed e fun a => (κ a).share.J := all.listed
  have win (z) : PTime e fun a j => (κ a).share.win j z := .lam products (all.unlam.snd.snd.fst.app _ _ (.const z) :)
  ⟨products, .lam products .var, .lam products .var, win 0, win 1⟩

theorem uBoard_opening : UBoard e fun a => (κ a).opening.toBoard := by
  have := h.geo; have := h.sort
  have cells : Unif.Listed (ext e fun a => (κ a).Sr) fun p => {x // (κ p.1).sort ((g p.1).cellLane x) = p.2} := by
    ptime
  have each := uBoard_renaming (e := ext e fun a => (κ a).Sr) (fun p => (κ p.1).chain p.2) (fun p => (κ p.1).bits)
    (h.full.pull _ ptree_ext) cells (h.steps.pull _ ptree_ext)
    (((h.pull _ ptree_ext).pull _ ptree_ext).chainWin PTime.var.weaken PTime.var.fst PTime.var.snd)
  exact (each.glue (fun a s => ((κ a).chain s).opening (κ a).bits) (fun _ _ => .refl _) h.sorts (by ptime) :)

theorem uBoard_third : UBoard e fun a => (κ a).third.board := by
  have := h.sorts
  have kind := (ptime_products h).unlam.snd.snd.snd
  have b : PTime e fun a => (κ a).b := h.stages.elim fun b eq => (PTime.const b).congr eq
  exact uBoard_plan (uPairs_sides h) _ (by ptime) (.lam (uPairs_sides h).origins (.pair (PTime.sigmaFst .var)
    (.pair (.dite (.ltNat kind.fst b.weaken) (PTime.some kind.fst.restrict) .none) kind.snd.fst)))

/-- **The noise factors are constructible** if their codes and names are (Proposition 19.2(a)). -/
theorem uLanes_coding (hZ : Unif.Listed e fun a => X a → F2) (rank : PTime e fun a => (g a).rank)
    (H₀ : USpan (ext e fun a => (g a).G) fun p => (g p.1).H₀ p.2)
    (Q₀ : USpan (ext e fun a => (g a).Ln × Bool) fun p => (g p.1).Q₀ p.2.1 p.2.2)
    (core : PTime e fun a => ⇑(κ a).core) : ULanes e fun a => (κ a).setting := by
  have all := ptime_products h
  have nodes := h.full.nodes.prod h.full.nodes
  have sorts : PTime e fun a (v : (g a).Pair) => (κ a).sort ((g a).lane (.inl v)) := by
    have := h.geo; have := h.sort; ptime
  have letter : PTime (ext e fun a => Σ s, ((κ a).listed s).L) fun p => p.2.2 := PTree.self.snd.snd
  have spaces := (h.listed.pull (fun p : Σ a, Σ s, ((κ a).listed s).L => ⟨p.1, p.2.1⟩)
    (ptree_ext.node (PTime.sigmaFst .var))).space_fall (h.sys.points.pull _ ptree_ext)
    ((pbound_points hZ).pull _ ptree_ext) letter
  exact {
    points := hZ, geo := h.geo, rank, H₀, Q₀, secondComp := core, thirdComp := core, spaces
    opening := uBoard_opening h
    norm := uBoard_plan h.debts (fun a => (κ a).norm) h.classes h.cls
    second := uBoard_plan (uPairs_second h) (fun a => (κ a).second) h.sorts sorts
    third := uBoard_third h
    normPairs := h.debts, secondPairs := uPairs_second h, sharePairs := uPairs_prims h, thirdPairs := uPairs_sides h
    openComps := nodes, normComps := nodes
    normSrc := ptime_src h.debts fun a => (κ a).norm
    secondSrc := ptime_src (uPairs_second h) fun a => (κ a).second
    thirdSrc := ptime_src (uPairs_sides h) fun a => (κ a).third
    shared := (h.sorts.sigma h.listed.letters : Unif.Listed e fun a => Σ s, ((κ a).listed s).L)
    org := .lam all.listed (all.unlam.fst.subtypeVal :)
    side := .lam all.listed (all.unlam.snd.fst :) }

end NoAdvice.Shifts
