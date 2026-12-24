import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorIsPseudorandom
import ThreeXors.IndependentFactors.RunningTime.CopiesAndOpenings
import ThreeXors.IndependentFactors.RunningTime.ListsOfNamedWindows
import ThreeXors.IndependentFactors.RunningTime.PrescribedCutsAndForests
import ThreeXors.IndependentFactors.RunningTime.StagesOfSharing
import ThreeXors.IndependentFactors.RunningTime.TemplateOfGenerator
import Foundations.PolyTime.Calculus.Tactic
import Foundations.PolyTime.Search.Guard

/-! # Computing the windows of the quadratic generator

Over a computable set system on the template, the windows of Construction 21.28 are computable in polynomial time
(`UQuad.law`). For each factor of the generator we list its windows with their names. They are windows of items, of
gates, of short terms, or of the posts in an aggregate of the opening, the copies or the sharing. A search then finds
the window of a given name. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Time

open Pke.Keys Unif Quad

instance {Nd J V Jx X : Type} [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] [DecidableEq X] [Coded J] [Coded V]
    [Coded Jx] {C : Codes} {b : ℕ} (Φ : Quad.Frame Nd J V Jx C b) (lam : ℕ) {σ : System Nd (template C b) X}
    (Λ : Levels σ) : (Φ.fall lam Λ).IsCoded where
  index := ‹Coded J›
  hidden := ‹Coded V›
  gate := ‹Coded Jx›

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd J V Jx X ι : α → Type} {C : α → Codes} {b : ℕ}
  [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Coded (J a)] [∀ a, Coded (V a)] [∀ a, Coded (Jx a)]
  [∀ a, Coded (X a)] [∀ a, Coded (ι a)] [∀ a, Fintype (Nd a)] [∀ a, Fintype (J a)] [∀ a, Fintype (V a)]
  [∀ a, Fintype (Jx a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

section Kinds
variable {V Cm Jx : α → Type} [∀ a, Coded (V a)] [∀ a, Coded (Cm a)] [∀ a, Coded (Jx a)]

/-- The code of a wire: one for input wires and another for gates. -/
@[ptime] theorem ptime_wireUse {x : ∀ a, Wire (V a) (Cm a) (Jx a)} (hx : PTime e x) :
    PTime e fun a => wireUse (x a) := hx.sumElim (.const _) (.const _)

/-- The signs of a box. -/
@[ptime] theorem ptime_cellSigns {κ : ∀ a, Quad.Cell (V a) (Cm a) (Jx a)} (hκ : PTime e κ) :
    PTime e fun a => boxSigns (κ a) := by
  unfold boxSigns
  ptime

/-- The box on the opposite side of the same product. -/
@[ptime] theorem ptime_partner {κ : ∀ a, Quad.Item (V a) (Cm a) ⊕ Gate (V a) (Cm a) (Jx a) × Fin 2 × Cm a}
    {j : ∀ a, Cm a} (hκ : PTime e κ) (hj : PTime e j) : PTime e fun a => Windows.partner (κ a) (j a) := by
  have rev : PTime e fun _ => (Fin.rev : Fin 2 → Fin 2) := .const _
  unfold Windows.partner
  ptime

/-- It is decidable whether a box and a wire can form a nonzero unknown term. -/
@[ptime] theorem pdec_owes {κ : ∀ a, Quad.Item (V a) (Cm a) ⊕ Gate (V a) (Cm a) (Jx a) × Fin 2 × Cm a}
    {x : ∀ a, Wire (V a) (Cm a) (Jx a)} (hκ : PTime e κ) (hx : PTime e x) :
    PDec e fun a => Windows.Owes (κ a) (x a) := by
  unfold Windows.Owes
  ptime
end Kinds

/-- Everything from which the generator is built is computable in polynomial time: the naming data, a set system on the
template, and its filtration. -/
structure UQuad (e : α → Unif.Tree) (Φ : ∀ a, Quad.Frame (Nd a) (J a) (V a) (Jx a) (C a) b)
    {σ : ∀ a, System (Nd a) (template (C a) b) (X a)} (Λ : ∀ a, Levels (σ a)) : Prop where
  frame : UFrame e Φ
  sys : USystem e σ
  levels : ULevels e Λ

namespace UQuad
variable {Φ : ∀ a, Quad.Frame (Nd a) (J a) (V a) (Jx a) (C a) b} {σ : ∀ a, System (Nd a) (template (C a) b) (X a)}
  {Λ : ∀ a, Levels (σ a)} (h : UQuad e Φ Λ) {lam : α → ℕ} {s : α → Fin 2}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UQuad e' (fun a => Φ (φ a)) fun a => Λ (φ a) :=
  ⟨h.frame.pull φ hφ, h.sys.pull φ hφ, h.levels.pull φ hφ⟩

/-- The descent data of the sharing are computable. -/
theorem fall : UFall e fun a => (Φ a).fall (lam a) (Λ a) :=
  have := h.frame
  ⟨h.sys, h.levels, this.J, this.V, this.Jx,
    show PTime _ fun (p : Σ _, ℕ) (r : Fin 4) => (.inr (Fin.ofNat (b + 1) p.2, r) : Use × Option (Fin 3) ⊕ _) by ptime,
    .finOfNat (.const _) .var, this.area, this.tag, this.wordLit.comap (.litNode .var), this.wordJ, this.wordV,
    this.wordJx⟩
@[ptime] theorem tree : UPadTree e fun a => (Φ a).tree (lam a) (Λ a) := h.fall.full
@[ptime] theorem wordCm : UNaming e fun a => (Φ a).wordCm (lam a) (Λ a) :=
  have := h.frame
  .pad (h.fall.wordNode.prod h.fall.wordNode) (by ptime) (by ptime)

/-- The window of a component on one side of the target of a code. The windows of items, wires and openings all have
this form. -/
theorem pair {D : ∀ a, Finset (X a)} {u : α → Use} {z : ∀ a, (C a).Area → (C a).Chunk}
    {c : ∀ a, (Φ a).Cm (lam a) (Λ a)} (hD : PTime e D) (hu : PTime e u) (hz : PTime e z) (hc : PTime e c)
    (hs : PTime e s) : PTime e fun a =>
      pairWin ((Φ a).tree (lam a) (Λ a)) (D a) ((Quad.Frame.target (σ a) (u a)).side (z a)) (c a) (s a) :=
  ptime_pairWin h.tree hD
    (ptime_side (ptime_minus (ptime_quadCode hu) h.sys hz) (ptime_plus (ptime_quadCode hu) h.sys hz) hs) hc

/-- The window of an item. -/
@[ptime] theorem item {i : ∀ a, Quad.Item (V a) ((Φ a).Cm (lam a) (Λ a))} (hi : PTime e i) :
    PTime e fun a => ((Φ a).windows (lam a) (Λ a)).item (i a) :=
  h.pair .empty (.const _) (h.frame.name h.frame.wordPair hi.fst) hi.snd.snd hi.snd.fst

/-- The windows of the product of a wire. -/
@[ptime] theorem wire {x : ∀ a, Wire (V a) ((Φ a).Cm (lam a) (Λ a)) (Jx a)} {c : ∀ a, (Φ a).Cm (lam a) (Λ a)}
    (hx : PTime e x) (hc : PTime e c) (hs : PTime e s) :
    PTime e fun a => ((Φ a).windows (lam a) (Λ a)).wire (x a) (c a) (s a) :=
  h.pair .empty (ptime_wireUse hx) (h.frame.name (h.frame.wordWire h.wordCm) hx) hc hs

/-- The window of a box. -/
@[ptime] theorem cell {κ : ∀ a, Quad.Cell (V a) ((Φ a).Cm (lam a) (Λ a)) (Jx a)} (hκ : PTime e κ) :
    PTime e fun a => ((Φ a).windows (lam a) (Λ a)).cell (κ a) := by
  unfold Windows.cell
  ptime

/-- The windows of the product to which a box is opened at the string `x`. -/
@[ptime] theorem along {κ : ∀ a, Quad.Cell (V a) ((Φ a).Cm (lam a) (Λ a)) (Jx a)} {x : ∀ a, Word (Φ a).M}
    {c : ∀ a, (Φ a).Cm (lam a) (Λ a)} (hκ : PTime e κ) (hx : PTime e x) (hc : PTime e c) (hs : PTime e s) :
    PTime e fun a => ((Φ a).along (lam a) (Λ a)).win (κ a) (x a) (c a) (s a) :=
  h.pair (h.cell hκ) (by ptime) (h.frame.name ((h.frame.wordCell h.wordCm).prod h.frame.wordBits) (hκ.pair hx)) hc hs

/-- The windows of the known table of an unknown term. -/
theorem debt {d : ∀ a, Quad.Cell (V a) ((Φ a).Cm (lam a) (Λ a)) (Jx a) × Wire (V a) ((Φ a).Cm (lam a) (Λ a)) (Jx a)}
    {c : ∀ a, (Φ a).Cm (lam a) (Λ a)} (hd : PTime e d) (hc : PTime e c) :
    PTime e fun a => ((Φ a).windows (lam a) (Λ a)).debts.win (d a) (c a) := by
  have := h.sys.points
  dsimp only
  ptime

/-- The windows that meet a decidable condition can be listed, with their names padded to the common length. -/
theorem list [∀ a, Finite (ι a)] {l : α → ℕ} {win : ∀ a, ι a → Finset (X a)} {c : ∀ a, Naming (ι a) (C a).Chunk (l a)}
    {p : ∀ a, ι a → Prop} {le : ∀ a, l a ≤ (Φ a).len} (hι : Unif.Listed e ι)
    (hwin : PTime (ext e ι) fun q => win q.1 q.2) (hc : UNaming e c) (hp : PDec (ext e ι) fun q => p q.1 q.2) :
    UListing e fun a => (Φ a).list (win a) (c a) (p a) (le a) :=
  ulisting_filter hι hwin hc hp (h.frame.tag.app _ _ (.const _)) h.frame.len

/-- The posts in each aggregate of a copy can be listed, given the windows and classes of the factors that are
copied. -/
theorem posts {P : ∀ a, Pairs (X a)} {_ : ∀ a, Coded (P a).A} {_ : ∀ a, Coded (P a).B} {Cl : Type} [Coded Cl]
    {cls : ∀ a, (P a).O → Cl} {l l' : α → ℕ} {c : ∀ a, Naming (P a).A (C a).Chunk (l a)}
    {c' : ∀ a, Naming (P a).B (C a).Chunk (l' a)} {le : ∀ a, l a ≤ (Φ a).len} {le' : ∀ a, l' a ≤ (Φ a).len}
    (hc : UNaming e c) (hc' : UNaming e c') (left : PTime e fun a i => ((P a).α i, cls a ((P a).orgA i)))
    (right : PTime e fun a j => ((P a).β j, cls a ((P a).orgB j))) :
    ∀ t, UListing e fun a => (Φ a).posts (cls a) (c a) (c' a) (le a) (le' a) t
  | .inl _ => h.list left.listed left.unlam.fst hc (.eq left.unlam.snd (.const _))
  | .inr _ => h.list right.listed right.unlam.fst hc' (.eq right.unlam.snd (.const _))

/-- The windows of the short terms for a role can be listed. For a factor, these are the terms that its label
satisfies. -/
theorem terms (o : Option (Ty b × Fin 2)) : UListing e fun a => (Φ a).terms (σ a) o := by
  refine ulisting_terms h.sys ?_ h.frame.tag h.frame.wordLit h.frame.len
  have := h.frame.label
  obtain _ | r := o
  exacts [.const True, .holds (by ptime) .var]

/-- The components, which are pairs of nodes, can be listed. -/
@[ptime] theorem cm : Unif.Listed e fun a => (Φ a).Cm (lam a) (Λ a) := h.tree.nodes.prod h.tree.nodes
theorem items : Unif.Listed e fun a => Quad.Item (V a) ((Φ a).Cm (lam a) (Λ a)) :=
  (h.frame.V.prod h.frame.V).prod ((Unif.Listed.const _).prod h.cm)
theorem gates : Unif.Listed e fun a => Gate (V a) ((Φ a).Cm (lam a) (Λ a)) (Jx a) := h.items.prod h.frame.Jx

/-- The boxes can be listed. -/
theorem cells : Unif.Listed e fun a => Quad.Cell (V a) ((Φ a).Cm (lam a) (Λ a)) (Jx a) :=
  (h.items.sum (h.gates.prod ((Unif.Listed.const _).prod h.cm))).option

/-- The unknown terms can be listed. -/
theorem debts : Unif.Listed e fun a =>
    Quad.Cell (V a) ((Φ a).Cm (lam a) (Λ a)) (Jx a) × Wire (V a) ((Φ a).Cm (lam a) (Λ a)) (Jx a) :=
  h.cells.prod ((h.frame.V.prod h.frame.V).sum h.gates)

/-- The steps of the opening can be listed, because its strings have logarithmic length. -/
theorem steps : Unif.Listed e fun a => Step (Φ a).M :=
  listed_step h.frame.M ((h.frame.pbound_names.pow 2).of_le fun _ => Quad.Frame.three_pow_le le_rfl)

/-- The posts of the opening. -/
theorem openingPosts (t) : UListing e fun a => (Φ a).aggregateWindows (lam a) (Λ a) (.inl t) := by
  have c := ((h.frame.wordCell (h.wordCm (lam := lam))).prod h.frame.wordStep).prod (h.wordCm (lam := lam))
  have all := ((h.cells (lam := lam)).prod h.steps).prod (h.cm (lam := lam))
  refine h.posts c c (.lam all (.pair ?_ ?_)) (.lam all (.pair ?_ ?_)) t
  iterate 2
    exact (h.pull _ ptree_ext).along PTime.var.fst.fst (ptime_parent PTime.var.fst.snd) PTime.var.snd (.const _)
    exact (ptime_cellSigns PTime.var.fst.fst).pair PTime.var.fst.snd.snd

/-- The posts of the first copy of the unknown terms. -/
theorem firstPosts (t) : UListing e fun a => (Φ a).aggregateWindows (lam a) (Λ a) (.inr (.inl (.inl t))) := by
  have c := h.frame.wordDebt (h.wordCm (lam := lam))
  have h' {ι : α → Type} [∀ a, Coded (ι a)] := h.pull _ (ptree_ext (e := e) (ι := ι))
  refine h.posts (c.prod (h.wordCm.prod h.wordCm)) (c.prod h.wordCm)
    (.lam (h.debts.prod (h.cm.prod h.cm))
      (.pair (.inter (h'.debt PTime.var.fst PTime.var.snd.fst) ?_) (ptime_cellSigns PTime.var.fst.fst)))
    (.lam (h.debts.prod h.cm) (.pair ?_ (ptime_cellSigns PTime.var.fst.fst))) t
  · exact h'.along PTime.var.fst.fst (h'.frame.wireBits h'.wordCm PTime.var.fst.snd) PTime.var.snd.snd (.const 0)
  · exact h'.along PTime.var.fst.fst (h'.frame.wireBits h'.wordCm PTime.var.fst.snd) PTime.var.snd (.const 1)

/-- The posts of the second copy. -/
theorem secondPosts (t) : UListing e fun a => (Φ a).aggregateWindows (lam a) (Λ a) (.inr (.inl (.inr t))) := by
  have c := (h.frame.wordDebt (h.wordCm (lam := lam))).prod (h.wordCm (lam := lam))
  have all := (h.debts (lam := lam)).prod (h.cm (lam := lam))
  have h' {ι : α → Type} [∀ a, Coded (ι a)] := h.pull _ (ptree_ext (e := e) (ι := ι))
  refine h.posts c c (.lam all (.pair ?_ (ptime_cellSigns PTime.var.fst.fst)))
    (.lam all (.pair ?_ (ptime_cellSigns PTime.var.fst.fst))) t <;>
  exact h'.pair .empty (.const Use.join) (h'.frame.name (h'.frame.wordDebt h'.wordCm) PTime.var.fst) PTime.var.snd
    (.const _)

/-- The products of the input wires, which are shared, form a computable family. -/
theorem inputs : UPairs e fun a => ((Φ a).windows (lam a) (Λ a)).inputs := by
  have pairs := h.frame.V.prod h.frame.V
  have all := pairs.prod (h.cm (lam := lam))
  refine ⟨pairs, .lam all PTime.var.fst, .lam all PTime.var.fst, .lam all ?_, .lam all ?_⟩ <;>
  exact (h.pull _ ptree_ext).wire PTime.var.fst.inl PTime.var.snd (.const _)

/-- Their sharing is computable. -/
theorem share : UListed e fun a => (Φ a).share (lam a) (Λ a) :=
  have c := h.frame.wordPair.prod (h.wordCm (lam := lam))
  (h.fall (lam := lam)).fall (b := fun _ => b) ⟨b, fun _ => rfl⟩ h.inputs c c (.const _)
    (.lam h.inputs.origins (.const ()))

/-- The posts of the sharing. -/
theorem sharePosts (t) : UListing e fun a => (Φ a).aggregateWindows (lam a) (Λ a) (.inr (.inr (.inl t))) :=
  h.list h.share.posts h.share.postWin.unlam h.share.namePost
    (.eq h.share.letter.unlam (ptime_letters b _ _ t))

/-- The posts of the copy of the shares. -/
theorem sidePosts (t) : UListing e fun a => (Φ a).aggregateWindows (lam a) (Λ a) (.inr (.inr (.inr t))) := by
  have τ := h.share (lam := lam)
  refine h.posts τ.nameJ τ.nameJ (.lam τ.prods (.pair ?_ τ.kind.unlam)) (.lam τ.prods (.pair ?_ τ.kind.unlam)) t <;>
  exact τ.win.unlam.app _ _ (.const _)

/-- The posts in any aggregate can be listed with their names. -/
theorem uListing_aggregateWindows : ∀ t, UListing e fun a => (Φ a).aggregateWindows (lam a) (Λ a) t
  | .inl t => h.openingPosts t
  | .inr (.inl (.inl t)) => h.firstPosts t
  | .inr (.inl (.inr t)) => h.secondPosts t
  | .inr (.inr (.inl t)) => h.sharePosts t
  | .inr (.inr (.inr t)) => h.sidePosts t

/-- The windows of the first summand and of each factor can be listed with their names. -/
theorem lists : ∀ o, UListing e fun a => (Φ a).lists (lam a) (Λ a) o
  | none => h.terms none
  | some (.inl none, _) => h.list h.items (by ptime) (h.frame.wordItem h.wordCm) (by ptime)
  | some (.inl (some _), _) =>
    h.list (h.gates.prod h.cm) (by ptime) ((h.frame.wordGate h.wordCm).prod h.wordCm) (by ptime)
  | some (.inr t, s) => by
    simp only [Quad.Frame.lists]
    split_ifs
    exacts [h.uListing_aggregateWindows t, h.terms _]

/-- The window of each component of the quadratic generator is computable in polynomial time. -/
theorem law {c : ∀ a, Option (Ty b × Fin 2) × (Fin (Φ a).len → (C a).Chunk)} (hc : PTime e c) :
    PTime e fun a => ((Φ a).law (lam a) (Λ a)).win (c a) :=
  UListing.window (UFew.constCases h.lists hc.fst) h.sys.points hc.snd

end UQuad

end Pke.IndependentFactors.Time
