import ThreeXors.IndependentFactors.QuadraticGenerator.TemplateOfCodes
import ThreeXors.IndependentFactors.RunningTime.DataOfSharing
import ThreeXors.IndependentFactors.Share.IntersectionsInAllRounds

/-! # Computing the sharing along the filtration

This is the second row of Table 4. The index sets, names and windows of one stage of the sharing (Construction 20.22)
are computable in polynomial time, and so is the family of products that it passes on (`UFall.next`). By induction the
same holds for any constant number of stages (`UFall.fall`). For tables of polynomial length, this gives generators of
the spaces of the aggregates (`UListed.space_fall`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Unif

/-- Encodings of the aggregates, shares and posts of a sharing. -/
class Listed.IsCoded {X Cl H : Type} {P : Pairs X} {l : ℕ} (τ : Listed P Cl H l) : Type where
  [letter : Coded τ.L]
  [prod : Coded τ.J]
  [post : Coded τ.Post]

attribute [instance_reducible, instance] Listed.IsCoded.letter Listed.IsCoded.prod Listed.IsCoded.post

namespace Fall
variable {Nd X : Type} {C : Codes} [Fintype Nd] [Coded Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Fall σ)
  [F.IsCoded]

instance (b : ℕ) (P : Pairs X) [P.IsCoded] (nm : F.Name b P → C.Area → C.Chunk) : (F.next b P nm).IsCoded where
  origin := inferInstanceAs (Coded (F.Name b P))
  left := inferInstanceAs (Coded (((F.Comp P × F2) ⊕ F.Keyed b P ⊕ F.Opened b P) × F.Mask b))
  right := inferInstanceAs (Coded (F.Name b P))

instance instIsCodedStage (b : ℕ) {P : Pairs X} [P.IsCoded] {l : ℕ} (N : P.Names C.Chunk l)
    (nm : F.Name b P → C.Area → C.Chunk)
    (τ : Listed (F.next b P nm) (Option (Fin 3 × Bool)) C.Chunk (F.width b (F.grow l))) [τ.IsCoded] {Cl : Type}
    [Fintype Cl] [Coded Cl] (cls : P.O → Cl) : (F.stage b N nm τ cls).IsCoded where
  letter := inferInstanceAs (Coded (Cl ⊕ Unit ⊕ τ.L))
  prod := inferInstanceAs (Coded ((F.Keyed b P ⊕ F.Opened b P) ⊕ τ.J))
  post := inferInstanceAs (Coded (P.A ⊕ F.Comp P ⊕ τ.Post))

noncomputable instance instIsCodedFall : (b : ℕ) → {P : Pairs X} → [P.IsCoded] → {l : ℕ} → (N : P.Names C.Chunk l) →
    {Cl : Type} → [Fintype Cl] → [Coded Cl] → (cls : P.O → Cl) → (F.fall b N cls).IsCoded
  | 0, _, _, _, _, _, _, _, _ =>
    { letter := inferInstanceAs (Coded Empty), prod := inferInstanceAs (Coded Empty)
      post := inferInstanceAs (Coded Empty) }
  | b + 1, _, _, _, N, _, _, _, cls =>
    have := instIsCodedFall b (F.nextNames b N (F.name b N)) (F.nextClass b _)
    F.instIsCodedStage b N _ _ cls

end Fall

namespace Time

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X Cl : α → Type} [∀ a, Coded (X a)]
  [∀ a, Coded (Cl a)] {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {b l : α → ℕ}

/-- A sharing is computable in polynomial time: the origin, side, windows, kind and name of each share, the aggregate,
window and name of each post, and the class of each aggregate. -/
structure UListed (e : α → Unif.Tree) {H : α → Type} [∀ a, Coded (H a)] (τ : ∀ a, Listed (P a) (Cl a) (H a) (l a))
    [∀ a, (τ a).IsCoded] : Prop where
  mark : PTime e fun a => (τ a).mark
  org : PTime e fun a => (τ a).org
  side : PTime e fun a => (τ a).side
  win : PTime e fun a => (τ a).win
  kind : PTime e fun a => (τ a).kind
  letter : PTime e fun a => (τ a).letter
  postWin : PTime e fun a => (τ a).postWin
  nameJ : UNaming e fun a => (τ a).nameJ
  namePost : UNaming e fun a => (τ a).namePost

namespace UListed
variable {H : α → Type} [∀ a, Coded (H a)] {τ : ∀ a, Listed (P a) (Cl a) (H a) (l a)} [∀ a, (τ a).IsCoded]
  (h : UListed e τ)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UListed e' fun a => τ (φ a) :=
  ⟨h.mark.pull φ hφ, h.org.pull φ hφ, h.side.pull φ hφ, h.win.pull φ hφ, h.kind.pull φ hφ, h.letter.pull φ hφ,
    h.postWin.pull φ hφ, h.nameJ.pull φ hφ, h.namePost.pull φ hφ⟩

attribute [ptime] mark org side win kind letter postWin nameJ namePost

/-- The aggregates can be listed. -/
@[ptime] theorem letters : Unif.Listed e fun a => (τ a).L := h.mark.listed

/-- The shares can be listed. -/
@[ptime] theorem prods : Unif.Listed e fun a => (τ a).J := h.org.listed
@[ptime] theorem posts : Unif.Listed e fun a => (τ a).Post := h.letter.listed
end UListed

variable {Nd : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] {σ : ∀ a, System (Nd a) (C a) (X a)} {F : ∀ a, Fall (σ a)}
  [∀ a, (F a).IsCoded]

omit [∀ a, Coded (X a)] [∀ a, (C a).IsCoded] in
@[ptime] theorem ptime_rowKind {y : ∀ a, (F a).Row (b a)} (hy : PTime e y) :
    PTime e fun a => (F a).rowKind (b a) (y a) := by
  unfold Fall.rowKind
  ptime
omit [∀ a, Coded (X a)] [∀ a, (C a).IsCoded] in
/-- The kind of a share that is made at this stage. -/
@[ptime] theorem ptime_fallKind {y : ∀ a, (F a).Keyed (b a) (P a) ⊕ (F a).Opened (b a) (P a)} (hy : PTime e y) :
    PTime e fun a => (F a).kind (b a) (P a) (y a) := by
  unfold Fall.kind
  ptime

namespace UFall
variable (h : UFall e F)
include h

/-! ## Words -/

/-- The length of the words at the next stage. -/
@[ptime] theorem grow (hl : PTime e l) : PTime e fun a => (F a).grow (l a) := by
  unfold Fall.grow
  ptime

/-- The length of the words for a constant number `b` of stages. -/
theorem width (b : ℕ) (hl : PTime e l) : PTime e fun a => (F a).width b (l a) := by
  unfold Fall.width
  ptime
@[ptime] theorem wordItem : UNaming e fun a => (F a).wordItem (b a) := by
  have := h.tag
  unfold Fall.wordItem
  ptime
@[ptime] theorem wordRow : UNaming e fun a => (F a).wordRow (b a) := by
  have := h.tag
  unfold Fall.wordRow
  ptime
@[ptime] theorem wordCol : UNaming e fun a => (F a).wordCol (b a) := by
  have := h.tag
  unfold Fall.wordCol
  ptime
@[ptime] theorem wordMask : UNaming e fun a => (F a).wordMask (b a) := by
  have := h.tag
  unfold Fall.wordMask
  ptime

section Words
variable {N : ∀ a, (P a).Names (C a).Chunk (l a)} (left : UNaming e fun a => (N a).left)
  (right : UNaming e fun a => (N a).right)
include left

@[ptime] theorem wordPad : UNaming e fun a => (F a).wordPad (N a) := left.prod h.wordNode
include right
@[ptime] theorem wordComp : UNaming e fun a => (F a).wordComp (N a) := by
  have := h.tag
  have := left.len
  unfold Fall.wordComp
  ptime
@[ptime] theorem wordProd : UNaming e fun a => (F a).wordProd (b a) (N a) := by
  have := h.tag
  have := left.len
  unfold Fall.wordProd
  ptime
@[ptime] theorem wordName : UNaming e fun a => (F a).wordName (b a) (N a) := by
  have := h.tag
  have := left.len
  unfold Fall.wordName
  ptime

/-- The words for the left components of the family that a stage passes on. -/
theorem nextLeft (nm : ∀ a, (F a).Name (b a) (P a) → (C a).Area → (C a).Chunk) :
    UNaming e fun a => ((F a).nextNames (b a) (N a) (nm a)).left := by
  have := h.tag
  have := left.len
  unfold Fall.nextNames
  ptime
end Words

/-! ## The windows of a single stage -/

variable {nm : ∀ a, (F a).Name (b a) (P a) → (C a).Area → (C a).Chunk} (hb : PTime e b) (hP : UPairs e P)
include hb hP

/-- The objects that a stage names can be listed: the products of its pads, and its shares. -/
theorem names : Unif.Listed e fun a => (F a).Name (b a) (P a) := by ptime

variable (hnm : PTime e nm)
include hnm

omit hP in
/-- The set of a name in one of the four region codes of the stage. -/
@[ptime] theorem named {s : α → Bool} {r : α → Fin 4} {y : ∀ a, (F a).Name (b a) (P a)} (hs : PTime e s)
    (hr : PTime e r) (hy : PTime e y) : PTime e fun a => (F a).named (b a) (P a) (nm a) (s a) (r a) (y a) :=
  h.sys.coded hs ((h.code hb).app _ _ hr) (hnm.app _ _ hy)

/-- The right window of a product after the reset. -/
@[ptime] theorem right {x : ∀ a, (F a).Pad (P a)} (hx : PTime e x) :
    PTime e fun a => (F a).right (b a) (P a) (nm a) (x a) :=
  h.full.win (hP.left.app _ _ hx.fst) (h.named hb hnm (.const _) (.const _) hx.inl) hx.snd (.const 0)

section
variable {c : ∀ a, (F a).Comp (P a)} (hc : PTime e c)
include hc

/-- The left window of a component after the reset. -/
@[ptime] theorem left : PTime e fun a => (F a).left (b a) (P a) (nm a) (c a) :=
  (h.full.win (hP.left.app _ _ hc.subtypeVal.fst.fst) (h.named hb hnm (.const _) (.const _) hc.subtypeVal.fst.inl)
    hc.subtypeVal.fst.snd (.const 1)).inter (hP.right.app _ _ hc.subtypeVal.snd)

/-- The set D of a component, which is the intersection of its two windows. -/
@[ptime] theorem base : PTime e fun a => (F a).base (b a) (P a) (nm a) (c a) := by
  unfold Fall.base
  ptime

/-- The left window after shrinking. -/
@[ptime] theorem shrunk : PTime e fun a => ((F a).shrunk (b a) (P a) (nm a)).α (c a) :=
  (h.base hb hP hnm hc).union ((h.left hb hP hnm hc).inter (h.levels.low hb.succ))

/-- The two sets R of a component, which carry the cuts of its row schemes. -/
@[ptime] theorem room {s : α → Bool} (hs : PTime e s) : PTime e fun a => (F a).room (b a) (P a) (nm a) (c a) (s a) :=
  .constCases (f := fun s a => (F a).room (b a) (P a) (nm a) (c a) s)
    (fun s => by cases s <;> unfold Fall.room <;> ptime) hs
end

/-- The row schemes of the step, one for each branch `g` and sign `s`. -/
@[ptime] theorem arraysG {g : ∀ a, (F a).Comp (P a) × F2} {s : α → Bool} (hg : PTime e g) (hs : PTime e s) :
    PTime e fun a => ((F a).arrays (b a) (P a) (nm a)).G (g a) (s a) := by
  have := h.sys.points
  unfold Fall.arrays
  ptime

/-- The windows of the two factors of a product in the pad of a column. -/
@[ptime] theorem opened {x : ∀ a, (F a).Opened (b a) (P a)} {i : α → Fin 2} (hx : PTime e x) (hi : PTime e i) :
    PTime e fun a => ((F a).arrays (b a) (P a) (nm a)).opened (x a) (i a) :=
  h.full.win ((ptime_rowsCommon (h.arraysG hb hP hnm hx.fst hx.snd.fst)).app _ _ hx.snd.snd.fst.inr)
    (h.named hb hnm (.const true) (.const 3) hx.inr.inr) hx.snd.snd.snd hi

/-- The two windows of a share. -/
@[ptime] theorem win {x : ∀ a, (F a).Keyed (b a) (P a) ⊕ (F a).Opened (b a) (P a)} (hx : PTime e x) :
    PTime e fun a => (F a).win (b a) (P a) (nm a) (x a) := by
  unfold Fall.win
  ptime

/-- The window of a mask in a row scheme of the step. -/
@[ptime] theorem mask {g : ∀ a, (F a).Comp (P a) × F2} {s : α → Bool} {m : ∀ a, (F a).Mask (b a)} (hg : PTime e g)
    (hs : PTime e s) (hm : PTime e m) :
    PTime e fun a => (((F a).arrays (b a) (P a) (nm a)).G (g a) (s a)).mask (m a) :=
  (ptime_rowsMask (h.arraysG hb hP hnm hg hs)).app _ _ hm

/-- The left windows of the family that a stage passes on. -/
private theorem nextWin {m : ∀ a, (F a).Mask (b a)}
    {y : ∀ a, ((F a).Comp (P a) × F2) ⊕ (F a).Keyed (b a) (P a) ⊕ (F a).Opened (b a) (P a)} (hm : PTime e m)
    (hy : PTime e y) : PTime e fun a => ((F a).next (b a) (P a) (nm a)).α (y a, m a) := by
  have : PTime e fun a =>
      let G := ((F a).arrays (b a) (P a) (nm a)).G
      (y a).elim (fun g : (F a).Comp (P a) × F2 => (G g true).mask (m a) ∪ ((F a).shrunk (b a) (P a) (nm a)).α g.1) <|
        Sum.elim (fun x : (F a).Keyed (b a) (P a) =>
          (G x.1 (!x.2.1)).mask (m a) ∪ (G x.1 x.2.1).own (.inl x.2.2)) fun x : (F a).Opened (b a) (P a) =>
          ((G x.1 (!x.2.1)).mask (m a) ∪ (G x.1 x.2.1).own (.inr x.2.2.1)) ∩
            ((F a).arrays (b a) (P a) (nm a)).opened x 0 := by ptime
  exact this.congr fun a => by rcases y a with _ | _ | _ <;> rfl

/-- The family of products that a stage passes on is computable. -/
theorem next : UPairs e fun a => (F a).next (b a) (P a) (nm a) := by
  have names := h.names hb hP
  have orgA : PTime e fun a (i : (((F a).Comp (P a) × F2) ⊕ (F a).Keyed (b a) (P a) ⊕ (F a).Opened (b a) (P a)) ×
      (F a).Mask (b a)) => (i.1.elim (fun g => .inl g.1.1.1) .inr : (F a).Name (b a) (P a)) := by ptime
  have org : PTime e fun a (j : (F a).Name (b a) (P a)) => j := .lam names .var
  have left : PTime e fun a (i : (((F a).Comp (P a) × F2) ⊕ (F a).Keyed (b a) (P a) ⊕ (F a).Opened (b a) (P a)) ×
      (F a).Mask (b a)) => ((F a).next (b a) (P a) (nm a)).α (i.1, i.2) := .lam orgA.listed
    ((h.pull _ ptree_ext).nextWin hb.weaken (hP.pull _ ptree_ext) hnm.weaken PTime.var.snd PTime.var.fst)
  have right : PTime e fun a => Sum.elim (fun x : (F a).Pad (P a) => (F a).right (b a) (P a) (nm a) x)
    fun z : (F a).Keyed (b a) (P a) ⊕ (F a).Opened (b a) (P a) => (F a).win (b a) (P a) (nm a) z 1 := by ptime
  exact ⟨names, orgA, org.congr fun _ => funext fun j => by cases j <;> rfl,
    left, right.congr fun _ => funext fun j => by rcases j with _ | _ | _ <;> rfl⟩

end UFall

variable [∀ a, Fintype (Cl a)] {N : ∀ a, (P a).Names (C a).Chunk (l a)} {cls : ∀ a, (P a).O → Cl a}

/-- One stage over a computable sharing `τ` is computable. -/
theorem UFall.stage (h : UFall e F) {nm : ∀ a, (F a).Name (b a) (P a) → (C a).Area → (C a).Chunk} (hb : PTime e b)
    (hP : UPairs e P) (hnm : PTime e nm) (left : UNaming e fun a => (N a).left)
    (right : UNaming e fun a => (N a).right) (hCl : Unif.Listed e Cl) (hcls : PTime e cls)
    {τ : ∀ a, Listed ((F a).next (b a) (P a) (nm a)) (Option (Fin 3 × Bool)) (C a).Chunk
      ((F a).width (b a) ((F a).grow (l a)))} [∀ a, (τ a).IsCoded]
    (width : PTime e fun a => (F a).width (b a + 1) (l a)) (hτ : UListed e τ) :
    UListed e fun a => (F a).stage (b a) (N a) (nm a) (τ a) (cls a) := by
  have := h.tag
  -- Each map is computed separately on the objects of this stage and on those of `τ`.
  have mark : PTime e fun a => (Sum.elim .inl (Sum.elim (fun _ : Unit => .inr (b a, none)) fun t =>
      .inr (((τ a).mark t).elim (b a, ·) fun x => x)) : Cl a ⊕ _ → Cl a ⊕ ℕ × Option (Fin 3 × Bool)) := by ptime
  have side : PTime e fun a => Sum.elim (Sum.elim (fun x : (F a).Keyed (b a) (P a) => x.1.2 + if x.2.1 then 0 else 1)
    fun x : (F a).Opened (b a) (P a) => x.1.2 + if x.2.1 then 0 else 1) (τ a).side := by ptime
  have win : PTime e fun a => Sum.elim (fun z => (F a).win (b a) (P a) (nm a) z) (τ a).win := by ptime
  have kind : PTime e fun a => Sum.elim (fun x => (b a, (F a).kind (b a) (P a) x)) (τ a).kind := by ptime
  have letter : PTime e fun a => (Sum.elim (fun i => .inl (cls a ((P a).orgA i))) (Sum.elim
    (fun _ : (F a).Comp (P a) => .inr (.inl ())) fun q => .inr (.inr ((τ a).letter q))) :
      _ → Cl a ⊕ Unit ⊕ (τ a).L) := by ptime
  have post : PTime e fun a => Sum.elim (P a).α (Sum.elim
    (fun c : (F a).Comp (P a) => ((F a).shrunk (b a) (P a) (nm a)).α c) (τ a).postWin) := by ptime
  refine ⟨mark.congr fun _ => funext fun t => by rcases t with _ | _ | _ <;> rfl, ?_, side,
    win.congr fun _ => funext fun j => by rcases j with (_ | _) | _ <;> rfl, kind,
    letter.congr fun _ => funext fun q => by rcases q with _ | _ | _ <;> rfl, post, ?_, ?_⟩
  -- The origin of a share is the origin of `P` over which it lies.
  · let parent (a) (o : (F a).Name (b a) (P a)) := (P a).orgA (o.elim (fun x => x)
      (Sum.elim (fun x : (F a).Keyed _ _ => x.1.1.1.1) fun x : (F a).Opened _ _ => x.1.1.1.1)).1
    have : PTime e parent := by
      unfold parent
      ptime
    have : PTime e fun a => Sum.elim (fun x => parent a (.inr x)) fun j => parent a ((τ a).org j) := by ptime
    exact this.congr fun _ => funext fun j => by cases j <;> rfl
  -- The names of the shares and of the posts, padded to the common length.
  · have := UNaming.sum h.tag (h.wordProd (b := b) left right) hτ.nameJ
    exact ⟨width, this.word.append ((width.subNat this.len).replicate (h.tag.app _ _ (.const false))).weaken⟩
  · have := UNaming.sum h.tag left (.sum h.tag (h.wordComp left right) hτ.namePost)
    exact ⟨width, this.word.append ((width.subNat this.len).replicate (h.tag.app _ _ (.const false))).weaken⟩

/-- The sharing of Definition 20.24 is computable if the number of stages is a constant. -/
theorem UFall.fall (h : UFall e F) (hb : ∃ k, ∀ a, b a = k) (hP : UPairs e P) (left : UNaming e fun a => (N a).left)
    (right : UNaming e fun a => (N a).right) (hCl : Unif.Listed e Cl) (hcls : PTime e cls) :
    UListed e fun a => (F a).fall (b a) (N a) (cls a) := by
  obtain ⟨k, hk⟩ := hb
  obtain rfl : b = fun _ => k := funext hk
  clear hk
  induction k generalizing P l Cl with
  | zero =>
    have := h.tag
    have := h.width 0 left.len
    have none {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, Empty → β a) : PTime e f := .pi_const nofun
    have word : UNaming e fun a => (Naming.ofSubsingleton (α := Empty)).pad (k := (F a).width 0 (l a))
      ((F a).tag false) (Nat.zero_le _) := by ptime
    exact ⟨none _, none _, none _, none _, none _, none _, none _, word, word⟩
  | succ k ih =>
    -- Name the objects of the top stage, and apply the induction to the family that it passes on.
    have names := h.names (.const k) hP
    have hnm : PTime e fun a => (F a).name k (N a) :=
      have := h.area
      have := h.tag
      .lam names (by unfold Fall.name; ptime)
    let (a : α) := (F a).instIsCodedFall k ((F a).nextNames k (N a) ((F a).name k (N a))) ((F a).nextClass k (P a))
    exact h.stage (.const k) hP hnm left right hCl hcls (h.width (k + 1) left.len)
      (ih (h.next (.const k) hP hnm) (h.nextLeft left right _) (h.wordName left right) (.const _) (by
        unfold Fall.nextClass; ptime))

/-- Generators of the space of each aggregate are computable from the windows of its posts. -/
theorem UListed.space_fall (h : UListed e fun a => (F a).fall (b a) (N a) (cls a)) (hX : Unif.Listed e X)
    (bd : PBound e fun a => 2 ^ Fintype.card (X a)) {t : ∀ a, ((F a).fall (b a) (N a) (cls a)).L} (ht : PTime e t) :
    USpan e fun a => ((F a).fall (b a) (N a) (cls a)).space (t a) :=
  (uSpan_fiber hX bd h.letter h.postWin ht).congr fun _ => Fall.space_fall ..

omit [∀ a, Coded (X a)] [∀ a, (C a).IsCoded] [∀ a, Coded (Cl a)] [∀ a, Fintype (Cl a)] in
/-- Each aggregate has an encoding that does not depend on the input, so it is computable. -/
theorem ptime_letters (k : ℕ) {Cl : Type} [Fintype Cl] [Coded Cl] (N : ∀ a, (P a).Names (C a).Chunk (l a))
    (cls : ∀ a, (P a).O → Cl) (t : Quad.Letters k Cl) : PTime e fun a => Quad.letters (F a) k (N a) (cls a) t := by
  induction k generalizing P l Cl with
  | zero => exact t.elim
  | succ k ih =>
    rcases t with c | _ | t
    exacts [PTree.const (.node .nil (enc c)), PTree.const (.node (.node .nil .nil) (.node .nil .nil)),
      PTree.node (.const _) (PTree.node (.const _) (ih _ _ t))]

end Time

end Pke.IndependentFactors
