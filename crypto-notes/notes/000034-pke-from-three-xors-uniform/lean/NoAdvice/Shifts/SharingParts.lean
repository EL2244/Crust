import NoAdvice.Shifts.Masks
import NoAdvice.Shifts.Realizations

/-! # Computing a sharing

A sharing consists of one row for each left component, and two split masks for each product of a row and each right
component. Its polynomials are sums of theirs. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
fold_notions
seal UPoly

variable {α : Type} {e : α → Unif.Tree} {X Cl O I I' Name Col Mask Sy J Cp : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (O a)] [∀ a, Fintype (O a)] [∀ a, Coded (I a)]
  [∀ a, Fintype (I a)] [∀ a, Coded (I' a)] [∀ a, Fintype (I' a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)]
  [∀ a, Coded (Col a)] [∀ a, Fintype (Col a)] [∀ a, Coded (Mask a)] [∀ a, Fintype (Mask a)] [∀ a, Coded (Sy a)]
  [∀ a, Fintype (Sy a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (Cp a)] [∀ a, Finite (Cp a)]
  {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded]
  {w : ∀ a, IndependentFactors.Top (T a) (O a) (I a) (I' a) (Name a) (Col a) (Mask a)}
  {D : ∀ a, O a → TopTask (I a) (I' a) (Name a) (Col a) (T a).Node → Draw (X a) (Cl a) (Sy a) (J a) (Cp a)}
  {P : ∀ a, (w a).Parts (D a) 0 1} [∀ a o i, Coded ((P a).f o i).K] [∀ a o c, Coded ((P a).M o c).K]
  {κ : ∀ a, DrawRole → Cl a} {A : ∀ a, Set (Cl a)} {kind : ∀ a, Name a ⊕ Col a × (T a).Node → Fin 3}

/-- The rows and the split masks of a sharing are computed. -/
structure UTop (e : α → Unif.Tree) (P : ∀ a, (w a).Parts (D a) 0 1) [∀ a o i, Coded ((P a).f o i).K]
    [∀ a o c, Coded ((P a).M o c).K] : Prop where
  points : Unif.Listed e fun a => X a → F2
  tree : UPadTree e T
  origins : Unif.Listed e O
  lefts : Unif.Listed e I
  rights : Unif.Listed e I'
  names : Unif.Listed e Name
  cols : Unif.Listed e Col
  rowMasks : Unif.Listed e Mask
  rows : PTime (ext (ext e O) fun p => I p.1) fun q => (w q.1.1).G q.1.2 q.2
  keyed : UKeyed (ext (ext e O) fun p => I p.1) fun q => (P q.1.1).f q.1.2 q.2
  masks : UMask (ext (ext e O) fun p => TopTask (I p.1) (I' p.1) (Name p.1) (Col p.1) (T p.1).Node)
    fun q => (P q.1.1).M q.1.2 q.2

theorem UTop.pull {α' : Type} {e' : α' → Unif.Tree} (h : UTop e P) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UTop e' fun a => P (φ a) :=
  have one := hφ.ext_map O
  ⟨h.points.pull φ hφ, h.tree.pull φ hφ, h.origins.pull φ hφ, h.lefts.pull φ hφ, h.rights.pull φ hφ, h.names.pull φ hφ,
    h.cols.pull φ hφ, h.rowMasks.pull φ hφ, h.rows.pull _ (one.ext_map fun p => I p.1),
    h.keyed.pull _ (one.ext_map fun p => I p.1),
    h.masks.pull _ (one.ext_map fun p => TopTask (I p.1) (I' p.1) (Name p.1) (Col p.1) (T p.1).Node)⟩

namespace UTop
variable (h : UTop e P) {o : ∀ a, O a} {k : ∀ a, (P a).Key (o a)} {l : α → Fin 3} (ho : PTime e o) (hk : PTime e k)
include h ho hk

theorem pad : UPoly e fun a => Top.Parts.pad (R := Poly (X a) _) (k a) MvPolynomial.X := by
  obtain ⟨_, _, -, _, -, _, _, _, -, _, -⟩ := h
  unfold Top.Parts.pad Top.Parts.row; ptime [UKeyed.uPoly_common]

theorem mul (hkind : PTime e kind) (hl : PTime e l) :
    UPoly e fun a => Top.Parts.mul (R := Poly (X a) _) (k a) MvPolynomial.X (kind a) (l a) := by
  obtain ⟨_, _, -, _, -, _, _, -, -, _, -⟩ := h
  unfold Top.Parts.mul Top.Parts.first; ptime

theorem mask (hkind : PTime e kind) (hl : PTime e l) :
    UPoly e fun a => Top.Parts.masks (R := Poly (X a) _) (k a) MvPolynomial.X (kind a) (l a) := by
  obtain ⟨_, _, -, _, _, _, _, -, -, -, _⟩ := h
  unfold Top.Parts.masks Top.Parts.mask; ptime [UPoly.aeval]

theorem cof (hkind : PTime e kind) (hl : PTime e l) : PTime e fun a => Top.Parts.cof (k a) (kind a) (l a) := by
  obtain ⟨_, _, -, _, -, _, _, -, -, _, -⟩ := h
  unfold Top.Parts.cof Top.Parts.second; ptime

theorem fst {j} (hj : PTime e j) : UPoly e fun a => Top.Parts.fst (R := Poly (X a) _) (k a) MvPolynomial.X (j a) := by
  obtain ⟨_, -, -, -, -, -, -, -, -, _, _⟩ := h
  unfold Top.Parts.fst Top.Parts.second; ptime [UPoly.aeval]

theorem snd {j} (hj : PTime e j) : PTime e fun a => Top.Parts.snd (k a) (j a) := by
  have := h.masks
  unfold Top.Parts.snd; ptime

end UTop

/-- A sharing is computed if its rows and its split masks are. -/
theorem uSharing_top (h : UTop e P) (hkind : PTime e kind) (fit : ∀ a, (w a).Fit (D a) (A a)) (good : ∀ a, (w a).Good)
    (inj : ∀ a, (κ a).Injective) : USharing e fun a => topSharing (kind a) (good a) (fit a) (inj a) (P a) := by
  have two := (h.pull _ (ptree_ext (ι := O))).pull _ (ptree_ext (ι := fun p => (P p.1).Key p.2))
  have letters := two.pull _ (ptree_ext (ι := fun _ => Fin 3))
  have products := two.pull _
    (ptree_ext (ι := fun q => TopTask (I q.1.1) (I' q.1.1) (Name q.1.1) (Col q.1.1) (T q.1.1).Node × J q.1.1))
  have keys : Coins (ext e O) fun p => (P p.1).Key p.2 := by
    obtain ⟨-, _, -, _, _, _, _, -, -, keyed, masks⟩ := h
    have rows := Coins.pi (e := ext e O) (δ := fun p i => ((P p.1).f p.2 i).K) (by ptime) keyed.coins
    have masks := Coins.pi (e := ext e O) (δ := fun p c => ((P p.1).M p.2 c).K) (by ptime) masks.key
    exact rows.prod masks
  exact ⟨keys, two.pad PTime.var.weaken .var,
    letters.mul PTime.var.weaken.weaken PTime.var.weaken hkind.weaken.weaken.weaken .var,
    letters.mask PTime.var.weaken.weaken PTime.var.weaken hkind.weaken.weaken.weaken .var,
    letters.cof PTime.var.weaken.weaken PTime.var.weaken hkind.weaken.weaken.weaken .var,
    products.fst PTime.var.weaken.weaken PTime.var.weaken .var,
    products.snd PTime.var.weaken.weaken PTime.var.weaken .var⟩

end NoAdvice.Shifts
