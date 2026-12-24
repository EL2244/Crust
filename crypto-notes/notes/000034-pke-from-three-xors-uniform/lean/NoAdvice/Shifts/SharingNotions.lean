import NoAdvice.Shifts.Notions
import NoAdvice.Shifts.Polynomials

/-! # Sharing products of polynomials, for algorithms

A realization of a sharing consists of keys, and of polynomials whose coefficients depend on them. The reduction has to
draw the keys and write down the polynomials. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X Cl O I I' Sy J Cp Pc : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (O a)] [∀ a, Fintype (O a)] [∀ a, Coded (Sy a)]
  [∀ a, Fintype (Sy a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
  {Z : ∀ a, Sharing (X a) (Cl a) (O a) (I a) (I' a) (Sy a) (J a) (Cp a) (Fin 3) (Pc a)}

/-- The keys of every origin can be drawn, and its polynomials and tables are computed from them. -/
structure USharing (e : α → Unif.Tree) (M : ∀ a, (Z a).Maps 0 1) [∀ a o, Coded ((M a).K o)] : Prop where
  coins : Coins (ext e O) fun p => (M p.1).K p.2
  pads : UPoly (ext (ext e O) fun p => (M p.1).K p.2) fun q => (M q.1.1).pad q.1.2 q.2
  muls : UPoly (ext (ext (ext e O) fun p => (M p.1).K p.2) fun _ => Fin 3) fun r => (M r.1.1.1).mul r.1.1.2 r.1.2 r.2
  masks : UPoly (ext (ext (ext e O) fun p => (M p.1).K p.2) fun _ => Fin 3) fun r => (M r.1.1.1).mask r.1.1.2 r.1.2 r.2
  cofs : PTime (ext (ext (ext e O) fun p => (M p.1).K p.2) fun _ => Fin 3) fun r => (M r.1.1.1).cof r.1.1.2 r.1.2 r.2
  fsts : UPoly (ext (ext (ext e O) fun p => (M p.1).K p.2) fun q => J q.1.1) fun r => (M r.1.1.1).fst r.1.1.2 r.1.2 r.2
  snds : PTime (ext (ext (ext e O) fun p => (M p.1).K p.2) fun q => J q.1.1) fun r => (M r.1.1.1).snd r.1.1.2 r.1.2 r.2

namespace USharing
variable {M : ∀ a, (Z a).Maps 0 1} [∀ a o, Coded ((M a).K o)] (h : USharing e M) {o : ∀ a, O a}
  {k : ∀ a, (M a).K (o a)} {l : α → Fin 3} {j : ∀ a, J a}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : USharing e' fun a => M (φ a) :=
  have one := hφ.ext_map O
  have two := one.ext_map fun p => (M p.1).K p.2
  have letters := two.ext_map fun _ => Fin 3
  have products := two.ext_map fun q => J q.1.1
  ⟨h.coins.pull _ one, h.pads.pull _ two, h.muls.pull _ letters, h.masks.pull _ letters, h.cofs.pull _ letters,
    h.fsts.pull _ products, h.snds.pull _ products⟩

theorem key (ho : PTime e o) : Coins e fun a => (M a).K (o a) := h.coins.pull _ ho.ptree_ext

variable (ho : PTime e o) (hk : PTime e k)
include ho hk

theorem pad : UPoly e fun a => (M a).pad (o a) (k a) := h.pads.pull (fun a => ⟨⟨a, o a⟩, k a⟩) (ho.ptree_ext.node hk)
theorem mul (hl : PTime e l) : UPoly e fun a => (M a).mul (o a) (k a) (l a) :=
  h.muls.pull (fun a => ⟨⟨⟨a, o a⟩, k a⟩, l a⟩) ((ho.ptree_ext.node hk).node hl)
theorem mask (hl : PTime e l) : UPoly e fun a => (M a).mask (o a) (k a) (l a) :=
  h.masks.pull (fun a => ⟨⟨⟨a, o a⟩, k a⟩, l a⟩) ((ho.ptree_ext.node hk).node hl)
theorem cof (hl : PTime e l) : PTime e fun a => (M a).cof (o a) (k a) (l a) :=
  h.cofs.pull (fun a => ⟨⟨⟨a, o a⟩, k a⟩, l a⟩) ((ho.ptree_ext.node hk).node hl)
theorem fst (hj : PTime e j) : UPoly e fun a => (M a).fst (o a) (k a) (j a) :=
  h.fsts.pull (fun a => ⟨⟨⟨a, o a⟩, k a⟩, j a⟩) ((ho.ptree_ext.node hk).node hj)
theorem snd (hj : PTime e j) : PTime e fun a => (M a).snd (o a) (k a) (j a) :=
  h.snds.pull (fun a => ⟨⟨⟨a, o a⟩, k a⟩, j a⟩) ((ho.ptree_ext.node hk).node hj)

end USharing

section Views
variable {X Cl O I I' Sy J Cp Pc : Type} [Fintype X] [DecidableEq X] [Fintype O] [Fintype Sy] [Fintype J]
  {Z : Sharing X Cl O I I' Sy J Cp (Fin 3) Pc} (M : Z.Maps 0 1)

/-- The coins of a sharing: for each origin, a key and a uniform table for each symbol. -/
abbrev SharingCoins : Type := ∀ o, M.K o × ∀ ν, Bl ((Z.sym o).win ν)

/-- The aggregates, for the factors x and y. -/
def aggregates (x y : O → Table X) (k : ∀ o, M.K o) (v : O → Sy → Table X) : Option (Fin 3) → Table X :=
  Sharing.post x y (fun o => MvPolynomial.eval (v o) (M.pad o (k o)))
    (fun o l => MvPolynomial.eval (v o) (M.mul o (k o) l)) fun o l => MvPolynomial.eval (v o) (M.mask o (k o) l)

/-- The products on the sides t. -/
def selected (t : O → F2) (k : ∀ o, M.K o) (v : O → Sy → Table X) (o : O) : J → Fin 2 → Table X :=
  onSide (Z.side o) (t o) fun j => ![MvPolynomial.eval (v o) (M.fst o (k o) j), M.snd o (k o) j]

end Views

namespace USharing
variable {M : ∀ a, (Z a).Maps 0 1} [∀ a o, Coded ((M a).K o)] (h : USharing e M) (hZ : Unif.Listed e fun a => X a → F2)
  {k : ∀ a o, (M a).K o} {v : ∀ a, O a → Sy a → Table (X a)}
include h hZ

theorem aggregates {x y : ∀ a, O a → Table (X a)} (hx : PTime e x) (hy : PTime e y) (hk : PTime e k) (hv : PTime e v) :
    PTime e fun a => Shifts.aggregates (M a) (x a) (y a) (k a) (v a) := by
  have := hx.listed
  refine .pi_const fun l => ?_
  cases l <;> dsimp only [Shifts.aggregates, Sharing.post] <;> ptime [UPoly.eval, pad, mul, mask]

theorem selected {t : ∀ a, O a → F2} (side : PTime e fun a => (Z a).side) (ht : PTime e t) (hk : PTime e k)
    (hv : PTime e v) : PTime e fun a => Shifts.selected (M a) (t a) (k a) (v a) :=
  .lam ht.listed (.lam side.unlam.listed (by dsimp only [Shifts.selected, onSide]; ptime [UPoly.eval, fst, snd]))

end USharing

/-- For all sides and all factors on their windows, the aggregates look uniform beside the products on these sides. -/
def SharingHides [HasInput α] (e : α → Unif.Tree) (M : ∀ a, (Z a).Maps 0 1) : Prop :=
  ∀ ⦃α' : Type⦄ [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
    ∀ (t : ∀ a, O (φ a) → F2) (x y : ∀ a, O (φ a) → Table (X (φ a))), PTime e' t → PTime e' x → PTime e' y →
    (∀ a o, x a o ∈ ⨆ i, Bl ((Z (φ a)).α o i)) → (∀ a o, y a o ∈ ⨆ j, Bl ((Z (φ a)).β o j)) →
    Secure e' (fun a => law fun ω : SharingCoins (M (φ a)) =>
        (aggregates (M (φ a)) (x a) (y a) (fun o => (ω o).1) fun o ν => (ω o).2 ν,
          selected (M (φ a)) (t a) (fun o => (ω o).1) fun o ν => (ω o).2 ν))
      fun a => law fun q : (∀ l, (Z (φ a)).space l) × SharingCoins (M (φ a)) =>
        (fun l => (q.1 l : Table (X (φ a))), selected (M (φ a)) (t a) (fun o => (q.2 o).1) fun o ν => (q.2 o).2 ν)

end NoAdvice.Shifts
