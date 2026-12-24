import Superlinear.Halving.Steps
import Superlinear.Networks.Subgroup
import Superlinear.Networks.Loops

/-! # Energy-bounded networks (Definition 10.5)

Between two saving steps the loads depend on the data. The paper bounds the energy of a network on its support. We ask
instead that the network be easy on those data for which its energy is low, and say nothing about other data. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {k a D wires y c : ℕ} {Δ : Type} [Bits Δ] {f : Frame}

/-- Bounds on the degree of a network, on its number of wires at all sites, on its loads, and on the constant of its
tameness. -/
structure Network.Bounded (N : Network (Word k) Δ) (f : Frame) (degree wires load tame : ℕ) : Prop where
  degree_le : N.DegreeAtMost degree
  wires_le : Fintype.card N.Wire * 2 ^ k ≤ wires
  load_le : ∀ e δ, N.load e δ ≤ load
  load_tame : load ≤ tame * 2 ^ f.h
  isTame : N.Tame (2 ^ f.h) f.r tame

/-- All networks with `2 ^ dim` sites and these bounds are easy on the data for which they have at most the given
energy. The number `ports`, the paper's `P`, bounds the degree times the number of nodes at all sites. So it forces the
nodes to become fewer as the degree grows. -/
def Frame.LowEnergyAreEasy (f : Frame) (dim degree ports wires load : ℕ) (energy : ℝ) (tame cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (N : Network (Word dim) Δ),
    N.Bounded f degree wires load tame → degree * (Fintype.card N.Node * 2 ^ dim) ≤ ports →
    Easy f.budget A cost (fun δ => N.energy A δ ≤ energy) (N.contraction A)

/-! ## The elementary operations keep these bounds -/

namespace Network.Bounded

theorem withoutLoops {N : Network (Word k) Δ} (h : N.Bounded f D wires y c) (A : Translations (Word k) Δ) :
    (N.withoutLoops A).Bounded f D wires y (c + c * c) where
  degree_le := h.degree_le.withoutLoops A
  wires_le := (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)).trans h.wires_le
  load_le _ _ := h.load_le _ _
  load_tame := h.load_tame.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  isTame := h.isTame.withoutLoops A f.r_pos

theorem restrict {N : Network (Word (k + a)) Δ} (h : N.Bounded f D wires y c) (A : Translations (Word (k + a)) Δ)
    (φ : Word a × Word k ≃+ Word (k + a)) : (N.restrict A φ).Bounded f D wires y c where
  degree_le u := (N.card_ends_restrict A φ u).trans (h.degree_le u.1)
  wires_le := by
    refine le_of_eq_of_le ?_ h.wires_le
    show Fintype.card (N.Wire × Word a) * _ = _
    rw [Fintype.card_prod, card_word]
    ring
  load_le _ _ := h.load_le _ _
  load_tame := h.load_tame
  isTame := h.isTame.restrict A φ

theorem orient {N : Network (Word k) Δ} (h : N.Bounded f D wires y c) (A : Translations (Word k) Δ)
    (start : N.Wire → Bool) : (N.orient A start).Bounded f D wires y c where
  degree_le u := (N.card_ends_orient A start u).trans (h.degree_le u)
  wires_le := h.wires_le
  load_le _ _ := h.load_le _ _
  load_tame := h.load_tame
  isTame := h.isTame.orient A start

end Network.Bounded
end Superlinear
