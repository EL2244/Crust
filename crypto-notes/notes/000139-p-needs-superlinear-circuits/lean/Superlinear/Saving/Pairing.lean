import Superlinear.Saving.Gadgets
import Superlinear.Networks.Boxes
import Superlinear.Networks.Merge

/-! # Cutting pairs of wires open (Step 5 of Proposition 11.2, first part)

Suppose that some wires of a network are arranged in pairs. Cut these wires, so that each of their ends has a number of
its own, and contract the rest of the network. The result is a function of the numbers at the cut ends. The network is
the sum of this function times the tests that both ends of each cut wire agree.

So to change the network we only have to change these tests, one pair at a time. The paper's half-wires serve the same
purpose. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-- Some of the wires `W`, arranged in disjoint pairs. -/
structure Pairing (W : Type) : Type 1 where
  /-- The names of the pairs. -/
  Pair : Type
  /-- The names of the wires that are in no pair. -/
  Rest : Type
  [finitePair : Fintype Pair] [decPair : DecidableEq Pair] [finiteRest : Fintype Rest] [decRest : DecidableEq Rest]
  /-- A wire is one of the two wires of a pair, or it is single. -/
  kind : W ≃ Pair × Bool ⊕ Rest

attribute [instance] Pairing.finitePair Pairing.decPair Pairing.finiteRest Pairing.decRest

namespace Pairing
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

section
variable {W : Type} (P : Pairing W)

open Classical in
/-- The pairing in which the pair `p` consists of the wires `f (p, false)` and `f (p, true)`. -/
abbrev ofInjective {Pair : Type} [Fintype W] [Fintype Pair] {f : Pair × Bool → W} (injective : Function.Injective f) :
    Pairing W where
  Pair := Pair
  Rest := {e // e ∉ Set.range f}
  kind := (((Equiv.ofInjective f injective).sumCongr (.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))).symm

/-- The wire `k` of the pair `p`. -/
def wire (p : P.Pair) (k : Bool) : W := P.kind.symm (.inl (p, k))

/-- A wire that is in no pair. -/
def single (r : P.Rest) : W := P.kind.symm (.inr r)

/-- An end of a pair, as a wire end. -/
abbrev terminal (x : P.Pair × Terminal) : W × Bool := (P.wire x.1 x.2.1, x.2.2)

@[simp] theorem kind_wire (p : P.Pair) (k : Bool) : P.kind (P.wire p k) = .inl (p, k) := P.kind.apply_symm_apply _

@[simp] theorem kind_single (r : P.Rest) : P.kind (P.single r) = .inr r := P.kind.apply_symm_apply _

theorem paired_or_single (e : W) : (∃ p k, e = P.wire p k) ∨ ∃ r, e = P.single r := by
  obtain ⟨x | r, rfl⟩ := P.kind.symm.surjective e
  exacts [.inl ⟨x.1, x.2, rfl⟩, .inr ⟨r, rfl⟩]

theorem terminal_injective : Function.Injective P.terminal := fun x y same => by
  simpa [wire, Prod.ext_iff, and_assoc] using same

theorem card_pair_le [Fintype W] : Fintype.card P.Pair ≤ Fintype.card W := by
  rw [Fintype.card_congr P.kind]
  lengths
  omega

theorem sum_wires [Fintype W] (f : W → ℕ) : ∑ e, f e = ∑ p, ∑ k, f (P.wire p k) + ∑ r, f (P.single r) := by
  rw [← P.kind.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- An assignment consists of two numbers `y` for each pair and one number `z` for each single wire, at each site. -/
theorem sum_box [Fintype W] [DecidableEq W] (n : W × G → ℕ) (f : (W × G → ℕ) → ℝ) :
    ∑ z ∈ box n, f z =
      ∑ y ∈ Fintype.piFinset fun p : P.Pair × G =>
        range (2 ^ n (P.wire p.1 false, p.2)) ×ˢ range (2 ^ n (P.wire p.1 true, p.2)),
      ∑ z ∈ box fun r : P.Rest × G => n (P.single r.1, r.2),
      f fun w =>
        (P.kind w.1).elim (fun x => if x.2 then (y (x.1, w.2)).2 else (y (x.1, w.2)).1) fun r => z (r, w.2) := by
  rw [← sum_product']
  symm
  refine sum_nbij'
    (fun (y : (P.Pair × G → ℕ × ℕ) × (P.Rest × G → ℕ)) (w : W × G) =>
      (P.kind w.1).elim (fun x => if x.2 then (y.1 (x.1, w.2)).2 else (y.1 (x.1, w.2)).1) fun r => y.2 (r, w.2))
    (fun z => (fun p => (z (P.wire p.1 false, p.2), z (P.wire p.1 true, p.2)), fun r => z (P.single r.1, r.2)))
    ?joined ?split (by simp) ?back fun _ _ => rfl
  all_goals simp only [mem_product, Fintype.mem_piFinset]
  case joined =>
    rintro x fits ⟨e, a⟩
    rcases P.paired_or_single e with ⟨p, _ | _, rfl⟩ | ⟨r, rfl⟩
    exacts [by simpa using (fits.1 (p, a)).1, by simpa using (fits.1 (p, a)).2, by simpa using fits.2 (r, a)]
  case split => exact fun z fits => ⟨fun _ => ⟨fits _, fits _⟩, fun _ => fits _⟩
  case back =>
    refine fun z _ => funext fun ⟨e, a⟩ => ?_
    rcases P.paired_or_single e with ⟨p, _ | _, rfl⟩ | ⟨r, rfl⟩ <;> simp

/-- The number at the end `i` of the wire of the site `b`, if the pairs have the numbers `Y` at their ends and the
single wires carry `z`. -/
def numberAtEnd (Y : P.Pair × G → Terminal → ℕ) (z : P.Rest × G → ℕ) (i : W × Bool) (b : G) : ℕ :=
  (P.kind i.1).elim (fun x => Y (x.1, b) (x.2, i.2)) fun r => z (r, b)

end

variable {N : Network G Δ} (P : Pairing N.Wire) (A : Translations G Δ)

/-- All ways to put numbers at the four ends of every pair at every site. -/
def endValues (δ : Δ) : Finset (P.Pair × G → Terminal → ℕ) :=
  Fintype.piFinset fun p => box fun i => N.load (P.wire p.1 i.1) (A.act p.2 δ)

theorem mem_endValues {δ : Δ} {Y : P.Pair × G → Terminal → ℕ} :
    Y ∈ P.endValues A δ ↔ ∀ p i, Y p i < 2 ^ N.load (P.wire p.1 i.1) (A.act p.2 δ) := by
  simp only [endValues, Fintype.mem_piFinset, mem_range]

/-- The value of the network with its pairs cut open, and with the numbers `Y` at their ends. -/
def opened (δ : Δ) (Y : P.Pair × G → Terminal → ℕ) : ℝ :=
  ∑ z ∈ box fun r : P.Rest × G => N.load (P.single r.1) (A.act r.2 δ), N.term A δ (P.numberAtEnd Y z)

/-- A wire is the test that the numbers at its two ends agree. -/
theorem contraction_eq_opened (δ : Δ) : N.contraction A δ =
    ∑ Y ∈ P.endValues A δ, (∏ p, 𝟙[∀ k, Y p (nearEnd k) = Y p (farEnd k)]) * P.opened A δ Y := by
  rw [Network.contraction, Network.assignments, P.sum_box fun e => N.load e.1 (A.act e.2 δ)]
  -- Write the number on a wire at both its ends. This gives all `Y` that pass the tests.
  refine sum_of_injOn (fun y p i => if i.1 then (y p).2 else (y p).1) ?injective ?fits ?others ?term
  case injective =>
    refine fun y _ y' _ same => funext fun p => ?_
    exact Prod.ext (congrFun (congrFun same p) (nearEnd false)) (congrFun (congrFun same p) (nearEnd true))
  case fits =>
    intro y fits
    simp only [mem_coe, Fintype.mem_piFinset, mem_product, mem_range] at fits
    rw [mem_coe, mem_endValues]
    rintro p ⟨_ | _, _⟩
    exacts [(fits p).1, (fits p).2]
  case others =>
    intro Y fits other
    rw [mem_endValues] at fits
    rw [prod_ind]
    refine mul_eq_zero_of_left (ind_neg fun agree => other ?_) _
    refine ⟨fun p => (Y p (nearEnd false), Y p (nearEnd true)), ?_, funext fun p => funext ?_⟩
    · simp only [mem_coe, Fintype.mem_piFinset, mem_product, mem_range]
      exact fun p => ⟨fits p (nearEnd false), fits p (nearEnd true)⟩
    · rintro ⟨_ | _, _ | _⟩
      exacts [rfl, agree p false, rfl, agree p true]
  case term =>
    intro y _
    simp only [implies_true, ind_true, prod_const_one, one_mul]
    refine sum_congr rfl fun z _ => prod_congr rfl fun a _ => prod_congr rfl fun u _ => congrArg _ (funext ?_)
    rintro ⟨e, side⟩
    rcases P.paired_or_single e with ⟨p, k, rfl⟩ | ⟨r, rfl⟩ <;> simp [numberAtEnd]

/-- Merging nodes does not change the opened network either. -/
theorem opened_merge {U : Type} [Fintype U] [DecidableEq U] (host : N.Node → U) (lag : N.Node → G) (δ : Δ)
    (Y : P.Pair × G → Terminal → ℕ) : opened (N := N.merge A host lag) P A δ Y = P.opened A δ Y :=
  sum_congr rfl fun _ _ => N.term_merge A host lag δ _

/-- The energy on the paired wires. -/
def energy (δ : Δ) : ℕ := ∑ a, ∑ p, ∑ k, N.load (P.wire p k) (A.act a δ) ^ 2

variable (N) in
/-- In the network `N`, the ends of every pair have been merged in the way `o`. -/
def Merged (o : Merging) : Prop :=
  ∀ p i j, o.Together i j →
    N.node (P.terminal (p, i)) = N.node (P.terminal (p, j)) ∧
    N.offset (P.terminal (p, i)) = N.offset (P.terminal (p, j))

end Pairing
end Superlinear
