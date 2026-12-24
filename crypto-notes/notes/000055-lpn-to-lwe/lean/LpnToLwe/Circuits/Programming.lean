import LpnToLwe.Circuits.Space
import Shared.Complexity.Circuit.Boolean

/-!
# Subroutines

Long sums, products and case distinctions need only a few registers more than their terms. A subroutine either reads its
argument from given bits (`ComputableIn`), or takes over the registers that hold it (`InPlace`), so that a long chain of
calls needs no more space than one.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {Y ι P O : Type} {A C : Set (Y → F2)} {S S' τ τ' t t' ℓ : ℕ}

/-- The bits of a string that depends on the input. -/
def bitsOf (x : Y → ι → F2) : Set (Y → F2) := Set.range fun i y => x y i

theorem bitsOf_subset {x : Y → ι → F2} : bitsOf x ⊆ A ↔ ∀ i, (fun y => x y i) ∈ A := Set.range_subset_iff

namespace Computes

/-- Compute a string, and then use it, with the other registers as work space. -/
theorem thenUse [Fintype ι] {x : Y → ι → F2} (h : Computes A S τ (bitsOf x)) (h' : Computes (A ∪ bitsOf x) S' τ' C)
    (room : Fintype.card ι + S' ≤ S) : Computes A S (τ + τ') C := by
  have all : (fun i y => x y i) '' (univ : Finset ι) = bitsOf x := by simp [bitsOf]
  exact (andThen (all ▸ h) (all ▸ h') room).subset Set.subset_union_right

/-- One register keeps a running result while the next term is computed. -/
theorem running (op : F2 → F2 → F2) {f g : Y → F2} (h : Computes A (S + 2) τ {f}) (h' : Computes A S τ' {g}) :
    Computes A (S + 2) (τ + (τ' + 1)) {fun y => op (g y) (f y)} :=
  thenUse (x := fun y (_ : Unit) => f y) (h.subset (bitsOf_subset.2 fun _ => rfl))
    ((h'.inputs Set.subset_union_left).trans (.op op (.inr (.inr rfl)) (.inr (.inl (.inr ⟨(), rfl⟩)))))
    (by rw [Fintype.card_unit]; omega)

theorem longSum (s : Finset ι) {f : ι → Y → F2} (h : ∀ i, Computes A S τ {f i}) :
    Computes A (S + 2) (#s * (τ + 1) + 1) {fun y => ∑ i ∈ s, f i y} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).le (by omega) (by omega)
  | insert i s hi ih =>
    simp only [sum_insert hi, card_insert_of_notMem hi]
    exact (ih.running (· + ·) (h i)).le le_rfl (by linarith)

theorem longProduct (s : Finset ι) {f : ι → Y → F2} (h : ∀ i, Computes A S τ {f i}) :
    Computes A (S + 2) (#s * (τ + 1) + 1) {fun y => ∏ i ∈ s, f i y} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).le (by omega) (by omega)
  | insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi]
    exact (ih.running (· * ·) (h i)).le le_rfl (by linarith)

/-- Choose one of many single steps according to a few given bits, by trying all their values. -/
theorem select [Fintype ι] {x : Y → ι → F2} {g : (ι → F2) → Y → F2} (hx : bitsOf x ⊆ A)
    (h : ∀ v, Computes A 1 1 {g v}) :
    Computes A 5 (2 ^ Fintype.card ι * (Fintype.card ι * 2 + 4) + 1) {fun y => g (x y) y} := by
  classical
  have test (v : ι → F2) := longProduct univ fun i =>
    op (A := A) (fun a _ => a + v i + 1) (.inr (hx ⟨i, rfl⟩)) (.inl rfl)
  refine ((longSum univ fun v => (test v).running (· * ·) (h v)).congr fun y => ?_).le le_rfl (by simp)
  simp [F2.prod_add_add_one]

/-- A program is a circuit with one gate for each step. -/
theorem toCircuit [Bits Y] {f : Y → F2} (h : Computes (Complexity.inputs Y) S τ {f}) : HasCirc f τ := by
  obtain ⟨Z, holds, sub⟩ := h
  suffices ∃ n ≤ τ, ∃ W, AddGates (Complexity.inputs Y) n W ∧ Complexity.inputs Y ∪ ↑Z ⊆ W from
    let ⟨n, le, W, gates, wires⟩ := this
    hasCirc_F2.2 ⟨n, le, W, gates, wires (sub rfl)⟩
  clear sub
  induction holds with
  | start => exact ⟨0, Nat.zero_le _, _, .start, by simp⟩
  | step op _ ha hb new _ ih =>
    obtain ⟨n, le, W, gates, wires⟩ := ih
    have operands := Set.insert_subset (wires (.inl (const_mem_inputs 0))) wires
    exact ⟨n + 1, by omega, _, gates.gate op (operands ha) (operands hb), Set.union_subset
      (fun z hz => .inr (wires (.inl hz))) fun z hz => (new z hz).imp_right fun old => wires (.inr old)⟩

/-- A circuit is a program with one register for each gate and each constant. -/
theorem ofCircuit {X : Type} [Bits Y] [Bits X] {f : Y → X} (h : HasCirc f τ) :
    Computes (Set.range bit) (τ + 2) (τ + 2) (bitsOf fun y => bits (f y)) := by
  have add {n B z} (h : Computes (Y := Y) (Set.range bit) n n B) (h' : Computes (Set.range bit ∪ B) 1 1 {z}) :
      Computes (Set.range bit) (n + 1) (n + 1) (insert z B) :=
    h.trans (h'.imp fun _ h => ⟨h.1, Set.insert_subset (h.2 rfl) fun _ hb => .inl (.inr hb)⟩)
  obtain ⟨n, le, W, gates, outputs⟩ := h
  refine mono (S := n + 2) (τ := n + 2) ?_ subset_rfl (by omega) (by omega) (bitsOf_subset.2 outputs)
  clear outputs le
  induction gates with
  | start =>
    refine (add (add (n := 0) (of_subset subset_rfl) (const 0)) (const 1)).subset ?_
    rintro _ (h | ⟨c, rfl⟩)
    · exact .inr (.inr h)
    · rcases F2.eq_zero_or_one c with rfl | rfl <;> simp
  | gate op _ ha hb ih => exact add ih (.op op (.inr (.inr ha)) (.inr (.inr hb)))

end Computes

/-- Each output bit of `f` takes `S` registers and `t` steps, given its two arguments. -/
def ComputableIn (f : (P → F2) → (Fin ℓ → F2) → O → F2) (S t : ℕ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃A : Set (Y → F2)⦄ ⦃pub seed⦄, bitsOf pub ⊆ A → bitsOf seed ⊆ A →
    ∀ o, Computes A S t {fun y => f (pub y) (seed y) o}

/-- Once the seed has been computed, each output bit of `f` takes `t` more steps in the same `S` registers. -/
def InPlace (f : (P → F2) → (Fin ℓ → F2) → O → F2) (S t : ℕ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃A : Set (Y → F2)⦄ ⦃pub seed τ⦄, bitsOf pub ⊆ A → Computes A S τ (bitsOf seed) →
    ∀ o, Computes A S (τ + t) {fun y => f (pub y) (seed y) o}

variable {f : (P → F2) → (Fin ℓ → F2) → O → F2}

theorem InPlace.computableIn (h : InPlace f S t) : ComputableIn f S t := fun _ _ _ _ hp hs o => by
  simpa using h (τ := 0) hp (.of_subset hs) o

theorem ComputableIn.inPlace (h : ComputableIn f S t) (room : ℓ + S ≤ S') : InPlace f S' t := fun _ _ _ _ _ hp hs o =>
  hs.thenUse (h (hp.trans Set.subset_union_left) Set.subset_union_right o) (by simpa using room)

theorem ComputableIn.hasCirc [Finite P] [Fintype O] (h : ComputableIn f S t) :
    HasCirc (fun z : (P → F2) × (Fin ℓ → F2) => f z.1 z.2) (Fintype.card O * t) :=
  .pi_const fun o => (h (Y := (P → F2) × (Fin ℓ → F2)) (pub := Prod.fst) (seed := Prod.snd)
    (bitsOf_subset.2 fun p => .inl ⟨.inl ⟨p, ()⟩, rfl⟩) (bitsOf_subset.2 fun r => .inl ⟨.inr ⟨r, ()⟩, rfl⟩) o).toCircuit

end LpnToLwe
