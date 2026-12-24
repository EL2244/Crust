import NoisyXor.Pads.Summands
import ThreeXors.Pads.Splitting.SplittingWithMovingWindows

/-! # Splitting an array of tables (Definition 8.2) -/

noncomputable section
namespace NoisyXor.Pads.Splitting
open Finset Pke Pke.Keys

variable {X A B J J' : Type} [DecidableEq X] [Fintype J] [Fintype J']

/-- Up to a remainder in `Θ`, the entry `f α β` is a sum of products `P α * Q β`, one for each cut `S j`. Within `Y`, the two
factors depend on opposite sides of the cut. -/
def Splits (Y : Finset X) (Θ : Submodule F2 (Table X)) (S : J → Finset X) (f : A → B → Table X) : Prop :=
  ∃ (P : J → A → Table X) (Q : J → B → Table X), (∀ j α, P j α ∈ Bl (Y \ S j)) ∧ (∀ j β, Q j β ∈ Bl (Y ∩ S j)) ∧
    ∀ α β, f α β + ∑ j, P j α * Q j β ∈ Θ

namespace Splits
variable {Y : Finset X} {Θ Θ' : Submodule F2 (Table X)} {S : J → Finset X} {f g : A → B → Table X}

theorem mono (h : Splits Y Θ S f) (le : Θ ≤ Θ') : Splits Y Θ' S f :=
  let ⟨P, Q, hP, hQ, rest⟩ := h; ⟨P, Q, hP, hQ, fun α β => le (rest α β)⟩

/-- The array matters only modulo `Θ`. -/
theorem congr (h : Splits Y Θ S g) (near : ∀ α β, f α β + g α β ∈ Θ) : Splits Y Θ S f := by
  obtain ⟨P, Q, hP, hQ, rest⟩ := h
  refine ⟨P, Q, hP, hQ, fun α β => ?_⟩
  simpa only [ZModModule.add_add_add_cancel] using add_mem (near α β) (rest α β)

/-- Each summand uses its own cuts. -/
theorem add {S : J ⊕ J' → Finset X} (hf : Splits Y Θ (fun j => S (.inl j)) f) (hg : Splits Y Θ (fun j => S (.inr j)) g) :
    Splits Y Θ S fun α β => f α β + g α β := by
  obtain ⟨P, Q, hP, hQ, rest⟩ := hf
  obtain ⟨P', Q', hP', hQ', rest'⟩ := hg
  refine ⟨Sum.elim P P', Sum.elim Q Q', Sum.rec hP hP', Sum.rec hQ hQ', fun α β => ?_⟩
  rw [Fintype.sum_sum_type, add_add_add_comm]
  exact add_mem (rest α β) (rest' α β)

/-- Some of the cuts may go unused. -/
theorem of_embedding (e : J' ↪ J) (h : Splits Y Θ (fun j => S (e j)) f) : Splits Y Θ S f := by
  obtain ⟨P, Q, hP, hQ, rest⟩ := h
  have blind {C : Type} {W : J → Finset X} {R : J' → C → Table X} (h : ∀ j c, R j c ∈ Bl (W (e j))) (j c) :
      Function.extend e R 0 j c ∈ Bl (W j) := by
    by_cases used : ∃ j', e j' = j
    · obtain ⟨j', rfl⟩ := used
      rw [e.injective.extend_apply]
      exact h j' c
    · rw [Function.extend_apply' _ _ _ used]
      exact zero_mem _
  refine ⟨Function.extend e P 0, Function.extend e Q 0, blind (W := fun j => Y \ S j) hP, blind (W := fun j => Y ∩ S j) hQ,
    fun α β => ?_⟩
  have same : ∑ j, P j α * Q j β = ∑ j, Function.extend e P 0 j α * Function.extend e Q 0 j β :=
    Fintype.sum_of_injective e e.injective _ _ (fun j hj => by rw [Function.extend_apply' _ _ _ hj]; exact zero_mul _)
      fun j => by rw [e.injective.extend_apply, e.injective.extend_apply]
  exact same ▸ rest α β

end Splits

/-- What we need to know of an inner node of the tree, for the constant `ω` and the scale `z`. It has six partitioned sets of
coordinates. Each has `ω` times as many columns as there are coordinates before it. -/
structure InnerNode (X : Type) [DecidableEq X] (ω z : ℕ) where
  below : Finset X
  set : Fin 6 → Finset X
  columns : Fin 6 → ℕ
  col : ∀ i, X → Fin (columns i)
  /-- The paper's `N_i`. -/
  before : Fin 6 → ℕ
  disjoint_below : ∀ i, Disjoint below (set i)
  disjoint : Pairwise fun i i' => Disjoint (set i) (set i')
  wide : ∀ i, ω * before i ≤ columns i
  below_le : ∀ i, 10 * (ω * (ω * z)) + #below ≤ before i
  set_le : ∀ {i' i}, i' < i → 10 * (ω * (ω * z)) + #below + #(set i') ≤ before i

/-- The remainders that the children of the node can hide: sums of tables that are blind to `z` columns of one set. -/
def InnerNode.remainders {ω z : ℕ} (ν : InnerNode X ω z) : Submodule F2 (Table X) := Keys.Node.thin ∅ ν.set ν.col z

end NoisyXor.Pads.Splitting
