import ThreeXors.Pads.TwoPartDecomposition.IngredientsOfMasks
import ThreeXors.Pads.TwoPartDecomposition.ParityCheckMatrices

/-! # Families of separated subsets

The families of sets for Step 2 in the proof of Lemma 17.7 (`exists_separated_subsets`). There are at most 2^o families,
each of 2^o subsets of a set of 32 o elements, and they have one set in common. Each set has at least o elements outside
any other. Fewer than o elements always lie together in an even number of the sets of a family. -/

open scoped Classical

noncomputable section
namespace Pke.Halving.Step
open Finset Pke.NormalForm Pke.LookupMatrices

variable {m o : ℕ}

/-- The vector that equals `a` on the block `g` and vanishes on the other blocks. -/
def inBlock (g : Fin m) (a : Fin o → F2) : Fin m × Fin o → F2 := fun x => if x.1 = g then a x.2 else 0

/-- The vectors that vanish outside the block `g`. They index the sets of the family `g`. -/
def blockVectors (o : ℕ) (g : Fin m) : Finset (Fin m × Fin o → F2) :=
  univ.filter fun χ => ∀ x : Fin m × Fin o, x.1 ≠ g → χ x = 0

theorem mem_blockVectors {g : Fin m} {χ : Fin m × Fin o → F2} :
    χ ∈ blockVectors o g ↔ ∀ x : Fin m × Fin o, x.1 ≠ g → χ x = 0 :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- A vector that vanishes outside a block is determined by that block. -/
theorem inBlock_restrict {g : Fin m} {χ : Fin m × Fin o → F2} (h : χ ∈ blockVectors o g) :
    inBlock g (fun i => χ (g, i)) = χ := funext fun x => by
  by_cases hx : x.1 = g
  · exact (ite_eq_left hx).trans (by rw [← hx])
  · exact (ite_eq_right hx).trans (mem_blockVectors.1 h x hx).symm

theorem add_ne_zero_of_bits_ne {α : Type} {v v' : α → F2} (h : v ≠ v') : v + v' ≠ 0 := fun e => h (funext fun x => by
  have := congrFun e x
  rw [Pi.add_apply, Pi.zero_apply] at this
  revert this; generalize v x = a; generalize v' x = b; revert a b; decide)

/-- There are `16 o` linear forms such that any two different vectors, each supported on one block, are separated by at
least `o` of them. -/
theorem rows (o1 : 1 ≤ o) (hm : m ≤ 2 ^ o) :
    ∃ c : Fin (16 * o) → Fin m × Fin o → F2, ∀ g g', ∀ χ ∈ blockVectors o g, ∀ χ' ∈ blockVectors o g', χ ≠ χ' →
      ∃ s : Finset (Fin (16 * o)), o ≤ #s ∧ ∀ k ∈ s, ∑ p, c k p * χ p ≠ ∑ p, c k p * χ' p := by
  -- There are at most 2 ^ (4 o) pairs of vectors, so a random code gives each of their differences more than o ones.
  have one : Fintype.card (Fin m × (Fin o → F2)) ≤ 2 ^ (2 * o) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ hm
  obtain ⟨c, hc⟩ := exists_forms ballSt (κ := Fin (16 * o)) (Ω := Fin m × Fin o → F2)
    (X := (Fin m × (Fin o → F2)) × (Fin m × (Fin o → F2)))
    (fun _ x c => ∑ p, c p * (inBlock x.1.1 x.1.2 + inBlock x.2.1 x.2.2) p = 0) (fun _ => univ)
    (fun x => inBlock x.1.1 x.1.2 ≠ inBlock x.2.1 x.2.2) (n := 2 * o + 2 * o) (s := o)
    (by rw [Fintype.card_prod, pow_add]; exact Nat.mul_le_mul one one) (by rw [Fintype.card_fin]; omega)
    (fun x hx k _ => by convert half_zero (add_ne_zero_of_bits_ne hx))
    fun x _ => by rw [card_univ, Fintype.card_fin]; omega
  refine ⟨c, fun g g' χ h χ' h' ne => ?_⟩
  have := hc ((g, fun i => χ (g, i)), (g', fun i => χ' (g', i)))
    (by rw [inBlock_restrict h, inBlock_restrict h']; exact ne)
  refine ⟨_, this.le, fun k hk e => ?_⟩
  simp only [mem_filter] at hk
  apply hk.2
  show ∑ p, c k p * (inBlock g (fun i => χ (g, i)) + inBlock g' fun i => χ' (g', i)) p = 0
  rw [inBlock_restrict h, inBlock_restrict h']
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
  rw [e]
  exact CharTwo.add_self_eq_zero _

/-- The set of a vector is the graph of its values under the `16 o` forms of `rows`. Fewer than `o` forms have a common
nontrivial zero in each block, and adding it pairs off the sets of the family that contain `T`. -/
theorem exists_separated_subsets {σ : Type} [DecidableEq σ] (o1 : 1 ≤ o) (hm : m ≤ 2 ^ o) (O : Finset σ)
    (hO : #O = 32 * o) :
    ∃ P : (Fin m × Fin o → F2) → Finset σ, (∀ χ, P χ ⊆ O) ∧
      (∀ g g', ∀ χ ∈ blockVectors o g, ∀ χ' ∈ blockVectors o g', χ ≠ χ' → o ≤ #(P χ \ P χ')) ∧
      ∀ (g : Fin m) (T : Finset σ), #T < o → ∑ χ ∈ blockVectors o g, (if T ⊆ P χ then (1 : F2) else 0) = 0 := by
  classical
  obtain ⟨c, hc⟩ := rows o1 hm
  -- O has an element for each form and each of its two values.
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (16 * o) × F2) (s := O)
    (by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, hO]; omega)
  let dot (k : Fin (16 * o)) (χ : Fin m × Fin o → F2) : F2 := ∑ p, c k p * χ p
  have dadd (k χ χ') : dot k (χ + χ') = dot k χ + dot k χ' := by
    simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
  let P (χ : Fin m × Fin o → F2) : Finset σ := univ.image fun k => e (k, dot k χ)
  have hP (χ k b) : e (k, b) ∈ P χ ↔ dot k χ = b := by
    refine ⟨fun h => ?_, fun h => h ▸ mem_image_of_mem _ (mem_univ k)⟩
    obtain ⟨k', -, q⟩ := mem_image.1 h
    have q' := Prod.mk.inj (e.injective q)
    exact q'.1 ▸ q'.2
  refine ⟨P, fun χ j hj => ?_, fun g g' χ h χ' h' ne => ?_, fun g T hT => ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hj
    exact he ⟨_, rfl⟩
  -- Each form that separates two vectors gives an element of one set that the other lacks.
  · obtain ⟨s, big, hs⟩ := hc g g' χ h χ' h' ne
    refine big.trans (card_le_card_of_injOn (fun k => e (k, dot k χ))
      (fun k hk => ?_) fun k _ k' _ q => (Prod.mk.inj (e.injective q)).1)
    exact mem_coe.2 (mem_sdiff.2 ⟨(hP ..).2 rfl, fun q => hs k (mem_coe.1 hk) ((hP ..).1 q).symm⟩)
  -- By pigeonhole, some nonzero d in the block is a zero of all the forms that occur in T.
  · let φ (a : Fin o → F2) (j : T) : F2 := if h : ∃ y, e y = j.1 then dot h.choose.1 (inBlock g a) else 0
    obtain ⟨a, a', ne, same⟩ : ∃ a a', a ≠ a' ∧ φ a = φ a' := by
      by_contra no
      have le := Fintype.card_le_of_injective φ fun a a' q => by_contra fun ne => no ⟨a, a', ne, q⟩
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe] at le
      exact absurd le (not_le.2 (Nat.pow_lt_pow_right one_lt_two hT))
    obtain ⟨d, hd⟩ : ∃ d, d = inBlock g a + inBlock g a' := ⟨_, rfl⟩
    have d0 : d ≠ 0 := hd ▸ add_ne_zero_of_bits_ne fun q => ne (funext fun i => by
      have := congrFun q (g, i)
      simpa only [inBlock, ite_true] using this)
    have dg (x : Fin m × Fin o) (hx : x.1 ≠ g) : d x = 0 := by
      rw [hd, Pi.add_apply]
      simp only [inBlock, ite_eq_right hx, add_zero]
    have kill (k b) (h : e (k, b) ∈ T) : dot k d = 0 := by
      have ex : ∃ y, e y = e (k, b) := ⟨_, rfl⟩
      have q := congrFun same ⟨_, h⟩
      simp only [φ, dite_eq_left ex] at q
      rw [e.injective ex.choose_spec] at q
      rw [hd, dadd, q]
      exact CharTwo.add_self_eq_zero _
    -- Adding d pairs off the sets that contain T.
    have back (χ : Fin m × Fin o → F2) : χ + d + d = χ := funext fun x => by
      rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hsub (χ) (h : T ⊆ P χ) : T ⊆ P (χ + d) := fun j hj => by
      obtain ⟨k, -, rfl⟩ := mem_image.1 (h hj)
      exact (hP ..).2 (by rw [dadd, kill k _ hj, add_zero])
    refine sum_involution (fun χ _ => χ + d) (fun χ _ => ?_) (fun χ _ _ h => ?_) (fun χ hχ => ?_) fun χ _ => back χ
    · rw [if_congr (⟨fun h => back χ ▸ hsub _ h, hsub χ⟩ : T ⊆ P (χ + d) ↔ T ⊆ P χ) rfl rfl]
      exact CharTwo.add_self_eq_zero _
    · exact d0 (add_left_cancel (a := χ) (h.trans (add_zero χ).symm))
    · exact mem_blockVectors.2 fun x hx => by rw [Pi.add_apply, mem_blockVectors.1 hχ x hx, dg x hx, add_zero]

end Pke.Halving.Step
