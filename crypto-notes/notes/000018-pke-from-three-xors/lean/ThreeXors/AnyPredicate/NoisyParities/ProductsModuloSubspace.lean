import ThreeXors.AnyPredicate.NoisyParities.ArrayWithFewErrors
import ThreeXors.Pads.Tree.IndicesOfTwoSplittings

/-! # Sums of products at given cuts

An array of tables splits (`pdSplits`) if it is a sum of products at given cuts modulo a subspace, as in Definition
18.11. This property is preserved by sums and by adding cuts, so the two-part form and the errors can be split
separately.

This belongs to step 5 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.Keys.Shape Pke.BiasedNoise.Node

section
variable {X Key A B J J' : Type} [DecidableEq X]

/-- Definition 18.11 for given cuts S of Y. With the coordinates in D set to zero, the array f is a sum of products, one
at each cut, modulo M. The two factors of a product depend on different indices of the array. -/
def pdSplits [Fintype J] (Y D : Finset X) (S : J → Finset X) (M : Submodule F2 (Table X))
    (f : A → B → Key → Table X) : Prop :=
  ∃ (P : J → A → Key → Table X) (Q : J → B → Key → Table X), (∀ j al k, P j al k ∈ Bl (D ∪ (Y \ S j))) ∧
    (∀ j be k, Q j be k ∈ Bl (D ∪ (Y ∩ S j))) ∧
    ∀ al be k, (fun x => f al be k (zeroOn D x)) + ∑ j, P j al k * Q j be k ∈ M

variable [Fintype J] [Fintype J'] {Y D : Finset X} {M M' : Submodule F2 (Table X)} {f f' : A → B → Key → Table X}

theorem pdSplits.mono {S : J → Finset X} (h : pdSplits Y D S M f) (le : M ≤ M') : pdSplits Y D S M' f :=
  let ⟨P, Q, a, b, c⟩ := h
  ⟨P, Q, a, b, fun al be k => le (c al be k)⟩

/-- The sum of two arrays splits at their cuts taken together. -/
theorem pdSplits.add {S : J ⊕ J' → Finset X} (h : pdSplits Y D (fun j => S (.inl j)) M f)
    (h' : pdSplits Y D (fun j => S (.inr j)) M f') :
    pdSplits Y D S M fun al be k x => f al be k x + f' al be k x := by
  obtain ⟨P, Q, a, b, c⟩ := h
  obtain ⟨P', Q', a', b', c'⟩ := h'
  refine ⟨Sum.elim P P', Sum.elim Q Q', fun j => j.casesOn a a', fun j => j.casesOn b b', fun al be k => ?_⟩
  have := add_mem (c al be k) (c' al be k)
  rw [add_add_add_comm] at this
  rw [Fintype.sum_sum_type]
  exact this

/-- Further cuts do no harm, since their products can be zero. -/
theorem pdSplits.extend {S : J → Finset X} (ι : J' ↪ J) (h : pdSplits Y D (fun j => S (ι j)) M f) :
    pdSplits Y D S M f := by
  classical
  obtain ⟨P, Q, a, b, c⟩ := h
  -- Extend both lists of factors by zero, which is blind to everything.
  refine ⟨Function.extend ι P 0, Function.extend ι Q 0, fun j al k => ?_, fun j be k => ?_, fun al be k => ?_⟩
  · by_cases r : ∃ i, ι i = j
    · obtain ⟨i, rfl⟩ := r
      rw [ι.injective.extend_apply]
      exact a i al k
    · rw [Function.extend_apply' _ _ _ r]
      exact zero_mem _
  · by_cases r : ∃ i, ι i = j
    · obtain ⟨i, rfl⟩ := r
      rw [ι.injective.extend_apply]
      exact b i be k
    · rw [Function.extend_apply' _ _ _ r]
      exact zero_mem _
  -- The new products add nothing to the sum.
  · have e : ∑ j, Function.extend ι P 0 j al k * Function.extend ι Q 0 j be k = ∑ j, P j al k * Q j be k := by
      rw [← sum_subset (subset_univ (univ.map ι)) fun j _ hj => by
        rw [Function.extend_apply' _ _ _ fun ⟨i, e⟩ => hj (mem_map.2 ⟨i, mem_univ i, e⟩)]
        exact zero_mul _, sum_map]
      exact sum_congr rfl fun i _ => by rw [ι.injective.extend_apply, ι.injective.extend_apply]
    rw [e]
    exact c al be k

end

/-- The W columns that the tree gives a segment are enough for splitting 2^(t(c + 1 + u)) products on it, where c counts
the coordinates of an earlier segment. -/
theorem pd_num {g i h t c c' u R M W : ℕ} (hg : 2 ≤ g) (hi : i ≤ 2) (h6 : 6 ≤ h) (ht : t + 2 ≤ g ^ g)
    (hc : c + 1 + u ≤ M) (hc' : c' ≤ M) (hW : 4 * g ^ ((g + 1) * h + 2) * M ≤ W) (hR : R ≤ t * (c + 1 + u) + c') :
    4 * g ^ ((g + 1) * i + 2) * R ≤ W := by
  refine le_trans ?_ hW
  have a1 : t * (c + 1 + u) ≤ t * M := Nat.mul_le_mul_left _ hc
  have a2 : (t + 2) * M ≤ g ^ g * M := Nat.mul_le_mul_right _ ht
  rw [add_mul] at a2
  have b1 : (g + 1) * 6 ≤ (g + 1) * h := Nat.mul_le_mul_left _ h6
  have b2 : (g + 1) * i ≤ (g + 1) * 2 := Nat.mul_le_mul_left _ hi
  have a3 : g ^ ((g + 1) * i + 2) * g ^ g ≤ g ^ ((g + 1) * h + 2) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  calc _ ≤ 4 * g ^ ((g + 1) * i + 2) * (g ^ g * M) := Nat.mul_le_mul_left _ (by omega)
    _ = 4 * (g ^ ((g + 1) * i + 2) * g ^ g) * M := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a3)

/-- Separate products of a node for the players' part, for the referee's part and, just one, for the errors. -/
def pdEmb {g h : ℕ} (hg : 2 ≤ g) (h6 : 6 ≤ h) :
    (Keys.Node.Index g 2 ⊕ Keys.Node.Index g 1) ⊕ Unit ↪ Keys.Node.Index g h where
  toFun := Sum.elim (LocalGenerators.combineIndices h6) fun _ => (⟨3, by omega⟩, ⟨∅, by simpa using hg⟩)
  inj' := by
    have lt (j) : (LocalGenerators.combineIndices (g := g) h6 j).1.1 < 3 := by
      rcases j with j | j
      · have := j.1.2; show j.1.1 < 3; omega
      · show 2 < 3; omega
    rintro (j | j) (j' | j') e
    · exact congrArg _ (LocalGenerators.combineIndices_injective h6 e)
    · exact absurd (congrArg (fun p : Keys.Node.Index g h => p.1.1) e) (lt j).ne
    · exact absurd (congrArg (fun p : Keys.Node.Index g h => p.1.1) e).symm (lt j').ne
    · rfl

/-- An array with few ones on each subcube splits with a single product. -/
theorem pdSplits_of_few_ones (er : SparseErrorsSplit) {n lam La a t K : ℕ} {A B : Type} [Fintype A] [Fintype B]
    {Y G D₀ : Finset (Fin n)} (S : Unit → Finset (Fin n)) (col : Fin n → Fin K) (dj : Disjoint Y G)
    (hAB : Fintype.card A * Fintype.card B ≤ 2 ^ a) (hK : 16 * (La + a + #Y + t + 3) ≤ K)
    (T : A → B → V lam → Table (Fin n)) (few : ∀ al be k, FewOnesPerSubcube G (2 ^ La) (T al be k)) :
    pdSplits Y D₀ S (Keys.Node.thin D₀ (fun _ : Unit => G) (fun _ => col) t) T := by
  choose P Q a b c using fun k => er (Fin n) A B La a t K Y G D₀ (S ()) col dj hAB hK (fun al be => T al be k)
    fun al be o => few al be k o _ fun x hx => by simpa only [mem_filter, mem_univ, true_and] using hx
  refine ⟨fun _ al k => P k al, fun _ be k => Q k be, fun _ al k => a k al, fun _ be k => b k be, fun al be k => ?_⟩
  rw [Fintype.sum_unique]
  exact c k al be

end NoisyParity
