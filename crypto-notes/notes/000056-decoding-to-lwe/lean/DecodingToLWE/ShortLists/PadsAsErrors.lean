import DecodingToLWE.ShortLists.Selectors

/-! # Pads as errors (Lemma 10.6, first half)

Lemma 7.8 turns a subset sum with few rows into one with many rows and errors. It needs errors φ and a narrow matrix Θ such that
φ + Θ g is pseudorandom. Let φ be a pad, read off from selectors, and let Θ consist of the leftovers of these selectors. Then Θ g
absorbs the difference between φ and the true pad, which is pseudorandom.

The type `I` indexes the old lists and `H` the summands of a pad, so there is one selector for each `i` and `h`. -/

noncomputable section
namespace DecodingToLWE.MoreRows
open Classical
local prefix:max "#" => Fintype.card
variable {G R u ρ V Λ I₀ J₀ H I : Type} [AddCommGroup G] [CommRing R] [Fintype ρ] [Fintype V] [Nonempty V] [Fintype Λ]
  [Fintype I₀] [Fintype H] [Fintype I] (bits : V ↪ (Λ → Bool))

/-- Given lists `Γ h` from `𝒢`, tell the sum of one random entry of each from a uniform vector. -/
def singlePad [Finite G] (𝒢 : Law (H → V → G)) := given 𝒢 fun Γ => (fun seed => ∑ h, Γ h (seed h)) <$> unif (H → V)

/-- The columns of Θ. -/
def allLeftovers (s : I → H → Selector R u ρ V Λ I₀ J₀) (k : I × H × Option (Λ × Bool × I₀ × ρ)) : u → R :=
  (s k.1 k.2.1).leftovers k.2.2

/-- The side information of Lemma 7.8: the matrices M of the selectors for the lists `Γ`, their maps sel, and Θ. -/
def sideInfo (s : I → H → Selector R u ρ V Λ I₀ J₀) (Γ : H → V → u → R) :=
  (fun i h => (s i h).matrix bits (Γ h), fun i h => (s i h).select bits, allLeftovers s)

variable (I) in
/-- The selectors are independent of each other and of the lists. -/
def sideLaw (𝒮 : Law (Selector R u ρ V Λ I₀ J₀)) (𝒢 : Law (H → V → u → R)) :=
  iid (iid 𝒮 H) I >>= fun s => sideInfo bits s <$> 𝒢

/-- **The error for the old list `i`** is the sum of the columns that its selectors select for a fresh seed. -/
def padError {C Block X : Type} [Fintype Block] (i : I) (side : (I → H → C → G) × (I → H → V → Block → C) × X) : Law G := do
  let seed ← unif (H → V)
  pure (∑ h, ∑ b, side.1 i h (side.2.1 i h (seed h) b))

/-- **φ + Θ g is pseudorandom,** even for someone who knows the selectors. -/
theorem padError_pseudorandom [Finite R] [Fintype u] [Fintype J₀] [Subroutines] {K a : ℕ} [Arith (gates (K ^ 4)) R]
    (𝒮 : Law (Selector R u ρ V Λ I₀ J₀)) {𝒢 : Law (H → V → u → R)} (pad : ProgramHard (singlePad 𝒢).adv (K ^ (a + 100))) (i : I)
    (two : 2 ≤ K) (hu : #u ≤ K) (hρ : #ρ ≤ K) (hV : #V ≤ K) (hΛ : #Λ ≤ K) (hI₀ : #I₀ ≤ K) (hJ₀ : #J₀ ≤ K) (hH : #H ≤ K)
    (hI : #I ≤ K) : ProgramHard (noisyCodeword (sideLaw I bits 𝒮 𝒢) (combine R ·.2.2) (padError i)).adv (K ^ a) := by
  refine (Alike.mixture (iid (iid 𝒮 H) I) fun s => (Alike.of_hard (a + 100) pad).bind
    (fun x => (combine R (allLeftovers s) ·) <$> unif _ >>= fun codeword => pure (sideInfo bits s x.1, x.2 + codeword))
    (by unfold sideInfo Selector.matrix assemble; wire; sized)).hard (fun f => ?real) fun f => ?uniform
  all_goals
    simp only [singlePad, given, noisyCodeword, sideLaw, padError, ex_bind, ex_map, ex_pure]
    refine ex_congr fun s => ex_congr fun Γ => ?_
  case uniform =>
    rw [ex_comm]
    exact (ex_congr fun _ => ex_unif_add _ fun y => f (sideInfo bits s Γ, y)).trans (ex_const _ _)
  case real =>
    refine ex_congr fun seed => ?_
    obtain ⟨g₀, difference⟩ : ∃ g₀, combine R (allLeftovers s) g₀ =
        ∑ h, (∑ b, (s i h).matrix bits (Γ h) ((s i h).select bits (seed h) b) - Γ h (seed h)) :=
      (Submodule.mem_span_range_iff_exists_fun R).1 <| Submodule.sum_mem _ fun h _ =>
        (s i h).sum_selected bits _ _ fun k => Submodule.subset_span ⟨(i, h, k), rfl⟩
    rw [← ex_add_unif g₀]
    refine ex_congr fun g => congrArg f (congrArg (Prod.mk _) ?_)
    rw [map_add, difference, Finset.sum_sub_distrib, ← add_assoc, add_sub_cancel]
    rfl

end DecodingToLWE.MoreRows
