import DecodingToLWE.Preliminaries.Problems

/-! # Pads (Sections 4 and 9.3)

A *pad* is a sum of a few public vectors, one from each of some lists, that looks uniform. Its *seed* is the choice of the
summands. The lists are indexed by `H` and their entries by `V`, so a seed is a map `H → V`. One seed has to serve many
entries of the garbled program, so it is used with several independent families of lists, indexed by `S`. -/

noncomputable section
namespace DecodingToLWE
open Classical

/-- Given public lists from `𝒢`, distinguish their pads for one seed from `𝒦`, each with noise from `ν`, from uniform values. -/
def pad {G S H V : Type} [AddCommGroup G] [Finite G] [Fintype S] [Fintype H] (𝒢 : Law (S × H × V → G)) (𝒦 : Law (H → V))
    (ν : Law G) := given 𝒢 fun γ => do
  let κ ← 𝒦
  let e ← iid ν S
  pure fun s => ∑ h, γ (s, h, κ h) + e s

/-- The lists of a pad modulo `2 ^ J`. Each digit `p` has lists indexed by `I`, which hold uniform binary vectors times
`2 ^ p`. -/
def padLists (J : ℕ) (S I V u : Type) [Finite S] [Finite I] [Finite V] [Finite u] :
    Law (S × (Fin J × I) × V → u → ZMod (2 ^ J)) :=
  (fun Γ a i => 2 ^ a.2.1.1.val * bit _ (Γ a i)) <$> unif (S × (Fin J × I) × V → u → ZMod 2)

/-- Noise modulo `2 ^ J` whose binary digits are independent samples of `β`, as in Definition 7.6. -/
def padNoise (J : ℕ) (u : Type) [Fintype u] (β : Law (ZMod 2)) : Law (u → ZMod (2 ^ J)) :=
  iid (total fun p : Fin J => (fun x => 2 ^ p.val * bit _ x) <$> β) u

end DecodingToLWE
