import OneHardCode.Garbling.Sharings
import OneHardCode.Garbling.Sealed
import OneHardCode.Degree.Lines

/-!
# A first sharing, on a structured list

Encode the list of a sparse pad by a smooth code. Each entry that the pad uses is then a sum along a random line, and share `ζ`
takes the `ζ`-th point of every line. One share is a set of uniform points, which says nothing about the pad.
-/

namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {V D : Type} [AddCommGroup V] [Module F2 V] [Finite V] [Fintype D] {noise : Set V} {t a c w : ℕ} {ε : ℝ}

/-- **Sharing along lines** (Lemma 15.7). The number of shares is only a power of the logarithm of the length of the list. -/
theorem sharing_of_lines (mask : SparseMask noise D w ε) (split : Splittable noise) (hD : card D < 2 ^ a) (hw : w ≤ 2 ^ c)
    (large : 2 ^ 7 ≤ a) (room : a ^ 4 + 4 ≤ 2 ^ t) : Nonempty (Sharing noise False t (2 * a) c (2 * ε)) := by
  obtain ⟨read, address⟩ := exists_addresses D hD
  obtain ⟨code, points, queries⟩ := exists_smoothCode (Fin a) large (card_fin a).le
  have : Nonempty code.Query := by
    by_contra! empty
    simpa using code.decodes 0 0 0
  -- Publish the encoded list. Whatever the directions `v`, the lines through the points `x` add up to the hidden value.
  have encoded : Hides ε fun (U : V) (Λ : code.Point → V) => ∃ x : Fin w → code.Point, ∀ v : Fin w → code.Point,
      U + ∑ ζ, ∑ i, Λ (x i + code.scale ζ (v i)) ∈ noise := by
    refine Hides.map mask id (fun Ξ point => ∑ y, code.weight y point • codeword Ξ ((read y).elim 0 unit))
      fun U Ξ ⟨e, sparse, small⟩ => ?_
    obtain ⟨x, describes⟩ := address w e
    refine ⟨fun i => code.place (x i), fun v => ?_⟩
    rw [← describes sparse, codeword_sum] at small
    simp only [Finset.sum_comm (s := (Finset.univ : Finset code.Query)), ← Finset.sum_smul, code.decodes]
    simpa using small
  obtain ⟨μ, correct, hidden⟩ := encoded.exists_pseudorandom
  choose! x correct using correct
  refine Sharing.of_noisy (S := code.Query) split (by omega)
    ⟨code.Point, Nat.le_of_dvd (Nat.two_pow_pos _) points, μ.map Prod.fst, False.elim⟩
    (μ.prod (unif (Fin w → code.Point))) (fun ω => ω.1.1) (fun ω => ω.1.2)
    (fun ω ζ => ∑ i, fun Λ : code.Point → V => Λ (x ω.1 i + code.scale ζ (ω.2 i)))
    (fun _ _ _ => (SumOf.sum_univ fun _ => short_entry _).mono (by simpa using hw))
    (fun ω h => by simpa only [Finset.sum_apply] using correct _ (Law.mem_support_prod.1 h).1 ω.2) fun ζ => ?_
  -- For uniform directions, the points of one share are uniform and independent of everything else.
  refine ⟨law fun u : Fin w → code.Point => ∑ i, fun Λ : code.Point → V => Λ (u i),
    (hidden.near.process (unif (Fin w → code.Point)) fun u z => (∑ i, fun Λ : code.Point → V => Λ (u i), z)).congr ?_ rfl⟩
  nest
  exact (Law.bind_comm _ μ _).trans (μ.bind_congr fun z =>
    (law_equiv (Equiv.piCongrRight fun i => (code.scale ζ).trans (Equiv.addLeft (x z i)))
      fun u : Fin w → code.Point => (∑ i, fun Λ : code.Point → V => Λ (u i), z)).symm)

end OneHardCode.Planting
