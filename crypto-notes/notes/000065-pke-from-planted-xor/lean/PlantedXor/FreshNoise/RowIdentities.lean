import PlantedXor.FreshNoise.Encoding
import PlantedXor.Noise

/-!
# Changing the sizes of a noisy sum (Lemma 16.1, Step 2)

From an array with a noisy sum of its rows we can make one with more noise, with more rows and summands, or with fewer
and smaller matrices. Each of these operations keeps a uniform string uniform.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset Function

variable {n n' J J' m m' t r k : ℕ}

/-- Adds a sample of `χ` to the last component. -/
def addNoise {A V : Type} [Add V] (χ : Law V) (x : A × V) : Law (A × V) := χ.map fun E => (x.1, x.2 + E)

theorem unif_bind_addNoise {A V : Type} [Finite A] [Nonempty A] [AddCommGroup V] [Finite V] (χ : Law V) :
    (unif (A × V)).bind (addNoise χ) = unif _ :=
  (Law.bind_comm (unif (A × V)) χ _).trans <|
    (Law.bind_congr _ fun E => law_pair_unif (law_id (Ω := A)) fun _ => law_add_right E).trans (Law.bind_const _ _)

theorem noisyRows_eq_addNoise :
    noisyRows n J m t r = (plantedSum (Fin m → Square n) J t).bind (addNoise (noiseFamily n m r)) := by
  simp only [noisyRows_eq, noisySum_eq]
  rfl

/-- With uniform rows, the `t + 1` samples of noise merge into one. -/
theorem withNoisySum_unif (le : t ≤ J) :
    (withNoisySum (M := J) (noiseFamily n m r) t fun _ _ => unif _) = noisyRows n J m t (t * r + r) := by
  refine Law.ext' fun φ => ?_
  simp only [withNoisySum, noisyRows_eq_addNoise, plantedSum, addNoise, noiseFamily_add, Law.ex_bind, Law.ex_map]
  refine (Law.ex_comm _ _ _).trans (Eq.trans (Law.ex_congr_support _ fun z mem => ?_) (Law.ex_comm _ _ _))
  have weight : #{i | z i = 1} = t := by simpa [hammingNorm, ← F2.ne_one_iff] using (mem_support_fixedWeight le).1 mem
  have sum : noiseFamily n m (t * r) = ((noiseFamily n m r).iid (Fin J)).map fun E => codeword E z := by
    rw [← weight, ← noiseFamily_sum]
    exact Law.map_congr _ fun E => (F2.sum_smul_eq _ z E).symm
  simp only [sum, Law.ex_map]
  simp only [Law.ex_comm (noiseFamily n m r)]
  exact Law.ex_comm _ _ _

theorem noisyRows_bind_addNoise :
    (noisyRows n J m t r).bind (addNoise (noiseFamily n m k)) = noisyRows n J m t (r + k) := by
  refine Law.ext' fun φ => ?_
  simp only [noisyRows_eq_addNoise, addNoise, noiseFamily_add, Law.ex_bind, Law.ex_map, add_assoc]

theorem noisyRows_bind_enlarge (le : t ≤ J) (room : J + k ≤ J') :
    (noisyRows n J m t r).bind (enlarge J' k) = noisyRows n J' m (t + k) r := by
  rw [noisyRows_eq_addNoise, noisyRows_eq_addNoise, ← plantedSum_bind_enlarge le room]
  refine Law.ext' fun φ => ?_
  simp only [addNoise, enlarge, enlargeWith, Law.ex_bind, Law.ex_map, ex_law]
  simp only [Law.ex_comm (noiseFamily n m r), add_right_comm]

/-- Some members of a family, cut down to some rows and columns. -/
def cutDown (φ : Fin n' → Fin n) (ψ : Fin m' → Fin m) (U : Fin m → Square n) : Fin m' → Square n' :=
  fun j => (U (ψ j)).submatrix φ φ

variable {φ : Fin n' → Fin n} {ψ : Fin m' → Fin m} (hφ : Injective φ) (hψ : Injective ψ)
include hφ hψ

theorem law_cutDown : law (cutDown φ ψ) = unif _ :=
  (law_comp (law_restrict (Ω := Square n) hψ) fun U j => (U j).submatrix φ φ).trans
    (law_pi_unif fun _ => _root_.law_submatrix (Ω := F2) hφ hφ)

theorem unif_map_cutDown : ((unif ((Fin J → Fin m → Square n) × (Fin m → Square n))).map
    fun x => (fun i => cutDown φ ψ (x.1 i), cutDown φ ψ x.2)) = unif _ :=
  law_pair_unif (law_pi_unif fun _ : Fin J => law_cutDown hφ hψ) fun _ => law_cutDown hφ hψ

theorem noisyRows_map_cutDown :
    ((noisyRows n J m t r).map fun x => (fun i => cutDown φ ψ (x.1 i), cutDown φ ψ x.2)) = noisyRows n' J m' t r := by
  refine Law.ext' fun f => ?_
  simp only [noisyRows_eq_addNoise, plantedSum, addNoise, Law.ex_bind, Law.ex_map]
  rw [← noiseFamily_submatrix hφ hψ, ← law_pi_unif fun _ : Fin J => law_cutDown hφ hψ]
  simp only [Law.ex_map, ex_law]
  refine Law.ex_congr _ fun T => Law.ex_congr _ fun z => Law.ex_congr _ fun E => congrArg f (Prod.ext rfl ?_)
  ext j x y
  simp [cutDown, Finset.sum_apply, Matrix.sum_apply]

end PlantedXor
