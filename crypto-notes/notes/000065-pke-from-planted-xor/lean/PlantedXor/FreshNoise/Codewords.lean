import Shared.Complexity.Math.F2
import Shared.Probability.Uniform

/-! # Codewords, with and without noise -/

noncomputable section
namespace PlantedXor
open Complexity

variable {K K' J V : Type} [Fintype K] [Fintype K'] [AddCommGroup V] [Module F2 V]

/-- The paper's map `𝓛`, which takes a vector `s` to the combination of the generators `L` with these coefficients. -/
def codeword (L : K → V) : (K → F2) →ₗ[F2] V := Fintype.linearCombination F2 L

theorem codeword_apply (L : K → V) (s : K → F2) : codeword L s = ∑ k, s k • L k := rfl

theorem add_codeword (L L' : K → V) (s : K → F2) : codeword (L + L') s = codeword L s + codeword L' s :=
  (Fintype.bilinearCombination F2 F2).map_add₂ L L' s

theorem codeword_codeword [Fintype J] (L : K → V) (H : J → K → F2) (z : J → F2) :
    codeword L (codeword H z) = codeword (fun j => codeword L (H j)) z := by
  simp only [codeword_apply _ z, map_sum, map_smul]

theorem codeword_sumElim (L : K → V) (L' : K' → V) (s : K ⊕ K' → F2) :
    codeword (Sum.elim L L') s = codeword L (fun k => s (.inl k)) + codeword L' fun k => s (.inr k) :=
  Fintype.sum_sum_type _

/-- The generators `L`, and a uniform codeword plus `v`. -/
def addCodeword (L : K → V) (v : V) : Law ((K → V) × V) := law fun s : K → F2 => (L, codeword L s + v)

/-- A uniform codeword absorbs any other. -/
theorem addCodeword_absorbs (L : K → V) (s : K → F2) (v : V) : addCodeword L (codeword L s + v) = addCodeword L v :=
  (law_congr fun s' => by rw [map_add, add_assoc]).trans (law_comp (law_add_right s) fun s => (L, codeword L s + v))

theorem unif_bind_addCodeword [Finite V] (L : K → V) : (unif V).bind (addCodeword L) = law fun v : V => (L, v) :=
  (Law.bind_comm (unif V) (unif (K → F2)) _).trans <|
    (Law.bind_congr _ fun s => law_comp (law_add_left (codeword L s)) fun v => (L, v)).trans (Law.bind_const _ _)

/-- A uniform codeword plus noise that is drawn from `χ`. -/
def noisyCodeword (χ : Law V) (L : K → V) : Law V := χ.bind fun E => law fun s : K → F2 => codeword L s + E

theorem iid_noisyCodeword [Finite J] (χ : Law V) (L : K → V) :
    (noisyCodeword χ L).iid J = (χ.iid J).bind fun E => law fun (H : J → K → F2) j => codeword L (H j) + E j :=
  (Law.pi_bind _ _).trans (Law.bind_congr _ fun E => (law_pi_eq_pi fun j (s : K → F2) => codeword L s + E j).symm)

/-- The code with one more uniform generator for each element of `K'`. -/
def appendUniform [Finite V] (K' : Type) [Finite K'] (𝓛 : Law (K → V)) : Law (K ⊕ K' → V) :=
  𝓛.bind fun L => law fun (L' : K' → V) k => Sum.elim L L' k

end PlantedXor
