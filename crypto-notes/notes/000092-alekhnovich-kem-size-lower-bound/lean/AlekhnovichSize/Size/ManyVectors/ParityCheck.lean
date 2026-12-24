import AlekhnovichSize.Background.Circuits
import AlekhnovichSize.Size.Recipient.Independence

/-!
# Sparse parity checks of a code of small dimension

Give each of `t` ones two positions, and a bit that decides which of the two it takes. The resulting vectors form a *flat*, an
affine space of dimension `t` in which every point has weight `t`. To be a parity check of a code of dimension `d` is a system
of `d` affine equations in the `t` bits. If `d` is well below `t` then it almost always has a solution, which Gaussian
elimination finds.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Cryptography.Noise Matrix

/-- An affine subspace of `F₂ⁿ`, given by a point and `t` independent directions. -/
structure Flat (n t : ℕ) where
  base : Str n
  directions : Fin t → Str n
  independent : LinearIndependent F2 directions

namespace Flat
variable {n t d : ℕ} (F : Flat n t)

/-- The point with the coordinates `s`. -/
def point (s : Str t) : Str n := F.base + s ᵥ* of F.directions

/-- A uniform point of a random flat. -/
def sample (κ : Law (Flat n t)) : Law (Str n) := κ.bind fun F => law F.point

/-- A uniform vector of weight `t` is a uniform point of a random flat: choose `t` disjoint pairs, and then one position in
each. -/
theorem exists_sample_eq_fixedWeight (light : 2 * t ≤ n) : ∃ κ : Law (Flat n t), sample κ = fixedWeight n t := by
  obtain ⟨r, rfl⟩ : ∃ r, n = t + t + r := ⟨n - 2 * t, by omega⟩
  let place (a b : Str t) : Str (t + t + r) := Fin.append (Fin.append a b) 0
  let pairs (i : Fin t) := place (Pi.single i 1) (Pi.single i 1)
  have combination (s : Str t) (ν) : ∑ i, s i * pairs i ν = place s s ν := by
    refine Fin.addCases (Fin.addCases (fun ν => ?_) fun ν => ?_) (fun ν => ?_) ν <;>
      simp only [pairs, place, Fin.append_left, Fin.append_right] <;> simp [Pi.single_apply]
  have weight (s : Str t) : hammingNorm (place 1 0 + place s s) = t := by
    have one (b : F2) : ((if 1 + b = 0 then 0 else 1) + if b = 0 then 0 else 1) = 1 := by revert b; decide
    simp only [hammingNorm_eq_sum, Fin.sum_univ_add, place, Pi.add_apply, Fin.append_left, Fin.append_right]
    simp [← Finset.sum_add_distrib, one]
  let moved (σ : Equiv.Perm (Fin (t + t + r))) : Flat (t + t + r) t := ⟨place 1 0 ∘ σ, fun i => pairs i ∘ σ,
    Fintype.linearIndependent_iff.2 fun s zero i => by
      simpa [combination, place] using congrFun zero (σ.symm (Fin.castAdd r (Fin.castAdd t i)))⟩
  have points (σ s) : (moved σ).point s = (place 1 0 + place s s) ∘ σ :=
    funext fun ν => congrArg (place 1 0 (σ ν) + ·) (combination s (σ ν))
  refine ⟨law moved, (Law.bind_comm (unif _) (unif _) fun σ s => .pure ((moved σ).point s)).trans ?_⟩
  simp only [points, Law.bind_pure_comp, unif_map, law_perm_eq_fixedWeight, weight, Law.bind_const]

/-- So is a uniform vector. -/
theorem exists_sample_eq_unif (F : Flat n t) : ∃ κ : Law (Flat n t), sample κ = unif (Str n) := by
  refine ⟨law fun x => { F with base := x },
    (Law.bind_comm (unif _) (unif _) fun x s => .pure (x + s ᵥ* of F.directions)).trans ?_⟩
  simp only [Law.bind_pure_comp, unif_map, law_add_right, Law.bind_const]

/-- Start from the point `s`, and move within the flat to a parity check of the code that the columns of `G` generate. -/
def check (s : Str t) (G : Matrix (Fin n) (Fin d) F2) : Str n :=
  F.point (s + F.point s ᵥ* G ᵥ* generalizedInverse (of F.directions * G))

theorem hasCirc_check (ht : t ≤ n) (hd : d ≤ n) (s : Str t) :
    HasCirc (fun G : Matrix (Fin n) (Fin d) F2 => F.check s G) (40 * (n ^ 5 + 0)) := by
  unfold check
  generalize F.point s = x
  unfold point
  circuit

/-- For a random code, the system almost always has a solution. -/
theorem pr_check_fails_le (s : Str t) :
    ((unif (Matrix (Fin n) (Fin d) F2)).pr fun G => F.check s G ᵥ* G ≠ 0) ≤ 2 ^ d / 2 ^ t := by
  have rank := (pr_unif_comp (law_mul_of_independent F.independent d) _).trans_le pr_dependent_columns
  simp only [ZMod.card, Fintype.card_fin, Nat.cast_ofNat] at rank
  refine rank.trans' (Law.pr_mono _ fun G fails full => fails ?_)
  have solves : generalizedInverse (of F.directions * G) * (of F.directions * G) = 1 := by
    ext i j
    simpa [mulVec_mulVec, Matrix.one_apply, Pi.single_apply] using
      congrFun ((mulVec_mulVec ..).symm.trans (generalizedInverse_mulVec full (Pi.single j 1))) i
  have move (u) : F.point (s + u) ᵥ* G = F.point s ᵥ* G + u ᵥ* (of F.directions * G) := by
    simp only [point, add_vecMul, vecMul_vecMul, add_assoc]
  rw [check, move, vecMul_vecMul, solves, vecMul_one, F2.module_add_self]

/-- The parity check is drawn from a fraction `2^(-d)` of the flat, so no event becomes more than `2^d` times as likely. -/
theorem pr_check_le (G : Matrix (Fin n) (Fin d) F2) (E : Str n → Prop) :
    ((unif (Str t)).pr fun s => E (F.check s G)) ≤ 2 ^ d * (law F.point).pr E :=
  calc _ ≤ (unif (Str t)).pr fun s => ∃ u : Str d, E (F.point (s + u ᵥ* generalizedInverse (of F.directions * G))) :=
        Law.pr_mono _ fun _ h => ⟨_, h⟩
    _ ≤ Fintype.card (Str d) * (law F.point).pr E :=
        Law.pr_exists_le_card_mul_const _ fun _ => (pr_unif_comp (law_add_right _) fun s => E (F.point s)).le
    _ = _ := by rw [card_str, Nat.cast_pow, Nat.cast_ofNat]

end Flat
end AlekhnovichSize
