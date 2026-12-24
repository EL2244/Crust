import PlantedXor.Variants.Basic
import Shared.Cryptography.Noise.FixedWeight
import Shared.Probability.Birthday

/-!
# Independent indices (Lemma 9.3(d))

Draw `k` groups of `t` independent indices. Very probably some group has no repetition, and the sum of its strings then
hides all the others. The rest of the proof does not use this lemma.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Matrix Function

/-- The problem `𝒟ⁱⁿᵈ`: a uniform table, and the XOR of its strings at `n` independent uniform positions. -/
def plantedIndependent (L M n : ℕ) [NeZero M] : Law (Instance L M) :=
  (unif (Fin n → Fin M)).bind fun π => law fun H : Matrix (Fin L) (Fin M) F2 => (H, fun i => ∑ l, H i (π l))

namespace Variants
variable {L M n t : ℕ}

/-- Adds the strings at the positions `π` to the sum. -/
def addStrings (π : Fin n → Fin M) (x : Instance L M) : Instance L M := (x.1, fun i => x.2 i + ∑ l, x.1 i (π l))

theorem hasCirc_addStrings : ∀ {n : ℕ} (π : Fin n → Fin M), HasCirc (addStrings (L := L) π) (n * L)
  | 0, π => IsProj.id.hasCirc.congr fun x => by simp [addStrings]
  | n + 1, π => by
    have first : HasCirc (fun x : Instance L M => (x.1, x.2 + fun i => x.1 i (π 0))) (0 + (0 + 0 + len (Str L))) :=
      .prodMk (IsProj.hasCirc (by fun_prop)) (.add (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop)))
    refine (((hasCirc_addStrings fun l => π l.succ).comp first).mono (by simp [add_mul, add_comm])).congr fun x => ?_
    simp only [addStrings, Fin.sum_univ_succ, Pi.add_apply, add_assoc]

theorem pseudorandom_addStrings {μ : Law (Instance L M)} {S T : ℕ} {ε : ℝ} (h : Pseudorandom μ T ε) (size : S + n * L ≤ T)
    (ρ : Law (Fin n → Fin M)) : Pseudorandom (ρ.bind fun π => μ.map (addStrings π)) S ε := by
  have uniform (π : Fin n → Fin M) : (unif (Instance L M)).map (addStrings π) = unif _ :=
    law_bijective (Involutive.bijective fun x => Prod.ext rfl (funext fun i => add_add_cancel_right _ _))
  have added := Indist.bind ρ fun π => Indist.map h (hasCirc_addStrings π) size
  rwa [funext uniform, Law.bind_const] at added

/-- Distinct independent indices form a uniform set. -/
theorem planted_of_distinct [NeZero M] (le : t ≤ M) : planted L M t =
    ((unif (Fin t → Fin M)).cond Injective).bind fun π =>
      law fun H : Matrix (Fin L) (Fin M) F2 => (H, fun i => ∑ l, H i (π l)) := by
  let first := Finset.univ.map (Fin.castLEEmb le)
  let z : Str M := fun j => if j ∈ first then 1 else 0
  have weight : hammingNorm z = t := by
    have size : first.card = t := by simp [first]
    simp [hammingNorm, z, size]
  have set : fixedWeight M t = law fun σ : Equiv.Perm (Fin M) => z ∘ ⇑σ⁻¹ :=
    ((law_comp law_inv fun σ : Equiv.Perm (Fin M) => z ∘ σ).trans (weight ▸ law_perm_eq_fixedWeight z)).symm
  rw [planted_eq, set, ← law_perm_comp (Fin.castLE_injective le), law_bind, law_bind]
  refine Law.bind_congr _ fun σ => law_congr fun H => Prod.ext rfl (funext fun i => ?_)
  calc ∑ j, H i j * z (σ.symm j) = ∑ j ∈ first, H i (σ j) := by rw [← Equiv.sum_comp σ]; simp [z]
    _ = ∑ l, H i (σ (Fin.castLE le l)) := Finset.sum_map ..

/-- One more group of indices. -/
theorem plantedIndependent_add [NeZero M] :
    plantedIndependent L M (n + t) = (unif (Fin t → Fin M)).bind fun π => (plantedIndependent L M n).map (addStrings π) := by
  have append : Bijective fun p : (Fin t → Fin M) × (Fin n → Fin M) => Fin.append p.2 p.1 :=
    (Fin.appendEquiv n t).bijective.comp Prod.swap_bijective
  rw [plantedIndependent, ← law_bijective append, law_bind, ← unif_prod_unif, Law.prod_bind]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rfl

end Variants

open Variants in
/-- **Lemma 9.3(d).** -/
theorem DecisionHard.independent {L M t T : ℕ} {ε : ℝ} [NeZero M] (h : DecisionHard L M t T ε) (le : t ≤ M) :
    ∀ k S : ℕ, S + k * t * L ≤ T → Pseudorandom (plantedIndependent L M (k * t)) S (ε + ((t : ℝ) ^ 2 / M) ^ k)
  | 0, _, _ => ((close_one _ _).mono (by rw [pow_zero]; exact le_add_of_nonneg_left (Indist.nonneg h))).indist
  | k + 1, S, size => by
    rw [Nat.add_one_mul] at size ⊢
    rw [Nat.add_mul] at size
    let last := unif (Fin t → Fin M)
    -- If the last group has no repetition, it hides the others. Otherwise we rely on the others.
    have distinct : Pseudorandom ((last.cond Injective).bind fun π =>
        (plantedIndependent L M (k * t)).map (addStrings π)) S ε := by
      have hidden := pseudorandom_addStrings (S := S) h (by omega) (unif (Fin (k * t) → Fin M))
      simp only [planted_of_distinct le, plantedIndependent, Law.bind_map, law_map, addStrings] at hidden ⊢
      rw [Law.bind_comm]
      simpa only [add_comm (G := F2)] using hidden
    have repeated := pseudorandom_addStrings (S := S) (h.independent le k (S + t * L) (by omega)) le_rfl
      (last.cond fun π => ¬Injective π)
    have rare : (last.pr fun π => ¬Injective π) ≤ (t : ℝ) ^ 2 / M := pr_not_injective.trans (by simp)
    intro D small
    have first := abs_le.1 (distinct D small)
    have second := abs_le.1 (repeated D small)
    have total := last.pr_not Injective
    have p := last.pr_nonneg Injective
    have p' := last.pr_nonneg fun π => ¬Injective π
    have rare := mul_le_mul_of_nonneg_left rare (by positivity : (0 : ℝ) ≤ ((t : ℝ) ^ 2 / M) ^ k)
    rw [Law.pr_bind] at first second
    rw [plantedIndependent_add, Law.pr_bind, last.ex_eq_cond_add_cond Injective, pow_succ _ k, abs_le]
    rw [total] at p' rare
    constructor
    · linarith [mul_le_mul_of_nonneg_left first.1 p, mul_le_mul_of_nonneg_left second.1 p']
    · linarith [mul_le_mul_of_nonneg_left first.2 p, mul_le_mul_of_nonneg_left second.2 p']

end PlantedXor
