import Shared.Cryptography.Noise.FixedWeight
import VariableDensity.Reduction.Tables

/-!
# The exact length, weight and noise rate (Section 4.8)

The reduction appends uniform entries to each row, and adds some of them and a fresh noise bit to the label. Then it applies
one uniform permutation to the positions of all rows, which makes the secret uniform among the vectors of its weight.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Finset Matrix

variable {E : Type} {N h u S : ℕ} {ε η : ℝ} {χ : Law F2}

/-- A secret can be made longer and heavier. -/
theorem SomeSecretIsHard.append [Fintype E] (hard : SomeSecretIsHard E u χ S ε) (light : u ≤ h)
    (short : Fintype.card E + h ≤ N) :
    ∃ secrets : Law {v : Str N // hammingNorm v = h}, LooksRandom secrets (fun v a => a ⬝ᵥ v.1) χ S ε := by
  classical
  obtain ⟨secrets, hard⟩ := hard
  obtain ⟨e⟩ : Nonempty (E ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨extra, outside, count⟩ := exists_subset_card_eq (s := (univ.map e)ᶜ) (n := h - u)
    (by rw [card_compl, card_map, card_univ, Fintype.card_fin]; omega)
  have weight (T : {T : Finset E // #T = u}) :
      hammingNorm (Function.extend e ((T.1 : Set E).indicator 1) ((extra : Set (Fin N)).indicator 1) : Str N) = h := by
    rw [hammingNorm, card_filter]
    refine (sum_eq_sum_range_add e (fun i => by rw [e.injective.extend_apply])
      fun j outside => by rw [Function.extend_apply' _ _ _ outside]).trans ?_
    simp [inter_eq_right.2 outside, T.2, count, light]
  have longer := LooksRandom.more_terms (keys := secrets) (χ := χ) (S := S) (ε := ε) (fun v a : F2 => a * v)
    (fun T => (T.1 : Set E).indicator 1) (by simpa [Set.indicator_apply] using hard) e ((extra : Set (Fin N)).indicator 1)
  exact ⟨secrets.map fun T => ⟨_, weight T⟩, longer⟩

/-- If LPN is hard for any distribution of secrets of weight `h`, then it is hard for the uniform one. -/
theorem LooksRandom.shuffle {secrets : Law {v : Str N // hammingNorm v = h}}
    (hard : LooksRandom secrets (fun v a => a ⬝ᵥ v.1) χ S ε) : LooksRandom (fixedWeight N h) (fun v a => a ⬝ᵥ v) χ S ε := by
  have uniform : fixedWeight N h = secrets.bind fun v => law fun π : Equiv.Perm (Fin N) => v.1 ∘ π :=
    (secrets.bind_const _).symm.trans (secrets.bind_congr fun v => by rw [law_perm_eq_fixedWeight, v.2])
  rw [uniform]
  refine .average (unif _) _ fun π =>
    hard.rewire (.pure ()) (fun _ a i => a (π i)) (fun _ => 0) (fun _ => by fun_prop) fun v => ?_
  conv_rhs => rw [sample, ← law_restrict (Ω := F2) π.injective]
  have same (a : Str N) : (fun i => a (π i)) ⬝ᵥ (v.1 ∘ π) = a ⬝ᵥ v.1 := comp_equiv_dotProduct_comp_equiv a v.1 π
  simp only [sample, Law.pure_bind, Law.bind_map, Law.map_map, law_bind, add_zero, same]

/-- Independent samples form a matrix and a vector of labels. -/
theorem LooksRandom.decisionHard (hard : LooksRandom (fixedWeight N h) (fun v a => a ⬝ᵥ v) (bernoulliBit η) S ε) :
    (sparseSecretLPN N h η S).DecisionHard S ε := by
  let arrange (z : Fin S → Str N × F2) : Matrix (Fin S) (Fin N) F2 × Str S := (.of fun i => (z i).1, fun i => (z i).2)
  have wires : IsProj arrange := by fun_prop
  refine (congrArg₂ (Indist S ε) ?_ ?_).mp ((hard (Fin S) (by simp)).map_proj wires)
  · simp only [sample_iid]
    exact (fixedWeight N h).bind_comm (unif (Matrix (Fin S) (Fin N) F2)) fun v A =>
      (bernoulliBits (Fin S) η).map fun e => (A, A *ᵥ v + e)
  · rw [← unif_fun]
    exact (law_bijective (e := arrange) (Equiv.arrowProdEquivProdArrow ..).bijective).trans unif_prod_unif.symm

/-- **From some hard secret to `LPN(N, h, η)`,** for every larger length, weight and noise rate. -/
theorem SomeSecretIsHard.lpn [Fintype E] (hard : SomeSecretIsHard E u χ S ε) (light : u ≤ h) (short : Fintype.card E + h ≤ N)
    (low : χ.mass 1 ≤ η) (half : η ≤ 1 / 2) : (sparseSecretLPN N h η S).DecisionHard S ε :=
  let ⟨_, hard⟩ := hard.append light short
  (hard.shuffle.more_noise low half).decisionHard

end VariableDensity
