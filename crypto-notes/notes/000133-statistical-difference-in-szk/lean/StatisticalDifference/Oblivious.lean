import StatisticalDifference.Constant
import StatisticalDifference.Idea.Example

/-!
# An oblivious reduction (Section 2.5)

The two sides of Lemma 3.3 only choose bits, and pass on samples. This does not contradict the bound of Holenstein and Renner,
because it is their entropies, and not their distance, that carry the answer.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Finset

/-- Copies of the experiments `Z_λ`, side by side with `u` fair coins, form an oblivious transformation. -/
theorem exists_oblivious {t : ℕ} (l : Fin t → NoiseLevel) (u : ℕ) :
    ∃ X : Oblivious t, ∀ (S : Type) (P : F2 → Law S), (X.output P).entropy = u + ∑ i, (noisySample P (l i).val).entropy := by
  -- Toss the `u` coins, and for each sample draw the secret bit and the noise. Fair coins suffice, since the levels are dyadic.
  obtain ⟨r, g, -, -, draws⟩ :
      PSample enc fun _ : Unit => (unif (Str u)).prod (.pi fun i => (unif F2).prod (biasedBit (l i).val)) := by
    ptime [NoiseLevel.psample_biasedBit]
  let choose (c : Str u × (Fin t → F2 × F2)) := (fun i => (c.2 i).1, Fin.append c.1 fun i => (c.2 i).1 + (c.2 i).2)
  refine ⟨⟨r (), u + t, fun coins => choose (g () coins)⟩, fun S P => ?_⟩
  let arrange (z : Str u × (Fin t → F2 × S)) := (Fin.append z.1 fun i => (z.2 i).1, fun i => (z.2 i).2)
  have injective : Function.Injective arrange := Function.LeftInverse.injective
    (g := fun y => (fun i => y.1 (Fin.castAdd t i), fun i => (y.1 (Fin.natAdd u i), y.2 i))) fun z => by simp [arrange]
  have choicesFirst (ρ : ℝ) : noisySample P ρ = ((unif F2).prod (biasedBit ρ)).bind fun c => (P c.1).map (c.1 + c.2, ·) :=
    Law.bind_congr (unif F2) fun b => Law.bind_comm (P b) (biasedBit ρ) fun y flip => .pure (b + flip, y)
  have coins : (unif (Str u)).entropy = u := by simp [unif_fun, Law.entropy_iid, entropy_unif_F2]
  rw [← coins, ← Law.entropy_pi, ← Law.entropy_prod, ← Law.entropy_map_of_injective _ injective]
  simp only [Oblivious.output, show law (fun coins => choose (g () coins)) = _ from congrArg (Law.map · choose) (draws ()).symm,
    choicesFirst, Law.pi_bind, Law.pi_map]
  rfl

/-- A combination is an oblivious reduction, with one sample for each unit of its weights. -/
theorem Combination.Separates.hasObliviousReduction {c : Combination} {α β : ℝ} (h : c.Separates α β) :
    HasObliviousReduction α β (∑ j, (c.weight j).natAbs) := by
  obtain ⟨term⟩ : Nonempty (Fin (∑ j, (c.weight j).natAbs) ≃ Σ j, Fin (c.weight j).natAbs) := ⟨Fintype.equivOfCardEq (by simp)⟩
  have count (f : Fin c.size → ℝ) : ∑ i, f (term i).1 = ∑ j, |(c.weight j : ℝ)| * f j :=
    (term.sum_comp fun i => f i.1).trans (by simp [Fintype.sum_sigma, Nat.cast_natAbs])
  let first (j : Fin c.size) : NoiseLevel := if 0 ≤ (c.weight j : ℝ) then .zero else c.level j
  let second (j : Fin c.size) : NoiseLevel := if 0 ≤ (c.weight j : ℝ) then c.level j else .zero
  obtain ⟨X, hX⟩ := exists_oblivious (fun i => first (term i).1) c.constant.toNat
  obtain ⟨Y, hY⟩ := exists_oblivious (fun i => second (term i).1) (-c.constant).toNat
  refine ⟨X, Y, fun S P => ?_⟩
  suffices value : (X.output P).entropy - (Y.output P).entropy = c.value P from value ▸ h S P
  rw [hX, hY, count fun j => (noisySample P (first j).val).entropy, count fun j => (noisySample P (second j).val).entropy,
    add_sub_add_comm, ← sum_sub_distrib, ← Int.cast_natCast (-c.constant).toNat, ← Int.cast_natCast c.constant.toNat,
    ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  simp only [first, second, information_eq_sub P (NoiseLevel.abs_val_le _)]
  split_ifs with sign
  · rw [abs_of_nonneg sign, NoiseLevel.val_zero, mul_sub]
  · rw [abs_of_neg (not_le.1 sign), NoiseLevel.val_zero]
    ring

theorem oblivious_reduction : ObliviousReduction := fun _ _ gap =>
  let ⟨_, separates⟩ := exists_separating_combination gap
  ⟨_, separates.hasObliviousReduction⟩

/-- The combination is `30 (35 I_{1/2} - 4 I_1) - 34`. -/
theorem about_a_thousand_samples : AboutAThousandSamples := by
  let c : Combination := ⟨-34, 2, ![1050, -120], ![⟨1, 1, by decide⟩, ⟨1, 0, by decide⟩]⟩
  refine Combination.Separates.hasObliviousReduction (c := c) fun S P => ?_
  have value : c.value P = -34 + (1050 * information P (1 / 2) + -120 * information P 1) := by
    simp [c, Combination.value, NoiseLevel.val, Fin.sum_univ_two]
  exact ⟨fun far => by linarith [(two_informations S P).1 far], fun near => by linarith [(two_informations S P).2 near]⟩

end StatisticalDifference
