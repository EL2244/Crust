import NoisyXor.Parities.Challenge
import Shared.Cryptography.ExtraGates.NextBit
import Shared.Probability.Fourier.Bias

/-! # Sums of parity samples (Lemma 9.4)

If the true value of one more parity is hard to predict, then so is each output of a batch, given the others. Add up `t`
batches under independent keys. By the XOR lemma the correlation is raised to the power `t`, and once it is small against
the size of a batch, the sum looks uniform. This sum is itself a batch of parity samples, with `t` times as many blocks and
with more noise. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography

variable {G : GateSet} {H H' : Type} [Fintype H] [Fintype H'] {μ θ : ℝ} {u M t l s L : ℕ}

namespace Sums

/-- A predictor for the output of sample `i` is a predictor for one more parity: put the new tuple in the place of that
sample. -/
theorem next_output (nonneg : 0 ≤ μ) (rate : μ ≤ 1 / 2)
    (hard : ∀ C : Batch H u M × (H → Str u) → F2, HasCircWith G C (s + 1) → correlation μ C ≤ θ) :
    NextBitsUncorrelated G s θ (paritySamples H μ u M) (fun batch i => (batch i).1) fun batch i => (batch i).2 := by
  intro U i hi C hC
  let predict (p : Batch H u M × (H → Str u)) : F2 :=
    C (fun j => if j = i then p.2 else (p.1 j).1, shownBits U fun j => (p.1 j).2)
  have small : HasCircWith G predict s := hC.comp_proj (by unfold shownBits; fun_prop)
  have above := hard predict (small.mono s.le_succ)
  have below := hard _ (small.op (· + ·) ((IsProj.const (1 : F2)).with (s := 0)))
  have negated : correlation μ (fun p => predict p + 1) = -correlation μ predict := by
    simp only [correlation, add_right_comm _ (1 : F2), bitSign_add _ (1 : F2), bitSign_one, mul_neg_one, Law.ex_neg]
  have replaced (batch : Batch H u M) (p : (H → Str u) × F2) :
      C (fun j => (Function.update batch i p j).1, shownBits U fun j => (Function.update batch i p j).2) =
        predict (batch, p.1) := by
    refine congrArg C (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;>
      rcases eq_or_ne j i with rfl | ne <;> simp [shownBits, *]
  -- The noise of the sample only shrinks the correlation.
  have noisy : ((paritySamples H μ u M).ex fun batch =>
      bitSign (C (fun j => (batch j).1, shownBits U fun j => (batch j).2) + (batch i).2)) =
        correlation μ predict * (1 - 2 * μ) := by
    simp only [paritySamples, correlation, Law.ex_bind, ← Law.ex_mul_const]
    refine Law.ex_congr _ fun x => (Law.ex_pi_update _ i _).trans (Law.ex_congr _ fun batch => ?_)
    simp only [replaced, Function.update_self, paritySample, Law.ex_bind, Law.ex_map]
    refine Law.ex_congr _ fun a => ?_
    simp only [ex_bernoulliBit nonneg (by linarith), bitSign_add, bitSign_one, bitSign_zero]
    ring
  rw [noisy, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans (abs_le.2 ⟨by linarith, above⟩)

theorem tuples_uniform : ((paritySamples H μ u M).map fun batch i => (batch i).1) = unif _ := by
  have one (x : H → Str u → F2) : (paritySample μ x).map Prod.fst = unif _ := by simp [paritySample]
  have all (x : H → Str u → F2) : (((paritySample μ x).iid (Fin M)).map fun batch i => (batch i).1) = unif _ := by
    rw [Law.iid, ← Law.pi_map _ fun _ => Prod.fst, one, unif_fun (Fin M)]
  simp only [paritySamples, Law.bind_map, all, Law.bind_const]

/-- The blocks of `t` keys, or the positions of `t` tuples, are put side by side. -/
def join (e : H' ≃ Fin t × H) {A : Type} : (Fin t → H → A) ≃ (H' → A) :=
  (Equiv.curry _ _ A).symm.trans (e.symm.arrowCongr (.refl A))

/-- A sum of noisy equations is a noisy equation. -/
theorem sum_of_samples (nonneg : 0 ≤ μ) (rate : μ ≤ 1 / 2) (e : H' ≃ Fin t × H) (x : Fin t → H → Str u → F2) :
    ((Law.pi fun m => paritySample μ (x m)).map fun p => (join e fun m => (p m).1, ∑ m, (p m).2)) =
      paritySample ((1 - (1 - 2 * μ) ^ t) / 2) (join e x) := by
  have noise : ((bernoulliBit μ).iid (Fin t)).map (fun z => ∑ m, z m) = bernoulliBit ((1 - (1 - 2 * μ) ^ t) / 2) := by
    rw [Law.map_eq_bernoulliBit, Law.iid, piling_up_pr _ _ fun _ z => z, ← Law.mass_def,
      mass_bernoulliBit nonneg (by linarith)]
    simp
  rw [paritySample, ← noise, ← law_bijective (join e).bijective]
  simp only [paritySample, Law.pi_bind, Law.pi_map, Law.bind_map, Law.map_map, law_bind]
  rw [unif_fun (Fin t)]
  refine Law.bind_congr _ fun a => Law.map_congr _ fun z => congrArg (Prod.mk _) ?_
  rw [Finset.sum_add_distrib, ← Fintype.sum_prod_type fun p : Fin t × H => x p.1 p.2 (a p.1 p.2), ← e.sum_comp]
  rfl

theorem sum_of_batches (nonneg : 0 ≤ μ) (rate : μ ≤ 1 / 2) (e : H' ≃ Fin t × H) :
    (((paritySamples H μ u M).iid (Fin t)).map fun b i => (join e fun m => (b m i).1, ∑ m, (b m i).2)) =
      paritySamples H' ((1 - (1 - 2 * μ) ^ t) / 2) u M := by
  conv_rhs => rw [paritySamples, ← law_bijective (join e).bijective, law_bind, unif_fun (Fin t)]
  rw [paritySamples, Law.iid, Law.pi_bind, Law.bind_map]
  refine Law.bind_congr _ fun x => ?_
  have transpose : (Law.pi fun m => (paritySample μ (x m)).iid (Fin M)) =
      ((Law.pi fun m => paritySample μ (x m)).iid (Fin M)).map (Equiv.piComm _) :=
    Law.eq_map_of_mass_equiv _ fun b => by simp only [Law.iid, Law.mass_pi]; exact Finset.prod_comm
  rw [transpose, ← sum_of_samples nonneg rate, Law.iid, Law.iid, Law.pi_map]
  rfl

end Sums

open Sums in
/-- **Lemma 9.4.** If no predictor has correlation above `2 ^ -l`, then sums of `t` parities under independent keys look
uniform, once `t * l` is a large enough multiple of `u`. -/
theorem sums_look_uniform (nonneg : 0 ≤ μ) (rate : μ ≤ 1 / 2)
    (hM : M ≤ 2 ^ (2 * u)) (ht : t ≤ 2 ^ u) (many : 3 * u + 1 ≤ t * l)
    (hard : ∀ C : Batch H u M × (H → Str u) → F2, HasCircWith G C (2 ^ (L + 40 * (u + 1))) → correlation μ C ≤ 1 / 2 ^ l) :
    paritySamples (Fin (t * Fintype.card H)) ((1 - (1 - 2 * μ) ^ t) / 2) u M ≈[G; 2 ^ L, 1 / 2 ^ u] unif _ := by
  have e : Fin (t * Fintype.card H) ≃ Fin t × H := Fintype.equivOfCardEq (by simp)
  have size : 2 ^ (L + 6 * (2 * u + u + u) + 7) < 2 ^ (L + 40 * (u + 1)) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have sum := (next_output nonneg rate fun C hC => hard C (hC.mono size)).sum_indistWith
    ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)) (by simpa using hM) ht <| by
      rw [one_div_pow, ← pow_mul, mul_comm l]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  let batch : (Fin t → Fin M → H → Str u) × Str M ≃ Batch (Fin (t * Fintype.card H)) u M :=
    ⟨fun p i => (join e fun m => p.1 m i, p.2 i), fun b => (fun m i => (join e).symm (b i).1 m, fun i => (b i).2),
      fun p => by simp, fun b => by simp⟩
  have wires : IsProj batch := by
    show IsProj fun (p : (Fin t → Fin M → H → Str u) × Str M) i => (fun h => p.1 (e h).1 i (e h).2, p.2 i)
    fun_prop
  rw [← sum_of_batches nonneg rate e, ← law_bijective batch.bijective]
  rw [tuples_uniform, ← unif_fun, unif_prod_unif] at sum
  simpa only [Law.map_map, batch, Equiv.coe_fn_mk, Finset.sum_apply, law] using sum.map_proj wires

end NoisyXor.Parities
