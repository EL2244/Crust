import Mod2Mod3.Prediction.Basic
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.OneWay.XorLemma
import Shared.Cryptography.Pseudorandom.NextBit
import Shared.LinearAlgebra.Estimates

/-! # Pseudorandom values (Lemma 12.6)

Take many independent keys, each with inputs from its own distribution, and add the values. Each value of one key is mildly
hard to predict from the earlier ones. By the XOR lemma each sum is very hard to predict from the earlier sums, and so all the
sums together look uniform, even given the inputs. The inputs themselves need not look uniform.

In the shared library, `Unpredictable μ Z ε` says that circuits of size Z find the second half of a sample of μ from the first
with probability at most ε, and `keepFirst p Y` is the first p bits of Y followed by zeros. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography Function

variable {Ω K X Coins : Type} [Finite Ω] [Nonempty Ω] [Bits X] [Finite Coins] [Nonempty Coins] {M Z : ℕ} {δ : ℝ}

/-- Among M examples, each value is mildly hard to predict from all the inputs and the earlier values. -/
theorem MildlyUnpredictable.next_bit {F : Ω → X → F2} {input : Ω → Coins → X} (hard : MildlyUnpredictable F input Z δ)
    (few : M ≤ Z) (p : Fin M) :
    Unpredictable (law fun ω : Ω × (Fin M → Coins) =>
      ((fun i => input ω.1 (ω.2 i), keepFirst p fun i => F ω.1 (input ω.1 (ω.2 i))), F ω.1 (input ω.1 (ω.2 p)))) Z (1 - δ) := by
  intro A small
  -- The predictor puts its challenge in the place of input number p.
  let arrange (z : (Fin M → X × F2) × X) : (Fin M → X) × Str M :=
    (fun i => if i = p then z.2 else (z.1 i).1, keepFirst p fun i => (z.1 i).2)
  have free : IsProj arrange := by fun_prop [keepFirst]
  rw [le_sub_comm, ← Law.pr_not, pr_law, pr_unif_prod]
  refine (hard (Fin M) (by simpa using few) _ (small.comp_proj free)).trans (Law.ex_mono _ fun ω => ?_)
  rw [error, pr_unif_prod, unif_fun, Law.pr_pi_update _ p]
  refine Law.ex_mono _ fun c => Law.pr_mono _ fun c' wrong => ?_
  convert wrong using 2
  · refine congrArg A (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      by_cases challenge : i = p <;> simp [arrange, examplesAt, keepFirst, challenge]
  · simp

/-- Lemma 10.6. If each bit of Y is mildly hard to predict from A and the earlier bits, then the sum of ν independent copies of Y
looks uniform given all the copies of A. The number m trades size against advantage. -/
theorem pseudorandomGiven_sum {A : Ω → X} {Y : Ω → Str M} {m ν : ℕ} (m_pos : 0 < m) (nonneg : 0 ≤ δ)
    (hard : ∀ p : Fin M, Unpredictable (law fun ω => ((A ω, keepFirst p (Y ω)), Y ω p))
      (m ^ 2 * (Z + 1 + ν * M + 1) + (m ^ 2 + 2) ^ 3) (1 - δ)) :
    PseudorandomGiven (law fun ω : Fin ν → Ω => (fun h => A (ω h), fun p => ∑ h, Y (ω h) p)) Z
      (M * (((1 - 2 * δ) ^ ν + ν / m) / 2)) := by
  refine pseudorandomGiven_of_nextBit fun p guess small => ?_
  have add : HasCirc (fun z : Fin ν → X × Str M => (fun h => (z h).1, ∑ h, (z h).2)) (ν * M) :=
    (HasCirc.prodMk (s := 0) (IsProj.hasCirc (by fun_prop))
      (HasCirc.sum (s := 0) Finset.univ fun h _ => IsProj.hasCirc (by fun_prop))).mono (by simp)
  have earlier (Y : Fin ν → Str M) : ∑ h, keepFirst p (Y h) = keepFirst p fun ρ => ∑ h, Y h ρ := funext fun ρ => by
    simp [keepFirst]
  have rarely := ((hard p).xor m_pos nonneg ν).unpredictable _ (small.comp add)
  rw [Cryptography.xorOfCopies, Law.iid, ← law_pi_eq_pi] at rarely
  simpa only [law_map, pr_law, earlier] using rarely

/-- Random keys k^h for h < ν, and 2^Λ random inputs for each of them, such that the 2^Λ sums of values look uniform to
circuits of size 2^Λ that are shown the inputs. -/
structure PseudorandomSums (F : K → X → F2) (ν Λ : ℕ) : Type 1 where
  Ω : Type
  [finite : Finite Ω] [nonempty : Nonempty Ω]
  key : Ω → Fin ν → K
  input : Ω → Fin (2 ^ Λ) → Fin ν → X
  random : PseudorandomGiven (law fun ω => (input ω, fun ρ => ∑ h, F (key ω h) (input ω ρ h))) (2 ^ Λ) (1 / 2 ^ Λ)

attribute [instance] PseudorandomSums.finite PseudorandomSums.nonempty

/-- **Lemma 12.6.** If every predictor errs with probability 1/l, then 2lΛ keys are enough. -/
theorem pseudorandom_values {F : K → X → F2} {key : Ω → K} {input : Ω → Coins → X} {l Λ : ℕ} (l_pos : 0 < l) (Λ_pos : 0 < Λ)
    (few : l * (2 * Λ) ≤ 2 ^ Λ) (hard : MildlyUnpredictable (fun ω => F (key ω)) input (2 ^ (30 * Λ)) (1 / l)) :
    Nonempty (PseudorandomSums F (l * (2 * Λ)) Λ) := by
  have two : 2 ≤ 2 ^ Λ := Nat.le_self_pow Λ_pos.ne' 2
  have le_one : 1 / (l : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.2 l_pos)).2 (Nat.one_le_cast.2 l_pos)
  -- Every l keys halve the correlation.
  have halves : (1 - 1 / l : ℝ) ^ l ≤ 1 / 2 :=
    (Real.one_sub_pow_le_inv (by positivity) le_one l).trans_eq (by field_simp; norm_num)
  have correlation : (1 - 2 * (1 / l / 2) : ℝ) ^ (l * (2 * Λ)) ≤ 1 / (2 ^ Λ) ^ 2 := by
    rw [mul_div_cancel₀ _ two_ne_zero, ← pow_mul', ← one_div_pow, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 le_one) l) halves _
  generalize l * (2 * Λ) = ν at few correlation ⊢
  rw [pow_mul'] at hard
  have random := pseudorandomGiven_sum (Z := 2 ^ Λ) (M := 2 ^ Λ) (m := (2 ^ Λ) ^ 3) (ν := ν) (δ := 1 / l / 2) (by positivity)
    (by positivity) fun p => (hard.next_bit (Nat.le_self_pow (by omega) _) p).mono
      (by generalize 2 ^ Λ = Z at two few ⊢; monomial_bound two) (sub_le_sub_left (half_le_self (by positivity)) 1)
  refine ⟨⟨Fin ν → Ω × (Fin (2 ^ Λ) → Coins), fun ω h => key (ω h).1, fun ω ρ h => input (ω h).1 ((ω h).2 ρ), ?_⟩⟩
  refine (Indist.map_proj random (f := fun z => (fun ρ h => z.1 h ρ, z.2)) (by fun_prop)).mono le_rfl ?_
  push_cast
  calc _ ≤ (2 ^ Λ * ((1 / (2 ^ Λ) ^ 2 + 2 ^ Λ / (2 ^ Λ) ^ 3) / 2) : ℝ) := by gcongr; exact_mod_cast few
    _ = _ := by field

end Mod2Mod3
