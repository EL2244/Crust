import ShannonKEM.BasicScheme.SecretVectors
/-!
# The noise bits

In the sum of the two parties' bits the matrix cancels. What is left is the parity of the number of
positions in which their vectors overlap, and that number is hypergeometric.
-/
namespace ShannonKEM.KEM.Basic
open Finset Sum Solver
open scoped Matrix

theorem noisy_channel : NoisyChannel := by
  intro D A e f encoded j
  funext i
  have cancels (u v x w a : Bits (Fin D.k)) (b : Bit) :
      0 + (u + A *ᵥ v) ⬝ᵥ w + b + (x + Aᵀ *ᵥ w + a) ⬝ᵥ v = b + a ⬝ᵥ v + (u ⬝ᵥ w + v ⬝ᵥ x) := by
    rw [add_dotProduct, add_dotProduct, add_dotProduct, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, dotProduct_comm w, dotProduct_comm x]
    linear_combination CharTwo.add_self_eq_zero (A *ᵥ v ⬝ᵥ w)
  exact cancels (e i ∘ inl) (e i ∘ inr) (f j ∘ inl) (f j ∘ inr) (encoded j ∘ inl) (encoded j (inr i))

private theorem sum_eq_one {ν : Type} (s : Finset ν) (x : Bits ν) :
    ∑ j ∈ s, x j = 1 ↔ (s.filter (x · = 1)).card % 2 = 1 := by
  have count : ∑ j ∈ s, x j = #{j ∈ s | x j = 1} := by
    rw [← sum_boole]
    exact sum_congr rfl fun j _ => by rcases bit_cases (x j) with h | h <;> simp [h]
  rw [count, ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]

theorem noise_eq_one (D : Dimensions) (e f : D.Secret) :
    D.noise e f = 1 ↔ (ones e ∩ ones (f ∘ Sum.swap)).card % 2 = 1 := by
  have total : D.noise e f = ∑ j, e j * f j.swap := by
    simp [Dimensions.noise, dotProduct, Fintype.sum_sum_type]
  have overlap : (univ.filter fun j => e j * f j.swap = 1) = ones e ∩ ones (f ∘ Sum.swap) := by
    ext j
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    exact (by decide : ∀ a b : Bit, a * b = 1 ↔ a = 1 ∧ b = 1) _ _
  rw [total, sum_eq_one, overlap]

/-- The number of sets of `t` among `n` positions that meet a given one an odd number of times. -/
def oddOverlaps (n t : ℕ) : ℕ :=
  ∑ j ∈ range (t + 1), j % 2 * (t.choose j * (n - t).choose (t - j))

theorem noiseRate_eq (D : Dimensions) (fits : D.t ≤ D.k + D.k) :
    D.noiseRate = oddOverlaps (D.k + D.k) D.t / (D.k + D.k).choose D.t := by
  have all : (univ : Finset (Fin D.k ⊕ Fin D.k)).card = D.k + D.k := by simp
  have some := powersetCard_nonempty.2 (fits.trans all.ge)
  have each (u : Finset (Fin D.k ⊕ Fin D.k)) (hu : u ∈ univ.powersetCard D.t) :
      D.secretVector.pr (D.noise · (indicator u) = 1) =
        oddOverlaps (D.k + D.k) D.t / (D.k + D.k).choose D.t := by
    have weight : (ones (indicator u ∘ Sum.swap)).card = D.t := by
      refine Eq.trans ?_ ((congrArg Finset.card (ones_indicator u)).trans (mem_powersetCard.1 hu).2)
      simp only [card_filter, Fintype.sum_sum_type]
      exact add_comm _ _
    simp only [noise_eq_one]
    generalize ones (indicator u ∘ Sum.swap) = v at weight
    rw [Law.pr_eq, ex_secretVector D some]
    calc _ = ∑ j ∈ range (D.t + 1), (j % 2 : ℕ) * (unifOn _ some).pr fun s => (s ∩ v).card = j := by
          simp only [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_sum, ones_indicator]
          refine Law.ex_congr _ fun s => ?_
          have le : (s ∩ v).card ≤ D.t := weight ▸ card_le_card inter_subset_right
          rw [sum_eq_single (s ∩ v).card (fun j _ ne => by rw [ite_eq_right ne.symm, mul_zero])
            fun h => (h (mem_range.2 (by omega))).elim]
          rcases Nat.mod_two_eq_zero_or_one (s ∩ v).card with h | h <;> simp [h]
      _ = _ := by
          rw [oddOverlaps, Nat.cast_sum, sum_div]
          refine sum_congr rfl fun j hj => ?_
          rw [pr_powersetCard_inter_eq some (subset_univ v) (by have := mem_range.1 hj; omega), weight, all]
          simp only [Nat.cast_mul, mul_div_assoc]
  rw [Dimensions.noiseRate, ex_secretVector D some, ex_unifOn, sum_congr rfl each, ← ex_unifOn _ some,
    Law.ex_const]

theorem noise_rate : NoiseRate := by
  have close (a b : ℕ) (h : 0 < b ∧ 61 * b ≤ 200 * a ∧ 200 * a ≤ 63 * b) :
      |(a / b : ℝ) - 31 / 100| ≤ 1 / 200 := by
    obtain ⟨pos, low, high⟩ : (0 : ℝ) < b ∧ (61 * b : ℝ) ≤ 200 * a ∧ (200 * a : ℝ) ≤ 63 * b := by
      exact_mod_cast h
    have : 61 / 200 ≤ (a / b : ℝ) := (le_div_iff₀ pos).2 (by linarith)
    have : (a / b : ℝ) ≤ 63 / 200 := (div_le_iff₀ pos).2 (by linarith)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [NoiseRate, noiseRate_eq _ (by decide)]
  refine close _ _ ?_
  simp only [oddOverlaps, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end ShannonKEM.KEM.Basic
