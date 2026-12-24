import Shared.Complexity.Bits.Binary
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Cryptography.Sampling
import Shared.Cryptography.Noise.Rates

/-!
# Bernoulli noise from fair coins

The rate `n / 2 ^ t` is sampled exactly, by comparing `t` coins with `n`. Any other rate is first rounded up, which makes LPN
no easier (`DecisionLPN.more_noise`).
-/

noncomputable section
namespace Cryptography
open Complexity Finset

theorem Noise.bernoulliBit_dyadic (n t : ℕ) :
    bernoulliBit (n / 2 ^ t) = law fun ρ : Str t => if num ρ < n then 1 else 0 := by
  have count : #{ρ : Str t | num ρ < n} = min (2 ^ t) n := by
    rw [← card_range (min _ _), ← card_image_of_injective _ num_injective]
    refine congrArg card (Finset.ext fun j => ?_)
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, lt_min_iff]
    exact ⟨fun ⟨ρ, lt, eq⟩ => eq ▸ ⟨num_lt ρ, lt⟩, fun h => ⟨bin t j, by simp [num_bin h.1, h.2]⟩⟩
  rw [law, Law.map_eq_bernoulliBit, Law.pr_congr _ (F := (num · < n)) (by simp), pr_unif, count, Noise.bernoulliBit_clamp,
    max_eq_right (le_min zero_le_one (by positivity))]
  congr 1
  rcases le_total (2 ^ t) n with h | h
  · rw [min_eq_left h, min_eq_left ((one_le_div (by positivity)).2 (by exact_mod_cast h))]
    simp
  · rw [min_eq_right h, min_eq_right ((div_le_one (by positivity)).2 (by exact_mod_cast h))]
    simp

universe u
variable {α : Type u} {e : α → Tree} {n p q t : α → ℕ}

theorem Noise.btime_num {x : ∀ a, Str (t a)} (ht : PTime e t) (hx : PTime e x) : BTime e fun a => num (x a) :=
  .sumNat (by ptime) (.mulNat (PTime.btime (by ptime)) (.powNat (PTime.btime (.const 2)) (by ptime)))

theorem psample_dyadic (hn : BTime e n) (ht : PTime e t) : PSample e fun a => bernoulliBit (n a / 2 ^ t a) := by
  have value : BTime (ext e fun a => Str (t a)) fun x => num x.2 := Noise.btime_num ht.weaken .var
  exact (PSample.law (f := fun a (ρ : Str (t a)) => if num ρ < n a then (1 : F2) else 0) (by ptime)
    (.ite (.ltBinary value (PTime.weaken hn)) (.const 1) (.const 0))).congr fun a => Noise.bernoulliBit_dyadic _ _

@[ptime] theorem psample_inv_two_pow (ht : PTime e t) : PSample e fun a => bernoulliBit (1 / 2 ^ t a) := by
  simpa only [Nat.cast_one] using psample_dyadic (PTime.btime (.const 1)) ht

@[ptime] theorem psample_bernoulli {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {η : α → ℝ} (hι : Listed e ι)
    (h : PSample e fun a => bernoulliBit (η a)) : PSample e fun a => bernoulliBits (ι a) (η a) := h.iid hι

/-- Just above every rational rate there is one that can be sampled exactly. -/
theorem exists_samplable_rate (hp : BTime e p) (hq : BTime e q) (ht : PTime e t) (pos : ∀ a, 0 < q a) :
    ∃ η : α → ℝ, (PSample e fun a => bernoulliBit (η a)) ∧ ∀ a, (p a / q a : ℝ) ≤ η a ∧ η a ≤ p a / q a + 1 / 2 ^ t a := by
  refine ⟨_, psample_dyadic (((hp.mul_two_pow ht).divNat hq).addNat (PTime.btime (.const 1))) ht, fun a => ⟨?_, ?_⟩⟩
  · rw [div_le_div_iff₀ (Nat.cast_pos.2 (pos a)) (by positivity), mul_comm _ (q a : ℝ)]
    exact_mod_cast (Nat.lt_mul_div_succ _ (pos a)).le
  · rw [Nat.cast_add_one, add_div, add_le_add_iff_right, div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (pos a))]
    exact_mod_cast Nat.div_mul_le_self _ _

end Cryptography
