import LatticeGap.Definitions.Algorithms
import Shared.Complexity.PolyTime
import Shared.Cryptography.Approximate
import Shared.Cryptography.Efficient
import Shared.Probability.Coupling
/-!
# Sampling to any precision: uniform numbers

`PApprox` is the form of `NearlySamplable` that the tactic `polytime` works with.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {Y : α → Type} [∀ a, Coded (Y a)] {q : α → ℕ}

theorem nearlySamplable_iff [Coded α] {μ : ∀ a, Law (Y a)} : NearlySamplable μ ↔ PApprox enc μ := by
  constructor
  · rintro ⟨ρ, hρ, close⟩
    exact ⟨fun p => ρ (p.1, p.2), (samplable_iff.1 hρ).pull (fun p : Σ _ : α, ℕ => (p.1, p.2)) PTree.self,
      fun p => close p.1 p.2⟩
  · rintro ⟨ρ, hρ, close⟩
    exact ⟨fun p => ρ ⟨p.1, p.2⟩, samplable_iff.2 (hρ.pull (fun p : α × ℕ => ⟨p.1, p.2⟩) PTree.self),
      fun x κ => close ⟨x, κ⟩⟩

/-- A law can be sampled if it is the limit, at an exponential rate, of laws that can. -/
theorem papprox_of_limit {μ : ∀ a, Law (Y a)} (ρ : ∀ a, ℕ → Law (Y a)) (C : ℕ)
    (h : PApprox (ext e fun _ => ℕ) fun p => ρ p.1 p.2) (close : ∀ a κ, Close (C / 2 ^ κ) (ρ a κ) (μ a)) :
    PApprox e μ := by
  have shift : PTime (ext e fun _ => ℕ) fun p => p.2 + C := by polytime
  obtain ⟨σ, hσ, near⟩ := (h.pull (fun p : Σ _ : α, ℕ => ⟨p.1, p.2 + C⟩) (ptree_ext.node shift)).exists_sample shift
  refine ⟨σ, hσ, fun p => ((near p).trans (close p.1 (p.2 + C))).mono ?_⟩
  have le : (C + 1 : ℝ) ≤ 2 ^ C := by exact_mod_cast Nat.lt_two_pow_self
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm, add_comm]
  exact mul_le_mul_of_nonneg_left le (by positivity)

theorem exp_neg_le_half_pow (κ : ℕ) : Real.exp (-κ) ≤ 1 / 2 ^ κ := by
  rw [Real.exp_neg, one_div, ← mul_one (κ : ℝ), Real.exp_nat_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) κ)

/-- The number whose binary digits are `r` fair coins is uniform below `2 ^ r`. -/
private theorem ex_binaryValue (r : ℕ) (φ : ℕ → ℝ) :
    ((unif (Str r)).ex fun b => φ (∑ i, (b i).val * 2 ^ i.val)) = (∑ x ∈ Finset.range (2 ^ r), φ x) / 2 ^ r := by
  let value : Str r ≃ Fin (2 ^ r) := finFunctionFinEquiv
  rw [ex_unif, Finset.sum_range]
  exact congrArg₂ (· / ·) (Fintype.sum_equiv value _ _ fun _ => rfl) (by simp)

/-- A long random number is nearly uniform modulo `q`. -/
private theorem close_binaryValue (q r : ℕ) [NeZero q] :
    Close (q / 2 ^ r) (law fun b : Str r => ((∑ i, (b i).val * 2 ^ i.val : ℕ) : ZMod q)) (unif (ZMod q)) := by
  have pos := NeZero.pos q
  refine close_of_mass_le (by positivity) fun c _ => ?_
  have count : 2 ^ r / q ≤ ((Finset.range (2 ^ r)).filter fun x : ℕ => (x : ZMod q) = c).card := by
    simpa only [Nat.count_eq_card_filter_range, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] using
      (Nat.le_add_right _ _).trans (Nat.count_modEq_card (2 ^ r) pos c.val).ge
  rw [mass_unif, ZMod.card, Law.mass, pr_law, Law.pr_eq, ex_binaryValue r fun x => if (x : ZMod q) = c then 1 else 0,
    Finset.sum_boole]
  generalize Finset.card _ = k at count
  have le : (2 : ℝ) ^ r ≤ q * (k + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (2 ^ r) pos).le.trans (Nat.mul_le_mul_left q (Nat.succ_le_succ count))
  rw [one_sub_div (by positivity), mul_one_div, div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.2 pos)).2 (by linarith)) (by positivity)

theorem papprox_unif_zmod [∀ a, NeZero (q a)] (hq : BTime e q) :
    PApprox e fun a => (unif (ZMod (q a))).map Binary.mk := by
  obtain ⟨k, hk, lt⟩ := hq.exists_length
  refine papprox_of_limit
    (fun a κ => law fun b : Str (k a + κ) => Binary.mk ((∑ i, (b i).val * 2 ^ i.val : ℕ) : ZMod (q a))) 1 (by polytime)
    fun a κ => ((close_binaryValue (q a) (k a + κ)).map Binary.mk).mono ?_
  rw [pow_add, ← div_div, Nat.cast_one]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 (by exact_mod_cast (lt a).le)) (by positivity)

end LatticeGap
