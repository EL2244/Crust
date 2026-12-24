import LogDepthKeys.Security.Separation
import LogDepthKeys.Security.Universal

/-!
# What disguises every function hides its key

An eavesdropper of logarithmic depth who succeeds at the size `n` flattens all the functions that are disguised at that
size. If `NC ≠ NC¹`, then there are sizes at which flattening takes an ever larger multiple of `log n`, and at those
sizes she fails. This argument serves both the protocol and the puzzle.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real

/-- `μ n` disguises the inputs of a universal function for `u = ⌊log n⌋`, and so those of all its restrictions. -/
def DisguisesAll (c : ℝ) {ℓ : ℕ → ℕ} (μ : ∀ n, Law (Str (ℓ n) × F2)) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (f : Str m → F2),
    IsUniversal c (Nat.log 2 n) f ∧ Disguises (μ n) f (1 / 2 ^ Nat.log 2 n ^ 2)

namespace DisguisesAll

variable {c : ℝ} {ℓ : ℕ → ℕ} {μ : ∀ n, Law (Str (ℓ n) × F2)}

/-- Each disguised function is a majority of polynomially many calls to an eavesdropper with a noticeable advantage. -/
theorem isMajorityOf (h : DisguisesAll c μ) (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ E, 1 / n ^ K ≤ advantage (μ n) E →
    ∀ v : ℕ, 12 * v ≤ Nat.log 2 n → ∀ (ι : Type) [Fintype ι] (g : (ι → F2) → F2),
      HasCircuit g (2 ^ v) ((v : ℝ) ^ (1 + c)) → IsMajorityOf g (n ^ (2 * K + 4)) E := by
  filter_upwards [h, eventually_ge_atTop 2, (Nat.tendsto_log_atTop one_lt_two).eventually_ge_atTop ((K + 1) * 2)]
    with n ⟨_, f, universal, disguises⟩ hn large E hE v hv ι _ g hg
  refine (disguises.restrict (universal v hv ι g hg)).isMajorityOf (q := n ^ (K + 1)) (by positivity)
    (le_trans ?_ hE) ?_
  · have negligible : n ^ (K + 1) ≤ 2 ^ Nat.log 2 n ^ 2 :=
      (pow_le_two_pow_natLog hn _).trans (Nat.pow_le_pow_right two_pos (by rw [sq, ← mul_assoc]; gcongr))
    calc _ ≤ (1 / (n ^ (K + 1) : ℕ) + 1 / (n ^ (K + 1) : ℕ) : ℝ) :=
          add_le_add (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast negligible)) le_rfl
      _ = 2 / n * (1 / n ^ K) := by push_cast; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast hn))
  · have inputs : Fintype.card ι ≤ n := hg.card_le.trans (Nat.pow_le_of_le_log (by omega) (by omega))
    have := Nat.mul_le_mul_left n hn
    exact (Nat.mul_le_mul_right _ (by omega : _ ≤ n * n)).trans_eq (by ring)

/-- If the eavesdropper has depth `O(log n)`, so do all these functions. -/
theorem flattens (h : DisguisesAll c μ) (K : ℕ) : ∃ K' : ℕ, ∀ᶠ n : ℕ in atTop, ∀ E, HasCircuitOfDepth E (K * logb 2 n) →
    1 / n ^ K ≤ advantage (μ n) E → ∀ v, 12 * v ≤ Nat.log 2 n → Flattens (1 + c) v (K' * Nat.log 2 n) := by
  refine ⟨42 * K + 87, ?_⟩
  filter_upwards [h.isMajorityOf K, eventually_ge_atTop 2] with n majority hn E shallow hE v hv ι _ g hg
  have depth : ⌊K * logb 2 n⌋₊ ≤ K * (2 * Nat.log 2 n) :=
    Nat.floor_le_of_le (by rw [Nat.cast_mul]; gcongr; exact logb_le_two_mul_natLog hn)
  refine ((majority E hE v hv ι g hg).hasDepth hg.card_le ((hasCircuitOfDepth_iff.1 shallow).mono depth)
    (pow_le_two_pow_natLog hn _)).mono ?_
  linarith [Nat.log_pos one_lt_two hn]

/-- **Theorem 1.1 (b).** -/
theorem hidden (h : DisguisesAll c μ) (hc : 0 < c) (separation : Separation) :
    ∃ I : Set ℕ, I.Infinite ∧ HiddenFromNC1 μ I := by
  have hard (j : ℕ) : ∃ v ≥ j, ¬Flattens (1 + c) v (j * v) := by
    by_contra! flat
    exact (separation_iff (by linarith)).1 separation ⟨j, eventually_atTop.2 ⟨j, flat⟩⟩
  choose v large hard using hard
  refine ⟨Set.range fun j => 2 ^ (12 * v j), Set.infinite_of_forall_exists_gt fun j => ⟨_, ⟨j, rfl⟩, ?_⟩, fun K => ?_⟩
  · exact lt_of_le_of_lt (by have := large j; omega) Nat.lt_two_pow_self
  obtain ⟨K', flat⟩ := h.flattens K
  filter_upwards [flat,
    (eventually_all_finset (Finset.range (K' * 12))).2 fun j _ => eventually_gt_atTop (2 ^ (12 * v j))]
  rintro _ flat late ⟨j, rfl⟩ E shallow
  have hj : K' * 12 ≤ j := not_lt.1 fun h => (late j (Finset.mem_range.2 h)).false
  simp only [Nat.log_pow one_lt_two, ← mul_assoc] at flat
  exact not_le.1 fun breaks => hard j fun ι _ g hg =>
    (flat E shallow breaks (v j) le_rfl ι g hg).mono (Nat.mul_le_mul_right _ hj)

end DisguisesAll

end LogDepthKeys
