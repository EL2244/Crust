import Vrf.Transparency.Main.Totals
/-! # The premises of the totals hold at the page's sizes -/
set_option exponentiation.threshold 600
namespace Vrf.Transparency.Witness
/-- With `q` calls of each kind, `2^40` proofs and 6.2·10^9 entries, Theorem 4 at the ideal value is close to `q/2^119`. -/
theorem total_four (long : Bool) (q : ℕ) (h : 2 ^ 72 ≤ q) (h' : q ≤ 2 ^ 117) :
    let hashes := q + 2 ^ 40 * (2 * 2 ^ 20 + 78 * 18 + 92972)
    let b := bound4 long (2 ^ 20) 2 18 3 12 q (2 ^ 40) (62 * 10 ^ 8) q
      (fun _ test _ => idealValue (q + if test then 8 * hashes else 0) q) (∑ _ : Bool, idealValue q q)
    0.99 * q / 2 ^ 119 ≤ b ∧ b ≤ 1.001 * q / 2 ^ 119 := by
  intro hashes b
  have q₀ : (2 : ℝ) ^ 72 ≤ q := by exact_mod_cast h
  refine ⟨?_, ((theorem4Figure long _ 18 q _ _ q q q (q + 2 ^ 62) _ (by decide) le_rfl le_rfl (fun _ _ _ => le_rfl)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1 _ fun _ => le_rfl).trans (by push_cast; linarith)⟩
  obtain ⟨x, x₀, -, e⟩ := zkErr_two (2 ^ 20) (39 * 18 + 1110) hashes (2 ^ 40) le_rfl le_rfl
  have := (stray_le long).1
  have t : (q : ℝ) ≤ hashes := by exact_mod_cast Nat.le_add_right ..
  have s : ∑ _ : Bool, ∑ test : Bool, ∑ _ : Fin 12, idealValue (q + if test then 8 * hashes else 0) q =
      2.01 * (48 * q + 192 * hashes) / 2 ^ 128 + 48 * q ^ 2 / 2 ^ 318 := by clear_value hashes; simp [idealValue]; ring
  have z : 2 * (hashes : ℝ) / 2 ^ 128 ≤ zkErr (padded 8 9 106 (2 ^ 20) 2) (39 * 18 + 1110) hashes (2 ^ 40) := by
    rw [e, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  simp only [b, bound4, s]
  change _ ≤ 2 * (_ * zkErr _ _ hashes _) + _ + _ + _ + _
  generalize zkErr _ _ _ _ = y at *
  simp only [idealValue, Fintype.sum_bool]; push_cast
  nlinarith [sq_nonneg (q : ℝ)]
end Vrf.Transparency.Witness
