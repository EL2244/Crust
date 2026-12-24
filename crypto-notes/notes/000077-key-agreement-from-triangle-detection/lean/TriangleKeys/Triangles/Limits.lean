import TriangleKeys.Models.LowerBounds
import TriangleKeys.Protocol.Attacks
import TriangleKeys.Triangles.Values

/-! # The limits of Construction 2.1 (Section 5) -/

namespace TriangleKeys
open Filter
set_option synthInstance.maxSize 2048

/-- Eve computes all the values, or she imitates Bob. -/
theorem attacks : Attacks := fun m => by
  refine ⟨fun β lt => ?_, fun β lt => ?_⟩ <;> obtain ⟨w, above, below⟩ := exists_between lt
  · obtain ⟨eve, cost, wins⟩ := (all_values above).exists_eve large_side (by linarith [two_le_ω m])
    exact ⟨eve, cost.hasCost below, wins⟩
  · obtain ⟨eve, cost, gains⟩ := (some_values above).exists_eve
    refine ⟨eve, cost.hasCost below, ?_⟩
    filter_upwards [gains, eventually_gt_atTop 0] with s gains pos
    have rounded : (2 : ℝ) ^ Nat.clog 2 s ≤ 2 ^ 2 * s := by
      exact_mod_cast (Nat.pow_clog_lt_mul one_lt_two pos).le.trans (by omega)
    have root := Real.sqrt_le_sqrt rounded
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two] at root
    exact le_trans ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)) gains

/-- However Alice is implemented, she draws the `s ^ 2` entries of a matrix. -/
theorem Works.two_le {m : Model} {ν : ℝ} (h : Works m triangleProtocol ν) : 2 ≤ ν := by
  refine le_of_implemented h.alice two_pos (.of_forall fun s y => ?_)
  have entries : s ^ 2 ≤ 2 ^ Nat.clog 2 s * 2 ^ Nat.clog 2 s := sq s ▸ Nat.mul_self_le_mul_self (Nat.le_pow_clog one_lt_two s)
  have many : 2 ^ s ^ 2 ≤ Nat.card (Instance (Matrices (Nat.clog 2 s)) (Nat.clog 2 s)) := calc
    _ ≤ Nat.card (𝕂 (Nat.clog 2 s)) ^ (2 ^ Nat.clog 2 s * 2 ^ Nat.clog 2 s) :=
      (Nat.pow_le_pow_right two_pos entries).trans (Nat.pow_le_pow_left Finite.one_lt_card _)
    _ = Nat.card (Str (Nat.clog 2 s) → Str (Nat.clog 2 s) → 𝕂 (Nat.clog 2 s)) := by simp [Nat.card_fun, pow_mul]
    _ ≤ _ := Nat.card_le_card_of_surjective (fun I : Instance (Matrices _) _ => I.1.1) fun X => ⟨((X, 0), 0), rfl⟩
  calc (triangleProtocol s).alice.mass y
    _ ≤ (triangleProtocol s).alice.pr (·.1.1 = y.1.1) := Law.pr_mono _ fun _ eq => eq ▸ rfl
    _ = (unif _).mass y.1.1 := congrArg (·.mass y.1.1) (Law.prod_map_fst (unif _) (distinctIndices (Nat.clog 2 s)))
    _ ≤ _ := by
      rw [mass_unif', one_div, Real.rpow_neg zero_le_two]
      exact inv_anti₀ (by positivity) (by exact_mod_cast many)

/-- The parties need `s ^ 2`, and Eve needs no more than `s ^ ω`. -/
theorem gap_is_small : GapIsSmall := fun m sizes E ⟨ν, _, works, secure⟩ => by
  have two := two_le_ω m
  have attack : ν * E ≤ ω m := not_lt.1 fun lt =>
    let ⟨w, above, below⟩ := exists_between lt
    (all_values above).not_withstands large_side below (by linarith) secure
  have half : E ≤ ω m / 2 := not_lt.1 fun lt => by
    linarith [mul_le_mul_of_nonneg_right works.two_le (show 0 ≤ E by linarith)]
  exact ⟨half, by linarith [ω_lt m]⟩

end TriangleKeys
