import QuantumMerkle.Security.Runs

/-! # The keys agree (Theorem 3.3(b))

The keys differ only if one of `k + 1` calls to `Solve` aborts, and each does so with probability about `2 k / m`. -/

namespace QuantumMerkle.Setup
variable {ℓ : ℕ} (S : Setup ℓ)

theorem card_list_le {h : ℕ} {F : S.Table h} {s : Targets S.Label h} (pos : 0 < h) (fits : ¬S.Overflows F s) :
    (S.list F s).card ≤ leaves ℓ * 2 ^ ℓ := by
  cases s with
  | leaf => omega
  | node a child => exact not_lt.1 fun long => fits (by rw [Overflows]; exact .inl long)

/-- The bound on the probability that one call to `Solve` aborts. -/
private noncomputable def failureBound (ℓ : ℕ) : ℝ :=
  leaves ℓ * 2 ^ ℓ / Fintype.card (Entry ℓ) + 2 * ((leaves ℓ : ℝ) - 1) / 2 ^ ℓ

/-- A puzzle whose maker's tuple is uniform rarely fails. The puzzle may depend on the tuples, as Bob's choice of one does. -/
private theorem pr_fails_le (large : 12 ≤ ℓ) (i : (S.Index → S.Tuple (depth ℓ)) → S.Index)
    (uniform : (law fun z : S.Index → S.Tuple (depth ℓ) => z (i z)) = unif _) :
    (S.runs.pr fun r => r.Fails (i r.tuples)) ≤ failureBound ℓ := by
  -- Unless a list is too long, at most `k m` solutions compete for the uniform tag.
  have collision (z ω G) (fits : ¬S.Overflows (ω (i z)) (S.targetsOf (S.restrict (ω (i z)) (z (i z))))) :
      ((unif _).pr fun τ => Run.Fails ⟨z, ω, G, τ⟩ (i z)) ≤ leaves ℓ * 2 ^ ℓ / Fintype.card (Entry ℓ) := by
    have few := S.card_list_le (by have := five_le_depth large; omega) fits
    have hit (σ : Entry ℓ) : ((unif (S.Index → Entry ℓ)).pr fun τ => τ (i z) = σ) ≤ 1 / Fintype.card (Entry ℓ) := by
      rw [unif_pi, Law.pr_pi_apply (fun _ => unif (Entry ℓ)) (i z) (· = σ), pr_unif_eq]
    refine ((Law.pr_mono _ fun τ fails => ?_).trans (Law.pr_exists_mem_le_card_mul _
      (S.list (ω (i z)) (S.targetsOf (S.restrict (ω (i z)) (z (i z)))))
      fun z' _ => hit (G (.tag (i z) (S.restrict (ω (i z)) z'))))).trans ?_
    · obtain ⟨z', mem, -, same⟩ := fails.resolve_left fits
      exact ⟨z', mem, same.symm⟩
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast few) (Nat.cast_nonneg _)
  let overflow (z : S.Tuple (depth ℓ)) := (unif (S.Table (depth ℓ))).pr fun F => S.Overflows F (S.targetsOf (S.restrict F z))
  have rare : (unif _).ex overflow ≤ 2 * ((leaves ℓ : ℝ) - 1) / 2 ^ ℓ := by
    simpa only [← unif_prod_unif, Law.pr_prod'] using S.pr_overflows_le large
  calc _ ≤ (unif (S.Index → S.Tuple (depth ℓ))).ex fun z => leaves ℓ * 2 ^ ℓ / Fintype.card (Entry ℓ) + overflow (z (i z)) :=
        Law.ex_mono _ fun z => by
          simp only [overflow]
          rw [← Law.pr_pi_apply (fun _ : S.Index => unif (S.Table (depth ℓ))) (i z), ← unif_pi]
          exact Law.ex_le_add_pr _ (div_nonneg (by positivity) (Nat.cast_nonneg _))
            (fun _ => Law.pr_le_one _ fun r : S.Run => r.Fails (i r.tuples))
            fun ω fits => (unif (S.Point → Entry ℓ)).ex_le_const fun G => collision z ω G fits
    _ ≤ _ := by
        rw [Law.ex_add, Law.ex_const, ex_unif_comp uniform overflow]
        exact add_le_add le_rfl rare

/-- **(5.2).** Some call to `Solve` aborts with probability at most `2 k² / m`. -/
theorem pr_abort_le (large : 12 ≤ ℓ) : (S.runs.pr fun r => r.BobAborts ∨ r.Fails none) ≤ 2 * (leaves ℓ : ℝ) ^ 2 / 2 ^ ℓ := by
  have outer := S.pr_fails_le large (fun _ => none) (by rw [law, unif_pi, Law.pi_map_apply])
  have inner (j) := S.pr_fails_le large (fun z => some (j, z none j)) <| Law.ext' fun φ => by
    rw [ex_law, unif_pi (ι := S.Index), Law.ex_pi_update _ none, Law.ex_comm]
    simp only [Function.update_self, Function.update_of_ne (Option.some_ne_none _),
      Law.ex_pi_apply (fun _ : S.Index => unif (S.Tuple (depth ℓ))) _ φ, Law.ex_const]
  refine ((Law.pr_or_le ..).trans (add_le_add (S.runs.pr_exists_le_card_mul_const inner) outer)).trans ?_
  have k32 : (32 : ℝ) ≤ leaves ℓ := by exact_mod_cast le_leaves large
  have km : (leaves ℓ : ℝ) ^ 2 ≤ 2 ^ ℓ := by exact_mod_cast leaves_sq_le large
  have many : ((2 : ℝ) ^ ℓ) ^ 3 ≤ Fintype.card (Entry ℓ) := by exact_mod_cast pow_le_card_entry large (e := 3) (by norm_num)
  have m0 : (0 : ℝ) < 2 ^ ℓ := by positivity
  rw [failureBound, Fintype.card_fin, ← leaves]
  generalize (leaves ℓ : ℝ) = k at *
  generalize (2 : ℝ) ^ ℓ = m at *
  calc _ = (k + 1) * (k * m / Fintype.card (Entry ℓ) + 2 * (k - 1) / m) := by ring
    _ ≤ (k + 1) * (k * m / m ^ 3 + 2 * (k - 1) / m) := by gcongr
    _ = ((k + 1) * k / m + 2 * k ^ 2 - 2) / m := by field_simp; ring
    _ ≤ _ := by
        have : (k + 1) * k / m ≤ 2 := (div_le_iff₀ m0).2 (by linarith [sq_nonneg (k - 1)])
        exact div_le_div_of_nonneg_right (by linarith) m0.le

/-- **Theorem 3.3(b).** -/
theorem error_le (large : 12 ≤ ℓ) : S.protocol.error ≤ 2 * (leaves ℓ : ℝ) ^ 2 / 2 ^ ℓ := by
  refine le_trans ?_ (S.pr_abort_le large)
  rw [Protocol.error_eq, execution_eq, Law.pr_bind, ← zero_add (S.runs.pr _)]
  refine Law.ex_le_add_pr _ le_rfl (fun _ => Law.pr_le_one ..) fun r ok => ?_
  obtain ⟨bob, alice⟩ := not_or.1 ok
  simp [Law.pr_pure, bob, alice, protocol, Run.solve_eq, Run.key]

end QuantumMerkle.Setup
