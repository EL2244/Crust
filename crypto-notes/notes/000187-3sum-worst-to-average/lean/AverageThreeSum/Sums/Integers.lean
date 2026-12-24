import AverageThreeSum.Models

/-!
# A solver for integers is a solver for residues

A uniform integer in `[-W, W]` is a uniform residue modulo `2 W + 1`, and an integer zero is a zero modulo `2 W + 1`.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

section
variable {W n : ℕ}

/-- The representative of a residue that lies in `[-W, W]`. -/
def centred (z : ZMod (2 * W + 1)) : Bounded W := ⟨z.valMinAbs, abs_le.2 (by have := z.natAbs_valMinAbs_le; omega)⟩

theorem centred_bijective : Function.Bijective (centred (W := W)) :=
  ⟨fun _ _ same => ZMod.injective_valMinAbs (congrArg Subtype.val same), fun v =>
    have := abs_le.1 v.2
    ⟨v.val, Subtype.ext ((ZMod.valMinAbs_spec (v.val : ZMod (2 * W + 1)) v).2 ⟨rfl, by omega, by omega⟩)⟩⟩

theorem findsSolution_le_centred (A : (Fin n → Bounded W) → Law (Option (Triple n))) :
    findsSolution (integerSum W n) (unif _) A ≤
      findsSolution (tripleSum (ZMod (2 * W + 1)) n) (unif _) fun h => A fun u => centred (h u) := by
  rw [findsSolution, ← ex_unif_comp (law_pi_unif fun _ : Fin n => law_bijective (centred_bijective (W := W)))]
  refine Law.ex_mono _ fun h => Law.pr_mono _ fun answer ⟨I, found, zero⟩ => ⟨I, found, ?_⟩
  simpa only [integerSum, tripleSum, Int.cast_sum, centred, ZMod.coe_valMinAbs, Int.cast_zero] using
    congrArg (Int.cast : ℤ → ZMod (2 * W + 1)) zero

end

/-- Replace each residue by its representative, and call the solver. -/
theorem Cost.AtMost.modulo {cost : Cost} {ϑ ϑ' x x' : ℝ} {A : ∀ n, (Fin n → Bounded (n ^ 3)) → Law (Option (Triple n))}
    (cheap : cost.AtMost A ϑ) (linear : 1 ≤ ϑ) (slower : ϑ < ϑ') (weaker : x < x') :
    ∃ B : ∀ n, (Fin n → ZMod (2 * n ^ 3 + 1)) → Law (Option (Triple n)), cost.AtMost B ϑ' ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-x) ≤ findsSolution (integerSum (n ^ 3) n) (unif _) (A n) →
        (n : ℝ) ^ (-x') ≤ findsSolution (tripleSum _ n) (unif _) (B n) := by
  let _ := Scale.polynomial
  obtain ⟨_, _, -⟩ := cost.exists_model_knowing Grows.length .self Grows.length
  obtain ⟨a, above, below⟩ := exists_between slower
  have := Grows.length
  have solver := (cheap.callable (by linarith) above).samples.call
    (fun n (h : Fin n → ZMod (2 * n ^ 3 + 1)) u => centred (h u))
    (by simp only [centred, ZMod.valMinAbs_def_pos]; locality)
  obtain ⟨B, ε, cheap, small, close⟩ := cost.exists_close solver below
  have absorbs : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ (-x') ≤ (n : ℝ) ^ (-x) := eventually_mul_rpow_le 2 (neg_lt_neg weaker)
  refine ⟨B, cheap, ?_⟩
  filter_upwards [small x', absorbs] with n (small : ε n ≤ (n : ℝ) ^ (-x')) absorbs solves
  have near := (unif (Fin n → ZMod (2 * n ^ 3 + 1))).ex_mono fun h =>
    (close n h).pr_le fun answer => ∃ I ∈ answer, tripleSum _ n h I = 0
  rw [Law.ex_add, Law.ex_const] at near
  have := solves.trans ((findsSolution_le_centred (A n)).trans near)
  show _ ≤ Law.ex _ _
  linarith

theorem Reduces.of_modulo {cost : Cost} {Q : ℕ → Problem} {τ ϑ ϑ' x x' ι : ℝ}
    (h : Reduces cost Q τ (fun n => search (tripleSum (ZMod (2 * n ^ 3 + 1)) n)) ϑ' x' ι) (pos : 0 < ι)
    (linear : 1 ≤ ϑ) (slower : ϑ < ϑ') (weaker : x < x') : Reduces cost Q τ randomThreeSum ϑ x ι := by
  intro A cheap
  obtain ⟨A', cheap', works⟩ := Cost.AtMost.modulo (A := A) cheap linear slower weaker
  obtain ⟨B, fast, correct⟩ := h A' cheap'
  refine ⟨B, fast, ?_⟩
  filter_upwards [correct, (tendsto_floor_rpow pos).eventually works] with N correct works
  exact fun solves => correct (works solves)

end AverageThreeSum
