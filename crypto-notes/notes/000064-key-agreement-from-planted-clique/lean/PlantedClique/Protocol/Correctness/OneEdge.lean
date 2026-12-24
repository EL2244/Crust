import PlantedClique.Protocol.Correctness.AllRounds
import PlantedClique.Protocol.Correctness.Opening

/-!
# Alice's sign on one edge (Proposition 9.6, Step 3)

The first value has a mean proportional to θ ⟨φ, ψ⟩, and the rounds pass it on up to the defect of the first state.
Step 2 does not bound this defect directly, because Bob's reply depends on Alice's secret. But it applies after the
blind opening, and the true opening makes nothing more than about twice as likely.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Finset
open scoped Matrix

variable (L : Params) {φ ψ : L.Cell → ℝ} {θ : ℝ}

/-! ## The defect of the first state -/

namespace Typical

variable {L}

/-- In the blind opening Bob reads the sum of two noise vectors of width `s`. -/
theorem overheard_small (h : L.Typical φ ψ θ) :
    L.Overwhelming 2 (unif L.Cover) fun cover => ∀ i, |L.overheard ψ cover i| ≤ 2 * L.ℓ * L.s := by
  have around : Around ((noise L.K' (L.Dim (L.R + 1) × L.Cell)).map (mat · *ᵥ ψ)) 0 ((L.s : ℝ) ^ 2) := by
    simpa only [mat_zero, Matrix.zero_mulVec, one_mul, h.length] using
      (around_noise (K := L.K') (I := L.Dim (L.R + 1) × L.Cell)).mat_mulVec ψ
  have small : L.Overwhelming 1 (unif L.First) fun ε => ∀ i, |(mat (rowSum ε) *ᵥ ψ) i| ≤ L.ℓ * L.s := .of_pr_le <|
    (L.pr_large_entry_le around (by positivity) (by linarith [sq_nonneg (L.s : ℝ)])).trans (by crude)
  rw [← unif_prod_unif]
  refine ((L.modest_of_uniform le_rfl (Law.prod_map_fst _ _)).and (small.of_map (Law.prod_map_snd _ _))).mono ?_
  rintro ⟨z, ε⟩ ⟨hz, hε⟩ i
  calc |L.overheard ψ (z, ε) i| ≤ |L.s * rowSum z i| + |(mat (rowSum ε) *ᵥ ψ) i| := abs_add_le _ _
    _ ≤ L.s * L.ℓ + L.ℓ * L.s := by rw [abs_mul, Nat.abs_cast]; gcongr; exacts [hz i, hε i]
    _ = 2 * L.ℓ * L.s := by ring

/-- So his reply has small means, and is almost always calm. -/
theorem ready_reply (h : L.Typical φ ψ θ) : L.Ready ((unif L.Cover).bind fun cover =>
    (L.fresh L.R).bind fun bob => (L.reply θ bob.2 (L.overheard ψ cover)).map (·, bob.1)) where
  calm := by
    refine h.overheard_small.bind (k := 2) fun cover small => ?_
    refine (Overwhelming.of_pr_le (L.pr_copy_not_modest L.R.le_succ)).bind (k := 1) fun bob hd => ?_
    refine .map (L.signs_calm le_rfl fun q => ?_)
    simpa only [Pi.smul_apply, smul_eq_mul, outer, mul_assoc] using L.abs_reply_mean_le h.strength hd q.1 (small q.2)
  listener := by
    simp only [Law.bind_map, Law.map_map, Law.map_const, Law.bind_const]
    exact L.fresh_map_fst _

/-- So the first state has a small defect after the blind opening, and hence after the true one. -/
theorem ex_defect_le (h : L.Typical φ ψ θ) : ((L.opening φ ψ θ).ex fun o => L.defect o.2) ≤ 1 / (L.m : ℝ) ^ 47 := by
  have blind : ((L.blindOpening φ ψ θ).map Prod.snd).ex L.defect ≤ 2 * L.p * (1 / (L.m : ℝ) ^ 51) := by
    have rounds : (L.R + 1 : ℝ) = 2 * L.p := by exact_mod_cast L.R_add_one
    simpa only [meanDefect, blindOpening, Law.ex_bind, Law.ex_map, Law.ex_const, rounds, ← L.fresh_map_fst (L.R + 1)]
      using h.ready_reply.meanDefect_le le_rfl
  -- After the true opening, each of the two secrets is still uniform.
  let state := (L.opening φ ψ θ).map Prod.snd
  have alice : state.map (·.2.1) = unif _ := Law.ext' fun _ => by simp [state, opening, fresh]
  have bob : state.map (·.2.2) = unif _ := Law.ext' fun _ => by simp [state, opening, fresh]
  have modest := (L.modest_of_uniform le_rfl alice).and (L.modest_of_uniform L.R.le_succ bob)
  calc state.ex L.defect ≤ _ := L.ex_defect_le_of_below le_rfl ((L.opening_below_blind h).map _) zero_le_two modest
    _ ≤ 2 * (2 * L.p * (1 / (L.m : ℝ) ^ 51)) + (L.m : ℝ) ^ 7 * (1 / (L.m : ℝ) ^ 55) + 1 / (L.m : ℝ) ^ 70 := by gcongr
    _ ≤ 1 / (L.m : ℝ) ^ 47 := by crude

end Typical

/-! ## The mean of Alice's sign -/

/-- The mean of Alice's sign for an edge. -/
def edgeMean (φ ψ : L.Cell → ℝ) (θ : ℝ) : ℝ := (L.edge φ ψ θ).ex fun o => sgn o.2

theorem abs_edgeMean_le (φ ψ : L.Cell → ℝ) (θ : ℝ) : |L.edgeMean φ ψ θ| ≤ 1 :=
  Law.abs_ex_le_const _ fun _ => (abs_sgn _).le

/-- The paper's Γ: the factor between θ ⟨φ, ψ⟩ and that mean. -/
def edgeGain : ℝ := L.kept L.R / L.ν * L.openingGain

/-- An edge loses a fixed power of `n`, however large the pattern is. -/
theorem le_edgeGain : 1 / (L.n : ℝ) ^ 14 ≤ L.edgeGain := by
  have root : 1 ≤ √L.n := Real.one_le_sqrt.2 L.one_le_n
  have rounds : ((L.ν : ℝ) ^ 3) ^ (L.R + 1) ≤ L.n := by
    exact_mod_cast (pow_mul _ _ _).ge.trans (L.ν_pow_le (by rw [L.R_add_one]; nlinarith only [L.le_p]))
  calc _ = 1 / (L.n * L.n ^ 12 * (√L.n * √L.n)) := by rw [Real.mul_self_sqrt L.n.cast_nonneg]; ring
    _ ≤ 1 / (((L.ν : ℝ) ^ 3) ^ (L.R + 1) * L.n ^ 12 * (√L.n * 1)) := by gcongr
    _ = (1 / (L.ν : ℝ) ^ 3) ^ L.R / L.ν * (1 / (L.ν ^ 2 * L.n ^ 12 * √L.n)) := by rw [one_div_pow, pow_succ]; field_simp
    _ ≤ L.edgeGain := by grw [edgeGain, openingGain_eq, L.le_kept le_rfl]

theorem abs_edgeGain_le : |L.edgeGain| ≤ 1 / L.ν := by
  grw [edgeGain, abs_mul, abs_div, Nat.abs_cast, L.abs_kept_le le_rfl, L.abs_openingGain_le, mul_one]

/-- **Equation (9.2).** Alice's sign for an edge has nearly the mean Γ θ ⟨φ, ψ⟩. -/
theorem Typical.abs_edgeMean_sub_le {L : Params} {φ ψ : L.Cell → ℝ} (h : L.Typical φ ψ θ) :
    |L.edgeMean φ ψ θ - L.edgeGain * (θ * φ ⬝ᵥ ψ)| ≤ 1 / (L.m : ℝ) ^ 46 := by
  let passedOn := (L.opening φ ψ θ).ex fun o => L.kept L.R / L.ν * L.value o.2
  have rounds : |L.edgeMean φ ψ θ - passedOn| ≤ 1 / (L.m : ℝ) ^ 47 := by
    have sign : L.edgeMean φ ψ θ = (L.opening φ ψ θ).ex fun o => L.meanSign o.2 := by
      simp only [edgeMean, edge, finish, meanSign, Law.ex_bind, Law.ex_map, ex_randomSign_sgn]
    exact sign ▸ (Law.abs_ex_sub_le _ fun _ => le_rfl).trans (by simpa only [defect] using h.ex_defect_le)
  have start : |passedOn - L.edgeGain * (θ * φ ⬝ᵥ ψ)| ≤ 1 / (L.m : ℝ) ^ 47 := by
    simp only [passedOn, Law.ex_const_mul]
    rw [edgeGain, mul_assoc, ← mul_sub]
    crude [h.abs_ex_first_value_sub_le, L.abs_kept_le le_rfl]
  exact ((abs_sub_le _ passedOn _).trans (add_le_add rounds start)).trans (by crude)

end PlantedClique.Params
