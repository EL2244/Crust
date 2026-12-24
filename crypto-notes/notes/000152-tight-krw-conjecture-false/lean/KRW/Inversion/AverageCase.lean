import KRW.Inversion.Basic
import KRW.Formulas.Indistinguishable
import KRW.Formulas.Amplification

/-! # Inversion is as hard on average as in the worst case (Lemma 9.7) -/

noncomputable section

namespace KRW

open Complexity Matrix Measure

variable {l : ℕ}

/-- The random self-reduction, with coins `ρ = (U', b', y')`: it maps `(U, b, y)` to `(U U', (b + b' U) U', y + U y')`. -/
def rerandomize (τ ρ : Triple l) : Triple l :=
  (⟨τ.1.1 * ρ.1.1, τ.1.2.mul ρ.1.2⟩, (τ.2.1 + ρ.2.1 ᵥ* τ.1.1) ᵥ* ρ.1.1, τ.2.2 + τ.1.1 *ᵥ ρ.2.2)

/-- The amount by which the self-reduction changes the answer. -/
def answerShift (τ ρ : Triple l) : F2 := ρ.2.1 ⬝ᵥ (τ.2.2 + τ.1.1 *ᵥ ρ.2.2) + τ.2.1 ⬝ᵥ ρ.2.2

theorem invert_rerandomize (τ ρ : Triple l) : invert (rerandomize τ ρ) = invert τ + answerShift τ ρ := by
  simp only [invert, rerandomize, answerShift, Matrix.mul_inv_rev, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    UT.mul_inv, UT.inv_mul, Matrix.one_mul, one_mulVec, add_dotProduct, mulVec_add, dotProduct_add]
  ring

theorem law_rerandomize (τ : Triple l) : law (rerandomize τ) = unif (Triple l) := by
  refine law_bijective (Finite.injective_iff_bijective.1 ?_)
  obtain ⟨U, b, y⟩ := τ
  rintro ⟨V, c, z⟩ ⟨V', c', z'⟩ h
  simp only [rerandomize, Prod.mk.injEq, Subtype.mk.injEq, add_right_inj] at h
  obtain rfl : V = V' := Subtype.ext (by simpa [← Matrix.mul_assoc] using congrArg (U.1⁻¹ * ·) h.1)
  have hc : c ᵥ* U.1 = c' ᵥ* U.1 := by simpa [vecMul_vecMul] using congrArg (· ᵥ* V.1⁻¹) h.2.1
  obtain rfl : c = c' := by simpa [vecMul_vecMul] using congrArg (· ᵥ* U.1⁻¹) hc
  obtain rfl : z = z' := by simpa [mulVec_mulVec] using congrArg (U.1⁻¹ *ᵥ ·) h.2.2
  rfl

theorem computes_rerandomize (M : Measure) (ρ : Triple l) :
    M.Computes (4 * lg l + 10) (rerandomize · ρ) ∧ M.Computes (4 * lg l + 10) (answerShift · ρ) := by
  have dim : lg (Fintype.card (Fin l)) ≤ lg l := by simp
  have := lg_nonneg l
  have U : M.Computes 0 fun τ : Triple l => τ.1.1 := .proj (isProj_val IsProj.id.fst)
  have b {d : ℝ} (hd : 0 ≤ d) : M.Computes d fun τ : Triple l => τ.2.1 := .mono .proj hd
  have y {d : ℝ} (hd : 0 ≤ d) : M.Computes d fun τ : Triple l => τ.2.2 := .mono .proj hd
  have bU := Computes.vecMul dim (.const le_rfl ρ.2.1) U
  have Uy := U.mulVec dim (.const le_rfl ρ.2.2)
  have newU := (U.matMul dim (.const le_rfl ρ.1.1)).mono (d' := 4 * lg l + 10) (by linarith)
  have newb := ((b bU.nonneg).add bU).vecMul dim (.const (by linarith) ρ.1.1)
  have newy := (y Uy.nonneg).add Uy
  refine ⟨.prod ⟨newU.nonneg, newU.bit⟩ (.prod (newb.mono (by linarith)) (newy.mono (by linarith))), ?_⟩
  exact ((Computes.dotProduct dim (.const newy.nonneg ρ.2.1) newy).add
    ((b newy.nonneg).dotProduct dim (.const newy.nonneg ρ.2.2))).mono (by linarith)

/-- A test `p` for right answers gives a guess for any instance `τ`: rerandomize it, and try a random answer. -/
def guessAnswer (p : Triple l × F2 → Prop) : Law (Triple l → Prop) :=
  (unif (Triple l)).bind fun ρ => (unif F2).map fun β τ => p (rerandomize τ ρ, β) ↔ answerShift τ ρ + β = 1

theorem pr_guessAnswer (p : Triple l × F2 → Prop) (τ : Triple l) : ((guessAnswer p).pr fun q => q τ ↔ invert τ = 1) =
    (1 + (law fun τ => (τ, invert τ)).pr p - (law fun τ => (τ, invert τ + 1)).pr p) / 2 := by
  classical
  rw [pr_law, pr_law, ← pr_unif_comp (law_rerandomize τ), ← pr_unif_comp (law_rerandomize τ) fun τ => p (τ, invert τ + 1),
    Law.pr_eq (unif _), Law.pr_eq (unif _), add_sub_assoc, ← Law.ex_sub]
  conv_rhs => rw [add_div, ← Law.ex_div_const, ← (unif (Triple l)).ex_const (1 / 2), ← Law.ex_add]
  rw [guessAnswer, Law.pr_bind]
  refine Law.ex_congr _ fun ρ => ?_
  rw [Law.pr_map, Law.pr_eq, ex_unif_F2, invert_rerandomize]
  have two : (1 + 1 : F2) = 0 := rfl
  rcases F2.eq_zero_or_one (invert τ) with h | h <;> rcases F2.eq_zero_or_one (answerShift τ ρ) with h' | h' <;>
    by_cases p0 : p (rerandomize τ ρ, 0) <;> by_cases p1 : p (rerandomize τ ρ, 1) <;> simp [h, h', two, p0, p1] <;> norm_num

theorem card_triple_le : Nat.card (Triple l) ≤ 2 ^ (l * l + (l + l)) := by
  simpa using Nat.card_le_card_of_injective (write (α := Triple l)) (Function.LeftInverse.injective read_write)

/-- **Lemma 9.7 and Corollary 9.8.** Given a random instance of inversion, a formula that is a little cheaper than `Δ` cannot
tell the right answer from the wrong one. -/
theorem invert_indist : ∃ C : ℕ, ∀ (M : Measure) (u s : ℕ), 2 ≤ s →
    M.Indist (Δ M u - C * (u + lg s)) (1 / s) (law fun τ : Triple (2 ^ u) => (τ, invert τ))
      (law fun τ : Triple (2 ^ u) => (τ, invert τ + 1)) := by
  obtain ⟨C, amplify⟩ := amplification
  refine ⟨2 * C + 13, fun M u s hs p hp => ?_⟩
  by_contra! advantage
  have l1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  have large : s * 2 ≤ (2 ^ u * s) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have bias : 1 / (((2 ^ u * s) ^ 2 : ℕ) : ℝ) ≤ 1 / s / 2 := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast large)
  have few : Nat.card (Triple (2 ^ u)) ≤ 2 ^ (2 ^ u * s) ^ 2 :=
    card_triple_le.trans (Nat.pow_le_pow_right two_pos
      (le_trans (by nlinarith) (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hs) 2)))
  -- The guess is cheap, and usually right on every instance. So inversion would cost less than it does.
  have cheap : ∀ q ∈ (guessAnswer p).support,
      M.Decides (Δ M u - (2 * C + 13 : ℕ) * (u + lg s) + (4 * lg (2 ^ u) + 10) + 2) q := by
    simp only [guessAnswer, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨ρ, -, β, -, rfl⟩
    obtain ⟨move, shift⟩ := computes_rerandomize M ρ
    exact (hp.comp (move.prod (.const move.nonneg β))).iff ((shift.add_const β).eq_one.mono (by linarith [hp.nonneg]))
  have := Δ_le_iff.2 (amplify M _ _ id _ (guessAnswer p) _ _ (by omega) few cheap fun τ => by
    simp only [id, forall_eq, pr_guessAnswer]
    linarith)
  rw [lg_pow (2 ^ u * s), lg_mul (by omega) (by omega), lg_two_pow] at this
  push_cast at this
  linarith [one_le_lg hs, u.cast_nonneg (α := ℝ)]

end KRW
