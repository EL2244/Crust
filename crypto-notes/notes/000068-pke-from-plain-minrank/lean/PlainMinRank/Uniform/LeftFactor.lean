import PlainMinRank.Uniform.Garble
import PlainMinRank.Uniform.Absorb

/-!
# Making the factor `R` uniform (Lemma 12.1)

Adding `L` times uniform matrices would do it, but `L` is secret. So random combinations `L T` of its columns are first hidden by
a short pad on single matrices. Once the secret of that pad is cancelled, what multiplies the uniform matrices is `E + L T`, where
`E` is the noise of the pad, and the column space of this matrix contains that of `L`.
-/

namespace PlainMinRank.Uniform
open Complexity Matrix Noise Tests

variable {𝒟 : Tests} {ε : ℝ} {p m b K k a c r w : ℕ}

/-- A noisy relation on families with one member is a pad on matrices. -/
theorem pad_of_relation (h : 𝒟.FloodedRelation ε c p 1 k a w) : 𝒟.Pad (2 * ε) k {E : Mat p c | E.rank ≤ a + w} := by
  obtain ⟨P, near, eq⟩ := noisyRelation h
  have pad := Pad.of (Pseudorandom.snd (Y := Prod.fst) (Z := Prod.snd) (pseudorandom_unit_iff.2 near)) (fun Z => Z.1)
    (Fintype.card_fin k).le eq
  refine pad.image (.mk' (fun E => (E 0)ᵀ) fun _ _ => rfl) (fun E => ⟨fun _ => Eᵀ, rfl⟩) ?_
  rintro _ ⟨α, β, rfl⟩
  exact (rank_transpose (α.1 * β.1 0 + β.2 0 * α.2)).trans_le ((rank_add_le _ _).trans
    (add_le_add (rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩) (rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩)))

/-- The design step of Lemma 12.1. -/
theorem Unif.flood (h : Unif 𝒟 ε .yUniform p m b K a w) (pad : 𝒟.Pad (2 * ε) k {E : Mat p c | E.rank ≤ r})
    (rare : 2 ^ (a + r) / 2 ^ c ≤ ε) : Input 𝒟 (5 * ε) .ryUniform p m b K k c w := by
  obtain ⟨_, ⟨Ω, μ, f, fixed, rfl⟩, hides⟩ := h
  choose L R X hf using fixed
  obtain rfl := funext hf
  obtain ⟨Ω', μ', F, ψ, E, low, pad⟩ := pad
  -- Add the padded `L T` times uniform matrices, and publish the pad's public matrices times the same matrices.
  have input := input_of_addition (μ := μ.prod (unif (Fin b → Mat p w))) (μ' := (unif (Mat a c × (Fin b → Mat c m))).prod μ')
    (E := fun ω j => L ω.1 * R ω.1 j + ω.2 j * X ω.1) hides (fun ω' e j => F ω'.2 e * ω'.1.2 j)
    (fun ω ω' j => (codeword (F ω'.2) (ψ ω'.2) + E ω'.2 + L ω.1 * ω'.1.1) * ω'.1.2 j) (fun _ ω' => ψ ω'.2) (Fintype.card_fin k).le
    fun ω => Near.bind (unif (Mat a c × (Fin b → Mat c m))) fun x _ =>
      (pad.add (σ' := F) (fun _ => L ω.1 * x.1) fun _ => rfl).replace fun ω' U => (fun e j => F ω' e * x.2 j, fun j => U * x.2 j)
  refine .of input (by linarith) (Fintype.card_fin K).le
    (Kind.holds_ryUniform (μ.prod (μ'.prod (unif (Mat a c)))) (fun ω => E ω.2.1 + L ω.1 * ω.2.2) fun ω => X ω.1) ?_
  -- Almost always, the old term `L R j` only shifts the uniform matrices.
  have absorbed (ω ω') : 𝒟.Near (0 + ε) ((unif (Mat a c)).bind fun T => plus (withLeft (E ω' + L ω * T)) (withRight (X ω)))
      ((unif (Mat a c)).bind fun T => plus (law fun (Υ : Fin b → Mat c m) j => (E ω' + L ω * T) * Υ j + L ω * R ω j)
        (withRight (X ω))) := by
    refine near_bind_mostly le_rfl ((pr_not_absorbs (E ω') (L ω)).trans (le_trans ?_ rare)) fun T ⟨C, hC⟩ => .of_eq le_rfl ?_
    · rw [Fintype.card_fin, Fintype.card_fin]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.add_le_add_left (low ω') a)) (by positivity)
    · rw [withLeft, ← law_comp (law_add_right fun j => C * R ω j)]
      simp only [Pi.add_apply, Matrix.mul_add, ← Matrix.mul_assoc, hC]
  refine ((Near.bind μ fun ω _ => .bind μ' fun ω' _ => absorbed ω ω').congr rfl ?_).mono (by linarith [pad.nonneg])
  unfold plus withRight
  same_law ω ω' T Υ Y
  funext j
  simp only [codeword, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul]
  cancel_pairs

/-- **Lemma 12.1,** up to its garbling. -/
theorem Hidden.flood {l : Filter Scale} [Regime l] {W o g : ℕ} (h : Hidden l .yUniform p m b K a w)
    (relations : HasRelations l W o g) (fits : p + 2 ≤ W ∧ o ≤ a ∧ a ≤ p ∧ 2 ≤ g ∧ p - a + o ≤ k) :
    HasInputs l .ryUniform p m b K k (a + 2) w := by
  refine Regime.absorb 1 ?_
  filter_upwards [h, Regime.large (l := l) 16, Regime.pos l, rarely l,
    relations (a + 2) p 0 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    with s h hq hε rare relation
  have pad := (pad_of_relation relation).mono le_rfl (Nat.pow_le_pow_right (by omega) fits.2.2.2.2) subset_rfl
  refine (h.flood pad (rare _ _ (by omega) ?_)).mono ?_ le_rfl le_rfl
  · have := sixteen_mul_pow_le hq (show a < a + 2 by omega)
    have := sixteen_mul_pow_le hq (show a + 2 - g < a + 2 by omega)
    omega
  · linarith only [sixteen_mul_le hq hε, hε]

end PlainMinRank.Uniform
