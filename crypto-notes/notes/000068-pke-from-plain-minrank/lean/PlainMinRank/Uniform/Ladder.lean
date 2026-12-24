import PlainMinRank.Uniform.Garble

/-!
# Reducing the second inner dimension (Proposition 11.6)

The factor `Y` in the noise `L R j + Y j X` is uniform, so the families of a short noisy relation can be substituted for it. The
secret combination of the results then has the thinner factor of that relation in place of `Y`. Garbling makes the public families
uniform again, and the round can be repeated.
-/

namespace PlainMinRank.Uniform
open Complexity Matrix Noise Tests

variable {𝒟 : Tests} {ε : ℝ} {p m b b' K k k' a a' w w' : ℕ}

/-- The start of the ladder: noise of full rank is uniform. -/
theorem Unif.full_rank (hε : 0 ≤ ε) : Unif 𝒟 ε .yUniform p m b K a m := by
  refine ⟨unif _, ⟨Unit, .pure (), fun _ => unif _, fun _ => ⟨0, 0, 1, ?_⟩, rfl⟩, .of_unif hε⟩
  unfold plus withRight
  same_law Y
  exact funext fun j => by simp

/-- The design step of one round. The second inner dimension falls from `w` to that of the relation, at the price of a factor
`k + 1` in the number of public families and in the number of members. -/
theorem Unif.substitute (h : Unif 𝒟 ε .yUniform p m b' K a w) (relation : 𝒟.FloodedRelation ε p w b k a' w')
    (members : (k + 1) * b ≤ b') (short : k ≤ k') : Input 𝒟 (4 * ε) .yUniform p m b (K * (k + 1)) k' (a + a') w' := by
  obtain ⟨_, ⟨Ω, μ, f, fixed, rfl⟩, hides⟩ := h
  choose L R X hf using fixed
  obtain rfl := funext hf
  obtain ⟨Ω', μ', Z, ψ, L', R', X', near, eq⟩ := relation
  -- The members are divided into one part for each family of the relation.
  obtain ⟨e⟩ : Nonempty (Option (Fin k) × Fin b ↪ Fin b') := Function.Embedding.nonempty_of_card_le (by simpa using members)
  let parts (n : ℕ) : (Fin b' → Mat p n) →+ (Option (Fin k) → Fin b → Mat p n) := .mk' (fun E g j => E (e (g, j))) fun _ _ => rfl
  have onto (n) : Function.Surjective (parts n) := fun E =>
    ⟨Function.extend e E.uncurry 0, funext fun g => funext fun j => e.injective.extend_apply _ _ (g, j)⟩
  -- In each part, one family of the relation is substituted for the uniform factor `Y`.
  let E (ω : Ω × Ω' × (Fin b → Mat p w')) (g : Option (Fin k)) (j : Fin b) : Mat p m :=
    L ω.1 * R ω.1 (e (g, j)) + g.elim (Z ω.2.1 ω.2.2).2 (Z ω.2.1 ω.2.2).1 j * X ω.1
  have substituted : 𝒟.HidesCode (ε + ε) K ((μ.prod (μ'.prod (unif _))).map E) := by
    have listed := near.unif_map (fun z (g : Option (Fin k)) => g.elim z.2 z.1)
      (fun I => ⟨(fun g => I (some g), I none), funext fun g => by cases g <;> rfl⟩)
      (.pi fun g => by cases g <;> dsimp only [Option.elim] <;> affine)
    refine (hides.image _ (onto m)).of_near
      ((listed.process μ fun ω I g j => L ω * R ω (e (g, j)) + I g j * X ω).congr rfl ?_)
    rw [← law_of_surjective _ (onto w)]
    rfl
  -- The secret combination of the parts is a compression family with the following factors.
  have join : Fin (a + a') ≃ Fin a ⊕ Fin a' := finSumFinEquiv.symm
  have thinner := Kind.holds_yUniform (μ.prod μ') (fun ω => ((L ω.1).fromCols (L' ω.2)).submatrix id join)
    (fun ω j => ((R ω.1 (e (none, j)) + codeword (fun g => R ω.1 (e (some g, j))) (ψ ω.2)).fromRows
      (R' ω.2 j * X ω.1)).submatrix join id) fun ω => X' ω.2 * X ω.1
  refine .of (input_of_parts substituted (fun ω => ψ ω.2.1) (by simpa using short)) (by linarith) (by simp) thinner
    (.of_eq (by linarith [near.nonneg]) ?_)
  unfold plus withRight
  same_law ω ω' Y
  funext j
  simp only [E, Option.elim, eq, submatrix_mul_equiv, fromCols_mul_fromRows, submatrix_id_id, codeword, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib, Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  cancel_pairs

variable {l : Filter Scale} [Regime l] {W o g δ Θ : ℕ}

/-- The design step, with a relation that takes the second inner dimension from `q ^ w` to `q ^ w'`. -/
theorem Hidden.substitute (h : Hidden l .yUniform p m (b + (w - w' + o + 1)) K a w) (relations : HasRelations l W o g)
    (fits : p ≤ W ∧ w ≤ W ∧ b ≤ W ∧ o ≤ w' ∧ w' ≤ w ∧ o ≤ p ∧ b + o ≤ p + w' ∧ p ≤ a + g ∧ w - w' + o ≤ k) :
    HasInputs l .yUniform p m b (K + (w - w' + o + 1)) k (a + 1) w' := by
  refine Regime.absorb 1 ?_
  filter_upwards [h, Regime.large (l := l) 16, Regime.pos l,
    relations p w b w' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] with s h hq hε relation
  have spare (x y : ℕ) (h : x < y) := sixteen_mul_pow_le hq h
  have length : s.q ^ (w - w' + o) + 1 ≤ s.q ^ (w - w' + o + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  refine (h.substitute relation ?_ (Nat.pow_le_pow_right (by omega) (by omega))).mono ?_ ?_ ?_
  · rw [pow_add _ b, mul_comm]
    gcongr
  · linarith only [sixteen_mul_le hq hε, hε]
  · rw [pow_add _ K]
    gcongr
  · have := spare a (a + 1) (by omega)
    have := spare (p - g) (a + 1) (by omega)
    omega

/-- **Proposition 11.6.** After `J` rounds, each of which divides the second inner dimension by up to `q ^ δ`, there are about
`m / w` public families. The large overhead `Θ` of a garbling is paid only once, and only the small overhead `o` accumulates. -/
theorem Standing.ladder (h : Standing l W o g (δ + o + 2) Θ) (J : ℕ) {b w : ℕ} (reach : m ≤ w + J * δ)
    (fits : p ≤ W ∧ m ≤ W ∧ b + (m - w) + J * (o + 4) ≤ W ∧ Θ + o + 2 ≤ w ∧ Θ + o ≤ p ∧ b + J * (o + 4) + Θ + o + 2 ≤ p + w) :
    Hidden l .yUniform p m b (m - w + Θ + 3 + J * (o + 4)) (p - g + 3 * J) w := by
  have full {b K a w} (le : m ≤ w) : Hidden l .yUniform p m b K a w := by
    filter_upwards [Regime.large (l := l) 1, Regime.pos l] with s hq hε
    exact (Unif.full_rank hε.le).mono le_rfl le_rfl le_rfl (Nat.pow_le_pow_right hq le)
  induction J generalizing b w with
  | zero => exact full (by omega)
  | succ J ih =>
    rcases le_total m w with le | le
    · exact full le
    rw [Nat.succ_mul] at reach fits ⊢
    have before := ih (b := b + (min m (w + δ) - (w - 2) + o + 1)) (w := min m (w + δ)) (by omega) (by omega)
    exact h.garble (before.substitute h.short (by omega))

end PlainMinRank.Uniform
