import DecodingToLWE.Samples.Reductions
import DecodingToLWE.SmallErrors.Statement

/-! # Proposition 11.1 as the last steps use it

It is restated with one bound `K`, and then for the case without error-free samples, in which all samples are alike. -/

namespace DecodingToLWE
open Complexity Cryptography Filter Matrix
variable {𝒜 : Attackers} {ε : ℝ}

theorem SmallErrorsAreHard.forPolynomials (h : SmallErrorsAreHard 𝒜) (hε : 0 < ε) : ForPolynomials fun n K =>
    ∀ J : ℕ, 2 ^ J ≤ (n : ℝ) ^ (1 / 2 - ε) → ∃ χ : Law ℕ, (∀ i, χ.pr (i ≤ ·) ≤ ((n : ℝ) ^ (-ε)) ^ i) ∧
      ∀ m w l : ℕ, m ≤ K → (n : ℝ) ^ ε ≤ w → 2 * w ≤ n → l ≤ (n : ℝ) ^ (1 - ε) →
        𝒜.DecisionHard (regularLWEWith (q := 2 ^ J) (χ.map Nat.cast) n m w l) K (1 / K) := .of_forall fun c => by
  obtain ⟨χ, h⟩ := h ε hε
  filter_upwards [h c] with n h K pos le J hJ
  exact ⟨χ n J, (h J hJ).1, fun m w l hm many few hl =>
    Attackers.Indist.mono ((h J hJ).2 m w l (hm.trans le) many few hl) le (one_div_nat_le pos le)⟩

/-- LWE with a regular secret and no error-free samples. -/
theorem cannotLearn_regular {q n w K : ℕ} [NeZero q] {ψ : Law (ZMod q)} (bounds : Bounds K q n)
    (h : ∀ m ≤ K ^ 50, 𝒜.DecisionHard (regularLWEWith ψ n m w 0) (K ^ 50) (1 / (K ^ 50 : ℕ))) :
    𝒜.CannotLearn (regular (ZMod q) n w) (plusError ψ) K := fun m hm => by
  have ⟨_, _, _, _⟩ := bounds
  have wires : IsProj fun s : Matrix (Fin m ⊕ Fin 0) (Fin n) (ZMod q) × (Fin m ⊕ Fin 0 → ZMod q) =>
      (s.1.submatrix Sum.inl id, fun i => s.2 (.inl i)) := by fun_prop
  have vectors : law (fun (y : Fin m ⊕ Fin 0 → ZMod q) i => y (.inl i)) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun (y : Fin m ⊕ Fin 0 → ZMod q) i => y (.inl i)) fun _ _ => rfl)
      fun y => ⟨Sum.elim y 0, rfl⟩
  have matrices : law (fun A : Matrix (Fin m ⊕ Fin 0) (Fin n) (ZMod q) => A.submatrix Sum.inl id) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun A : Matrix (Fin m ⊕ Fin 0) (Fin n) (ZMod q) => A.submatrix Sum.inl id)
      fun _ _ => rfl) fun A => ⟨Sum.elim A 0, rfl⟩
  rw [real_system, unrelated_system, ← matrices, ← vectors]
  exact (Attackers.Indist.map_proj (h m (by poly)) wires (by simp only [len_prod, len_matrix, len_fun, len_zmod]; poly)).mono
    le_rfl (one_div_nat_le (by omega) (by poly))

/-- The secret may have as few as ⌈n ^ ε⌉ ones. -/
theorem ForPolynomials.few_blocks (hε : 0 < ε) (small : ε < 1) : ForPolynomials fun n _ => 2 * ⌈(n : ℝ) ^ ε⌉₊ ≤ n :=
  .of_eventually (by growth)

/-- LWE with such a secret and small errors. -/
theorem SmallErrorsAreHard.sparse_secret (h : SmallErrorsAreHard 𝒜) (hε : 0 < ε) (small : ε < 1) : ForPolynomials fun n K =>
    ∀ J : ℕ, 2 ^ J ≤ (n : ℝ) ^ (1 / 2 - ε) → ∃ χ : Law ℕ, (∀ i, χ.pr (i ≤ ·) ≤ ((n : ℝ) ^ (-ε)) ^ i) ∧
      𝒜.CannotLearn (regular (ZMod (2 ^ J)) n ⌈(n : ℝ) ^ ε⌉₊) (plusError (χ.map Nat.cast)) K := by
  for_polynomials [(h.forPolynomials hε).pow 50, .few_blocks hε small, .small_modulus (1 / 2 - ε)] with n K h few bounds J hJ
  obtain ⟨χ, tail, hard⟩ := h J hJ
  exact ⟨χ, tail, cannotLearn_regular (bounds J hJ).2 fun m hm =>
    hard m _ 0 hm (Nat.le_ceil _) few (by rw [Nat.cast_zero]; positivity)⟩

end DecodingToLWE
