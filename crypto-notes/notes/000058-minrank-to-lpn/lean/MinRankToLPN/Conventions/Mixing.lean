import MinRankToLPN.Conventions.Cosets
import Shared.Algebra.Counting.RandomMatrix
import Shared.Probability.RandomLinear

/-!
# Random combinations of equations (Lemma 9.3, for `b₀ = 1`)

The estimation lemma needs a map whose two runs on one uniform input are nearly independent. Ours replaces each block of `q + 2`
equations by one random combination of them.
-/

noncomputable section
namespace MinRankToLPN.Conditioning
open PlainMinRank Submodule

variable {K R J : Type} [Field K] [Fintype K] [AddCommGroup R] [Module K R] [Finite R] [Fintype J] {q : ℕ}

variable (K) in
/-- A uniform combination of the given vectors. -/
def combine (v : Fin q → R) : Law R := coset (span K (Set.range v)) 0

variable (K) in
/-- Combine each block. -/
def mix (v : J → Fin q → R) : Law (J → R) := Law.pi fun j => combine K (v j)

theorem combine_eq : combine K = fun v : Fin q → R => law fun υ : Fin q → K => ∑ c, υ c • v c :=
  funext fun v => by simp only [combine, coset_span, zero_add]

theorem inv_card_pow_le {n : ℕ} (h : q ≤ n) : 1 / (Fintype.card K : ℝ) ^ n ≤ 1 / 2 ^ q :=
  one_div_le_one_div_of_le (by positivity) <| (pow_le_pow_right₀ one_le_two h).trans <|
    pow_le_pow_left₀ zero_le_two (by exact_mod_cast Fintype.one_lt_card (α := K)) n

/-- A combination of random equations is a random equation, and its error is a random combination of their errors. -/
theorem combine_cosets (U : Submodule K R) (x : Fin (q + 2) → R) :
    Close (1 / 2 ^ q) ((Law.pi fun c => coset U (x c)).bind (combine K)) (coset (span K (Set.range x) ⊔ U) 0) := by
  have real : (Law.pi fun c => coset U (x c)).bind (combine K) =
      (unif (Fin (q + 2) → K)).bind fun υ => law fun u : Fin (q + 2) → U => ∑ c, υ c • (x c + u c) := by
    simp only [coset, combine_eq]
    rw [← law_pi_eq_pi]
    exact Law.bind_comm (unif (Fin (q + 2) → U)) _ _
  have ideal : coset (span K (Set.range x) ⊔ U) 0 = (unif (Fin (q + 2) → K)).bind fun υ => coset U (∑ c, υ c • x c) := by
    rw [← coset_bind, ← combine, combine_eq]
    rfl
  rw [real, ideal]
  refine (Close.of_bad _ (bad := (· = 0)) fun υ ne => ?_).mono ?_
  · rw [coset, ← law_comp (law_sum_smul (V := U) ne)]
    exact law_congr fun u => by simp [Finset.sum_add_distrib]
  · refine (mass_unif (0 : Fin (q + 2) → K)).trans_le ?_
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using inv_card_pow_le (K := K) (Nat.le_add_right q 2)

theorem mix_cosets (U : J → Submodule K R) (x : J → Fin (q + 2) → R) :
    Close (Fintype.card J / 2 ^ q) ((Law.pi fun j => Law.pi fun c => coset (U j) (x j c)).bind (mix K))
      (Law.pi fun j => coset (span K (Set.range (x j)) ⊔ U j) 0) := by
  have := Close.pi fun j => combine_cosets (U j) (x j)
  rw [Law.pi_bind] at this
  exact this.mono (by simp [div_eq_mul_inv])

/-- Two combinations of the same uniform vectors are nearly independent. -/
theorem combine_twice :
    Close (1 / 2 ^ q) ((unif (Fin (q + 2) → R)).bind fun v => (combine K v).prod (combine K v)) (unif _) := by
  have real : ((unif (Fin (q + 2) → R)).bind fun v => (combine K v).prod (combine K v)) =
      (unif (Fin (q + 2) → K × K)).bind fun υ => law fun v : Fin (q + 2) → R => (∑ c, (υ c).1 • v c, ∑ c, (υ c).2 • v c) := by
    refine Eq.trans (Law.bind_congr _ fun v => ?_) (Law.bind_comm _ _ _)
    rw [combine_eq, ← law_pair]
    exact (law_equiv (Equiv.arrowProdEquivProdArrow _ (fun _ => K) fun _ => K) _).symm
  rw [real, ← (unif (Fin (q + 2) → K × K)).bind_const (unif (R × R))]
  refine (Close.of_bad _ (bad := fun υ => span K (Set.range υ) ≠ ⊤) fun υ spans => ?_).mono ?_
  · have solve (p : K × K) := (mem_span_range_iff_exists_fun K).1 (not_not.1 spans ▸ mem_top : p ∈ span K (Set.range υ))
    obtain ⟨α, hα⟩ := solve (1, 0)
    obtain ⟨β, hβ⟩ := solve (0, 1)
    simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hα hβ
    refine law_of_surjective (AddMonoidHom.mk' (fun v : Fin (q + 2) → R => (∑ c, (υ c).1 • v c, ∑ c, (υ c).2 • v c))
      fun _ _ => by simp [Finset.sum_add_distrib]) fun r => ⟨fun c => α c • r.1 + β c • r.2, ?_⟩
    change (∑ c, (υ c).1 • (α c • r.1 + β c • r.2), ∑ c, (υ c).2 • (α c • r.1 + β c • r.2)) = r
    simp only [smul_add, smul_smul, mul_comm (υ _).1, mul_comm (υ _).2, Finset.sum_add_distrib, ← Finset.sum_smul, hα, hβ,
      one_smul, zero_smul, add_zero, zero_add]
  · refine pr_span_ne_top_le.trans (le_trans (le_of_eq ?_) (inv_card_pow_le (K := K) le_rfl))
    have : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Module.finrank_prod, Module.finrank_self, Fintype.card_fin, pow_add _ q]
    field_simp

/-- Two mixtures of one pseudorandom sample look uniform together. -/
theorem mix_twice {𝒟 : Tests} {ε : ℝ} {ρ : Law (J → Fin (q + 2) → R)} (h : 𝒟.Near ε ρ (unif _)) :
    𝒟.Near (ε + Fintype.card J / 2 ^ q) (ρ.bind fun v => (mix K v).prod (mix K v)) (unif _) := by
  have linear : RandomAffine (mix K : (J → Fin (q + 2) → R) → _) :=
    .pi fun j => .coset_span (fun c => (AffineIn.refl _).additive (fun v : J → Fin (q + 2) → R => v j c) fun _ _ => rfl) (.const 0)
  refine ((linear.prod linear).near h).trans (near_of_close ?_)
  have blocks := ((combine_twice (K := K) (R := R) (q := q)).iid J).map (Equiv.arrowProdEquivProdArrow J (fun _ => R) fun _ => R)
  rw [← unif_fun, unif_map, law_bijective (Equiv.bijective _), Law.iid, Law.pi_bind, ← unif_pi, mul_one_div] at blocks
  simp only [Law.pi_prod] at blocks
  exact blocks

end MinRankToLPN.Conditioning
