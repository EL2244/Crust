import TwoWeak.Circuits.Asymptotics
import TwoWeak.Product.Scores
import Shared.LinearAlgebra.Estimates

/-!
# Advantages multiply, against non-uniform distinguishers

Apply the product theorem with `K²` runs, for an arbitrary polynomial `K`. At large security parameters each of its error terms is
at most `1 / K`.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Finset Shared

/-- The bound of the product theorem, when each advantage is at most `ε + e` and the other errors are at most `e'`. -/
theorem Scores.le_pow_add {a x ε e d e' : ℝ} {m : ℕ} (hε : ε ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc ε (ε + e)) (small : d ≤ e')
    (nonneg : 0 ≤ e') (trivial : a ≤ 1) (bound : a ≤ x ^ m + d * ∑ j ∈ range (m - 1), x ^ j) :
    a ≤ ε ^ m + m * (e + e') := by
  have powers {y : ℝ} (above : ε ≤ y) (below : y ≤ 1) (le : y ≤ x) : y ^ m - ε ^ m ≤ m * e :=
    (le_abs_self _).trans <| (Real.abs_pow_sub_pow_le_mul (abs_le.2 ⟨by linarith [hε.1], below⟩)
      (abs_le.2 ⟨by linarith [hε.1], hε.2⟩) m).trans <|
        mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.2]⟩) m.cast_nonneg
  rcases le_total 1 x with large | below
  · linarith [one_pow (M := ℝ) m ▸ powers hε.2 le_rfl large, mul_nonneg m.cast_nonneg nonneg]
  · have positive := hε.1.trans hx.1
    have terms : ∑ j ∈ range (m - 1), x ^ j ≤ m := (sum_le_sum fun _ _ => pow_le_one₀ positive below).trans (by simp)
    linarith [powers hx.1 below le_rfl, mul_le_mul small terms (sum_nonneg fun j _ => pow_nonneg positive j) nonneg]

theorem Access.IsTest.advantage_le_one {Name G : Type} [Group G] [TopologicalSpace G] {A : Access Name G} {s Q : ℕ} {p : G → ℝ}
    (test : A.IsTest s Q p) (lawful : A.IsLawful) (μ : Law G) : A.advantage μ p ≤ 1 := by
  obtain ⟨nonneg, le_one⟩ := forall_and.1 (test.mem_Icc lawful.unitary)
  have continuous := test.continuous lawful
  exact abs_le.2 ⟨by linarith [μ.ex_nonneg p nonneg, lawful.mean.le_const continuous le_one],
    by linarith [μ.ex_le_const le_one, lawful.mean.const_le continuous nonneg]⟩

variable {Name : Type} [Coded Name] [Finite Name] {G : ℕ → Type} [∀ κ, Group (G κ)] [∀ κ, TopologicalSpace (G κ)]
  [∀ κ, ContinuousMul (G κ)] {A : ∀ κ, Access Name (G κ)} {F : Family G} {n m : ℕ → ℕ} {ε : ℕ → ℝ} {p : ∀ κ, G κ → ℝ}

/-- **Proposition 8.10,** in the non-uniform setting. -/
theorem advantage_power_nonUniform (lawful : ∀ κ, (A κ).IsLawful) (wiring : ∀ κ, (A κ).AllowsWiring)
    (arity : ∀ a, PolyBounded fun κ => (A κ).arity a) (parameters : Parameters n m ε) (weak : F.IsPseudorandom A .nonUniform ε)
    (test : IsEfficientTest A .nonUniform p) (concentrated : Negligible fun κ => (A κ).deviation (p κ)) :
    (fun κ => (A κ).advantage (power (law (F.member κ)) (m κ)) (p κ)) ≲ fun κ => ε κ ^ m κ := by
  obtain ⟨s, _, test⟩ := test
  obtain ⟨c, δ, _, accurate, members⟩ := weak.efficient.exists_isWord (fun κ => (lawful κ).unitary) arity
  have := polyBounded_of_pbound parameters.m_polyTime.ptime.pbound
  refine atMostUpToNegligible_iff.2 fun k _ k_pos => ?_
  let K (κ : ℕ) := 5 * m κ * k κ
  let s' (κ : ℕ) := s κ + s κ * (overhead * (m κ * c κ))
  have hK : PolyBounded K := by unfold K; fun_prop
  have hs' : PolyBounded s' := by unfold s'; fun_prop
  have pos (κ : ℕ) : 0 < K κ := Nat.mul_pos (Nat.mul_pos (by decide) (parameters.m_pos κ)) (k_pos κ)
  filter_upwards [negligible_iff_forall_polyBounded.1 concentrated K hK pos,
    negligible_iff_forall_polyBounded.1 (accurate.poly_mul ((PolyBounded.const 2).mul hs')) K hK pos,
    weak.eventually_pseudorandom (s := fun κ => overhead * K κ ^ 2 * s' κ) (Q := fun κ => K κ ^ 2 * (2 * s κ))
      (by fun_prop) (by fun_prop) hK pos] with κ concentrated accurate secure
  have bound := (test κ).advantage_product_le (μ := fun _ => law (F.member κ)) (s' := s' κ) (lawful κ) (wiring κ)
    (parameters.m_pos κ) (Nat.pow_pos (pos κ)) le_rfl (fun _ _ => members κ) fun _ _ => secure
  simp only [prod_const, card_range, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at bound
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at accurate
  have : 0 ≤ s' κ * |δ κ| := by positivity
  have : (0 : ℝ) ≤ 1 / K κ := by positivity
  refine (Scores.le_pow_add (e := 2 * (1 / K κ)) (e' := 3 * (1 / K κ)) ⟨parameters.ε_nonneg κ, parameters.ε_le_one κ⟩
    ⟨by linarith, by linarith⟩ (by linarith [(abs_le.1 concentrated).2]) (by positivity)
    ((test κ).advantage_le_one (lawful κ) _) bound).trans_eq ?_
  have : (0 : ℝ) < m κ := Nat.cast_pos.2 (parameters.m_pos κ)
  have : (0 : ℝ) < k κ := Nat.cast_pos.2 (k_pos κ)
  push_cast [K]
  field_simp
  ring

end TwoWeak
