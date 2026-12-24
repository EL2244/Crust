import BuiltShapes
import TraceSeeds
/-! Trace seeds with their two constants, and the level end to end with trace seeds and the product form. -/
open Polynomial Finset PolyMultLevels
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B K L : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra K L] [Fintype K] [Fintype L]
  {Dom : Finset B} {e k r As w : ℕ} (Tr : L →ₗ[K] K) (hT : Tr ≠ 0) (hw : 1 ≤ w) (hk : 1 ≤ k)
  {Xb : Fin e → K[X]} (hX : IsLagrange Xb) (h1 : e ≤ r + 1) (h2 : r + 1 < 2 * e) (hA : k + e + r ≤ As)
include hT hw hk hX h1 h2 hA

/-- p(ν) = (1 + w/Q)^e w^(ν-e) Q^(-ν) -/
theorem trace_seed_round_quad (hL : Fintype.card L = Fintype.card K ^ 2) :
    FirstRound (Dom := Dom) (M := Unit) {0} (fun (χ : Fin e → L × L) (_ : Fin 1) (i : Fin w) =>
      ∑ j, C (Tr ((χ j).1 * (χ j).2 ^ (i : ℕ))) * Xb j) (k + e - 1) As (CommonDenom k r)
      (epsLong #Dom As k e r fun ν => ((1 + w / Fintype.card K) / w) ^ e * (w / Fintype.card K) ^ ν) := by
  refine trace_seed_round Tr hT hw hk hX h1 h2 hA (by positivity) (by positivity) ?_
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [hL, Nat.cast_pred hw, Nat.cast_pow]
  rintro d (rfl | rfl) <;> field_simp <;> nlinarith [mul_pos hq hw', mul_pos hw' hw']

/-- p(ν) = (1 + w/Q)^e Q^(-ν) -/
theorem trace_seed_round_cubic (hL : Fintype.card L = Fintype.card K ^ 3) :
    FirstRound (Dom := Dom) (M := Unit) {0} (fun (χ : Fin e → L × L) (_ : Fin 1) (i : Fin w) =>
      ∑ j, C (Tr ((χ j).1 * (χ j).2 ^ (i : ℕ))) * Xb j) (k + e - 1) As (CommonDenom k r)
      (epsLong #Dom As k e r fun ν => (1 + w / Fintype.card K) ^ e * (1 / Fintype.card K) ^ ν) := by
  refine trace_seed_round Tr hT hw hk hX h1 h2 hA (by positivity) (by positivity) ?_
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [hL, Nat.cast_pred hw, Nat.cast_pow]
  rintro d (rfl | rfl) <;> field_simp <;> nlinarith

omit hT hk hX h2 in
lemma eps_le {n Q c : ℕ} (hQ : 0 < Q) (hc : 0 < c) (h3 : r + 1 < 2 * e) (h : ∀ x ∈ (k + e - 1, r + 1, r + 1) ::
    (List.range (r + 1 - e)).map fun ω => (k + ω, 2 * ω + 1, e + ω), n.choose (x.1 + x.2.1) *
      ((Q + w) ^ e * w ^ x.2.2) * ((r + 2 - e) * c) ≤ (As - x.2.1).choose x.1 * ((Q * w) ^ e * Q ^ x.2.2)) :
    epsLong n As k e r (fun ν => ((1 + w / Q) / w) ^ e * (w / Q) ^ ν) ≤ 1 / c := by
  have h0 : 0 < r + 2 - e := by omega
  have tb : ∀ d ν m, d ≤ As - ν → n.choose (d + ν) * ((Q + w) ^ e * w ^ m) * ((r + 2 - e) * c) ≤
      (As - ν).choose d * ((Q * w) ^ e * Q ^ m) → bin n As d ν * (((1 + w / Q) / w) ^ e * (w / Q) ^ m) ≤
      1 / (((r + 2 - e : ℕ) : ℝ) * c) := fun d ν m a b => by
    have := Nat.choose_pos a
    rw [bin, show ((1 + w / Q) / w : ℝ) = (Q + w) / (Q * w) by field_simp, div_pow, div_pow, div_mul_div_comm,
      div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast b
  refine (add_le_add (tb (k + e - 1) (r + 1) (r + 1) (by omega) (h _ List.mem_cons_self)) (sum_le_card_nsmul _ _ _ fun ω hω =>
    tb (k + ω) (2 * ω + 1) (e + ω) (by have := mem_range.1 hω; omega) (h (_, _, _) (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨ω, List.mem_range.2 (mem_range.1 hω), rfl⟩))))).trans_eq ?_
  rw [card_range, nsmul_eq_mul, show r + 2 - e = r + 1 - e + 1 by omega]
  push_cast
  field_simp
  ring

omit hT hw hk hX h1 h2 hA
variable {F : Type} [Field F] [Algebra B F] [Fintype B] [Algebra B L]
/-- As `Built`, with trace seeds over L in a Lagrange basis, no offset, and the product form. -/
def RowTrace (B F L : Type) [Field B] [Field F] [Field L] [Algebra B F] [Algebra B L] [Fintype L]
    (n t c μ H w n₁ n₂ e r As b₁ a Lζ b : ℕ) : Prop :=
  ∀ (St O₁ O₂ : Type) (Dom : Finset B), #Dom = n → ∀ (str : Fin t → Finset Dom),
  (Pairwise fun q q' => Disjoint (str q) (str q')) → (∀ q, #(str q) = c) →
  ∀ (σ : Split B B (Fin n₂ → Bool) μ) (Tr : L →ₗ[B] B), Tr ≠ 0 → ∀ Xb : Fin e → B[X], IsLagrange Xb →
  ∀ (ε : Fin w × Unit ≃ (Fin n₁ → Bool) × Fin 3) (v : Module.Basis (Fin 3) B F) (Z : Finset F),
  (∀ ζ ∈ Z, IsGenerator B ζ) → ∀ (π₁ π₁' : St → Proto O₁) (π₂ π₂' : St → O₁ → Proto O₂) y₁ y₂ Adm
    (Rel : St → Table B ((Fin w × Unit) × (Fin n₂ → Bool)) H → Prop),
  (∀ st, S1 (Rel st) (seq (π₁ st) (π₂ st)) (fun o j => y₁ o.1 j.1 * y₂ o.2 j.2) Adm) →
  (∀ st, Folds (As - 1) y₁ (π₁ st) (π₁' st) n₁ fun i => .C (v (ε i).2) * eqP F (ε i).1) →
  (∀ st o, Folds a y₂ (π₂ st o) (π₂' st o) n₂ (eqP F)) → ∀ (A : Solver (μ * H) r Dom _ _) pr,
  (compile {0} (1 / 2 ^ b₁) (fun (χ : Fin e → L × L) (_ : Fin 1) (i : Fin w) =>
      ∑ j, C (Tr ((χ j).1 * (χ j).2 ^ (i : ℕ))) * Xb j) (μ * H + e - 1)
    (fun _ st => second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + 2 * μ)
      (fun o ζ p => ∑ u, y₂ o.2 u * aeval ζ (σ.cmp p u)) fun o ζ i => aeval σ.sg (rep B ζ (y₁ o.1 i)))
    (1 / 2 ^ b) (stratified str) (extract σ A pr As)).Knowledge Rel

theorem rowTrace {n t c μ H w n₁ n₂ e r As b₁ a Lζ b : ℕ} (Θ r' Q : ℕ) (hQ : Fintype.card B = Q)
    (hL : Fintype.card L = Q ^ 2) (h : 0 < H ∧ 0 < w ∧ 0 < t ∧ 0 < c ∧ e ≤ r + 1 ∧ r + 1 < 2 * e ∧
      μ * H + e + r ≤ As ∧ H + r ≤ Lζ ∧ As = Θ + 2 + r' ∧ μ * H + 4 * μ + r' ≤ Θ + 1 ∧
      μ * H + 2 * μ + r ≤ Θ + 1 ∧ μ * H + 2 * μ + 4 * μ ≤ Θ + 1 ∧
      ((Θ + 1) * r' * 3 + (H + 27) + 3).choose 3 ≤ Lζ ∧ ((Θ + 1) * r' * 3 + 3).choose 3 ≤ a ∧
      (∀ x ∈ (μ * H + e - 1, r + 1, r + 1) :: (List.range (r + 1 - e)).map fun ω =>
        (μ * H + ω, 2 * ω + 1, e + ω), n.choose (x.1 + x.2.1) * ((Q + w) ^ e * w ^ x.2.2) *
          ((r + 2 - e) * 2 ^ b₁) ≤ (As - x.2.1).choose x.1 * ((Q * w) ^ e * Q ^ x.2.2)) ∧
      Θ ^ t * 2 ^ b ≤ t ^ t * c ^ t) : RowTrace B F L n t c μ H w n₁ n₂ e r As b₁ a Lζ b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b9⟩ := h
  subst hQ
  rintro St O₁ O₂ Dom rfl str hd hc σ Tr hT Xb hX ε v Z hZ π₁ π₁' π₂ π₂' y₁ y₂ Adm Rel s1 rows cols A pr
  refine compiled_knowledge_sound_prod σ A pr a1 (fun U₀ hU U => (trace_seed_round_quad Tr hT a2 (Nat.mul_pos σ.pos a1) hX a5
    a6 a7 hL U₀ hU U).trans ((eps_le a2 a5 a7 Fintype.card_pos (by positivity) (by omega) b6).trans_eq
      (by simp))) s1 (fun st => .start ((eqP_indep v.linearIndependent).comp ε ε.injective) (rows st))
    (fun st o => .start eqP_indep' (cols st o))
    (fun T hT => (lastRound_strata' hd Θ T hT).trans ?_) a8 a9 b1
    (by simpa using Module.finrank_eq_card_basis v) hZ b4 b5 b2 b3
  · simp only [hc, prod_const, card_univ, Fintype.card_fin]
    push_cast
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast b9

/-- smaller shape (34816 points, Θ = 251): seed 148 bits, columns and ζ 152, points 120 + 18 -/
theorem rowTrace_small (h : Fintype.card B = 2 ^ 64) (hL : Fintype.card L = (2 ^ 64) ^ 2) :
    RowTrace B F L 34816 17 2048 8 25 24 3 3 27 36 273 148 (2 ^ 40) (2 ^ 40 - 1) 120 :=
  rowTrace 251 20 _ h hL (by simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
/-- larger shape (131072 points, Θ = 567): seed 170 bits, columns and ζ 144, points 125 + 14 -/
theorem rowTrace_large (h : Fintype.card B = 2 ^ 64) (hL : Fintype.card L = (2 ^ 64) ^ 2) :
    RowTrace B F L 131072 16 8192 16 28 48 4 4 62 88 625 170 (2 ^ 48) (2 ^ 48 - 1) 125 :=
  rowTrace 567 56 _ h hL (by simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
#print axioms trace_seed_round_cubic
#print axioms rowTrace_small
#print axioms rowTrace_large
end ShortAgreementSets
