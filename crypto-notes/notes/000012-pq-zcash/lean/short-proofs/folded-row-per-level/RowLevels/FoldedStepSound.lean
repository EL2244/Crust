import RowLevels.PaddedPinProjection
import RowLevels.FoldedStepDefinitions
/-! folded_step_sound. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep.FoldedRowProofs
open PolyMultLevels FoldTowerTests

lemma pack_JJ {B : Type} [Field B] {Dom : Finset B} {a k : ℕ} (h0 : 0 < k) (hk : k ≤ a) (h : #Dom * (k - 1) < a ^ 2) :
    pack Dom a k ≤ JJ #Dom k a := by
  have hd : (0 : ℝ) < (a : ℝ) ^ 2 - #Dom * (k - 1) := by
    rw [sub_pos, ← Nat.cast_pred h0]; exact_mod_cast h
  have := pack_le (Dom := Dom) (j := 0) h0 hk (by simpa using hd)
  simp only [Nat.choose_zero_right, Nat.cast_one, div_one, one_mul, Nat.cast_zero, sub_zero] at this
  rw [le_div_iff₀ hd] at this
  rw [JJ, Nat.le_div_iff_mul_le (by omega), ← Nat.cast_le (α := ℝ)]
  push_cast [h.le, hk, h0]
  exact this

lemma zmap {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] (θ : Basis (Fin 3) B F)
    {τ : F →ₗ[B] B} (hτ : τ ≠ 0) {Xs : Fin 4 → B[X]} (hX : ∀ l, (Xs l).degree = (l : ℕ)) :
    ∃ e : (Fin 4 → F) ≃ (Fin 3 → Fin 4 → B), ∀ Z a, poly (e Z a) = ∑ l, C (τ (Z l * θ a)) * Xs l := by
  have hp : ∀ (Z : Fin 4 → F) a, poly (fun j : Fin 4 => (∑ l, C (τ (Z l * θ a)) * Xs l).coeff j) = _ := fun Z a =>
    poly_coeffs (deg_sum_lt _ fun l _ => deg_mul_lt (d := 0) (n := 4) (natDegree_C _).le
      (by rw [hX]; exact_mod_cast l.2) le_rfl)
  have li : ∀ c : Fin 4 → B, ∑ l, C (c l) * Xs l = 0 → ∀ l, c l = 0 := fun c hc => by
    have z : ∀ l m : Fin 4, l < m → (Xs l).coeff m = 0 := fun l m h =>
      coeff_eq_zero_of_degree_lt (by rw [hX]; exact_mod_cast h)
    have n : ∀ l : Fin 4, (Xs l).coeff l ≠ 0 := fun l => coeff_ne_zero_of_eq_degree (hX l)
    have co := fun m : Fin 4 => congrArg (coeff · m) hc
    simp only [Fin.sum_univ_four, coeff_add, coeff_C_mul, coeff_zero] at co
    have c3 : c 3 = 0 := by simpa only [z 0 3 (by decide), z 1 3 (by decide), z 2 3 (by decide), mul_zero,
      zero_add, mul_eq_zero, n 3, or_false] using co 3
    have c2 : c 2 = 0 := by simpa only [z 0 2 (by decide), z 1 2 (by decide), c3, mul_zero, zero_mul, add_zero,
      zero_add, mul_eq_zero, n 2, or_false] using co 2
    have c1 : c 1 = 0 := by simpa only [z 0 1 (by decide), c2, c3, mul_zero, zero_mul, add_zero,
      zero_add, mul_eq_zero, n 1, or_false] using co 1
    have c0 : c 0 = 0 := by simpa only [c1, c2, c3, zero_mul, add_zero, mul_eq_zero, n 0, or_false] using co 0
    intro l; fin_cases l <;> assumption
  refine ⟨Equiv.ofBijective (fun Z a (j : Fin 4) => (∑ l, C (τ (Z l * θ a)) * Xs l).coeff j)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun Z Z' h => funext fun l => by_contra fun hn => hτ ?_,
      by simp [Module.card_fintype θ, ← pow_mul]⟩), hp⟩
  have : τ ∘ₗ LinearMap.mulLeft B (Z l - Z' l) = 0 := θ.ext fun a =>
    li (fun l => τ ((Z l - Z' l) * θ a)) (by
      simp only [sub_mul, map_sub, sum_sub_distrib, sub_eq_zero]
      exact (hp Z a).symm.trans ((congrArg poly (congrFun h a)).trans (hp Z' a))) l
  ext x
  simpa [mul_div_cancel₀ _ (sub_ne_zero.2 hn)] using LinearMap.congr_fun this (x / (Z l - Z' l))

theorem folded_step_sound {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
    [Module F Rd] {ν μ H N As j₁ : ℕ} {Dom : Finset B} (σ : Split B B (Fin ν → Bool) μ) (θ : Basis (Fin 3) B F)
    {τ : F →ₗ[B] B} (hτ : τ ≠ 0) (Xs : Fin 4 → B[X]) (hX : ∀ l, (Xs l).degree = (l : ℕ)) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (hN : μ * H + 3 * μ + 3 ≤ N) (hA : N ≤ As) (hn : As ≤ #Dom)
    (hj : (#Dom).choose 4 * Fintype.card F ≤ (j₁ + 1).choose 4 * Fintype.card B ^ 4)
    (hJ : #Dom * N < (As - j₁) ^ 2) {ε ε₁ ε₂ : ℝ≥0} (hε : 0 < ε)
    (h₁ : ((N + 9 * μ + 12 : ℕ) / #Z) ^ 5 * ((Fintype.card F * JJ #Dom (N + 1) (As - j₁)) ^ 2 +
      JJ #Dom N As ^ 4 / ε ^ 5) ≤ ε₁) (h₂ : 2 * ε + (N / μ + 23 : ℕ) / #Z ≤ ε₂)
    (V : Dom → F) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd)) (p : (Fin ν → Bool) → Rd) (c : F) :
    ∃ f : (Fin 5 → F) → (Fin 3 → Fin 5 → F) → Table B (Fin 3 × (Fin ν → Bool)) H,
      (stepH H Z ω c ε₁ ε₂).RBR fun o =>
        ∀ G, Survives (fun a x => θ.repr (V x) a) N As o.χ o.π (psi σ θ τ Xs o.ζ o.Z) G →
          ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u) = o.h.eval o.ζ →
          o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) = o.out.2.2 →
          ∑ u, ω u (PolyMultLevels.fold θ fun a => (f o.χ o.π (a, u) : B[X]), p u) = c ∧
          #{x ∈ passing univ (fun a x => θ.repr (V x) a) (psi σ θ τ Xs o.ζ o.Z) G |
            ev (σ.word θ (f o.χ o.π)) x ≠ V x} ≤ j₁ := by
  have : Module.Finite B F := Module.Finite.of_finite
  have hc : finrank B F = 3 := by rw [finrank_eq_card_basis θ, Fintype.card_fin]
  have hμ := σ.pos
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hZF : (#Z : ℝ) ≤ Fintype.card F := by exact_mod_cast card_le_univ Z
  have hε' : (0 : ℝ) < ε := hε
  have hlt : N < As - j₁ := by
    by_contra h
    exact absurd hJ (not_lt.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)))
  have hj4 : 0 < (j₁ + 1).choose 4 := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (Nat.choose_pos (by omega)) Fintype.card_pos).trans_le hj)
  have hq : H + 3 ≤ N / μ := (Nat.le_div_iff_mul_le hμ).2 (by rw [add_mul, mul_comm H]; omega)
  obtain ⟨e, he⟩ := zmap θ hτ hX
  rcases Z.eq_empty_or_nonempty with rfl | hZ0
  · exact ⟨0, fun _ => False, by rw [Pr_false fun _ h => h]; positivity, fun χ => (notMem_empty _ (χ 0).2).elim⟩
  have hZ1 : (0 : ℝ) < #Z := by exact_mod_cast card_pos.2 hZ0
  obtain ⟨f, hf⟩ := pins_padded σ (e := 4) (τ := 5) (H := H) (As := As) (J := j₁) (k' := N - 3 * μ - 3)
    (H' := N / μ) (by omega) (by have := Nat.div_add_mod N μ; have := Nat.mod_lt N hμ; omega)
    (εz := ε) (εζ := ε) (ε₁ := ε₁) (ε₂ := ε + (N / μ + 19 : ℕ) / #Z) (ε₃ := ε + 2 / Fintype.card F)
    (fun a x => θ.repr (V x) a) hZ (π := cubeRounds ν ω c) (y := fun o j => θ j.1 * eqw o.1 j.2)
    (Adm := fun o => {h | o.2.1 (h, ∑ u, eqw o.1 u • p u) = o.2.2})
    (Rel := fun f => ∑ u, ω u (PolyMultLevels.fold θ fun a => (f (a, u) : B[X]), p u) = c)
    (fun f hf => (cube_sound _ _ _ _ hf).mono fun o ho e => ho (Eq.trans (congrArg _ (Prod.ext (by
      simp only [Prod.fst_sum, Prod.smul_fst, PolyMultLevels.fold, Fintype.sum_prod_type_right, C_mul', smul_sum, smul_smul,
        mul_comm]) (by simp only [Prod.snd_sum, Prod.smul_snd]))) e))
    (fun a ha => (sumcheck_avoid ν _ _ (fun u => ∑ i, a (i, u) • θ i) fun h0 => ha (funext fun j =>
      Fintype.linearIndependent_iff.1 θ.linearIndependent _ (congrFun h0 j.2) j.1)).mono fun o ho e =>
        ho (Eq.trans (by
          simp only [Fintype.sum_prod_type_right, smul_eq_mul, mul_sum, Algebra.smul_def]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) e))
    (Φ := fun o ζ g => ∑ u, eqw o.1 u * aeval ζ (σ.cmp g u)) (Mu := fun ζ a => aeval σ.sg (rep B ζ (θ a)))
    (N₁ := N) hc rfl (by omega) (fun o ζ h =>
      have h := realises_product σ (hZ ζ h) θ (eqw o.1)
      ⟨h.add, h.semi, fun i => (h.deg i).trans (by rw [hc]; omega), h.weight⟩)
    (by norm_num) (by norm_num) (by by_contra h; rw [Nat.choose_eq_zero_of_lt (by omega)] at hj4; omega)
    (by
      rw [one_div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) hF, one_mul, mul_comm (_ ^ 4 : ℝ)]
      exact_mod_cast hj)
    hA (pack_JJ (by omega) hA ((Nat.mul_le_mul_left _ (by omega)).trans_lt
      (hJ.trans_le (Nat.pow_le_pow_left (by omega) 2)))) (by omega)
    (ℒ₅ := JJ #Dom (N + 1) (As - j₁)) (by
      rw [show N - 3 * μ - 3 + 3 * μ + 2 * (3 - 1) = N + 1 by omega]
      exact pack_JJ (by omega) hlt hJ) hε' hε'
    (by
      refine le_trans ?_ (NNReal.coe_le_coe.2 h₁)
      rw [show N + 3 * (3 * μ + 4) = N + 9 * μ + 12 by omega, div_pow _ (ε : ℝ), div_div, ← pow_succ]
      push_cast
      gcongr)
    (by rw [show N / μ + 2 * 3 - 2 + 3 * 5 = N / μ + 19 by omega]; simp) (by simp)
  obtain ⟨b1, p1, g1⟩ := hf
  refine ⟨f, b1, p1, fun χ hχ π => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind _ _).1 (g1 χ hχ π)).mono fun o ho h => ?_)⟩
  obtain ⟨b2, p2, g2⟩ := ho h
  choose! b3 p3 g3 using g2
  refine ⟨fun a => b2 a.1 ∨ b3 a.1 (e a.2), (Pr_prod_le (Bad := b2) zero_le_one (NNReal.coe_nonneg _)
    (fun _ _ => Pr_le_one _) fun ζ hζ => (Pr_mono fun _ h => h.resolve_left hζ).trans
      ((Pr_equiv e (b3 ζ)).trans_le ((Pr_inst _ _ _).trans_le (p3 ζ hζ)))).trans ?_, fun a ha G hG h1 h2 => ?_⟩
  · refine le_trans ?_ (NNReal.coe_le_coe.2 h₂)
    have a1 : (2 : ℝ) / Fintype.card F ≤ 4 / #Z := by gcongr; norm_num
    rw [show N / μ + 23 = N / μ + 19 + 4 by omega, Nat.cast_add _ 4, add_div]
    push_cast at p2 ⊢
    linarith
  rw [not_or] at ha
  have e1 : psi σ θ τ Xs a.1 a.2 = lateMult (fun i => aeval σ.sg (rep B a.1.1 (θ i)))
      (aeval σ.sg (minpoly B a.1.1)) (e a.2) := funext fun i => by rw [psi, lateMult, he]
  simp only [e1] at hG ⊢
  obtain ⟨r1, r2⟩ := g3 a.1 ha.1 _ ha.2 G hG h2 h1
  refine ⟨r1, le_trans (card_le_card fun x hx => ?_) r2⟩
  simp only [mem_filter] at hx ⊢
  refine ⟨hx.1, by_contra fun hn => hx.2 ?_⟩
  simp only [not_exists, not_not] at hn
  rw [Split.word, ev_sum, ← θ.sum_repr (V x)]
  exact sum_congr rfl fun i _ => by rw [ev_mul, ev_C, ev_map, hn, Algebra.smul_def, mul_comm]
end FoldedRowStep.FoldedRowProofs
