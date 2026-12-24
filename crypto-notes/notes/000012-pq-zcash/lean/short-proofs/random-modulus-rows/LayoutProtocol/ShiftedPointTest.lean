import LayoutProtocol.BezoutDegrees
import LayoutProtocol.ArithmetisationDefs
/-! The test of the protocol is the point test after a shift. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
section
variable {B K W L G V : Type} [Field B] [Field K] [Algebra B K] [Fintype B] [Fintype K] [Fintype W]
  [Fintype L] [Fintype V] {s dd : ℕ}

lemma grad_sub (Xs : Fin s → B[X]) (a b : Fin s → K) : grad Xs (a - b) = grad Xs a - grad Xs b := by
  simp [grad, sub_mul]
lemma grad_lt {Xs : Fin s → B[X]} {n : ℕ} (hX : ∀ j, (Xs j).degree = (n + j : ℕ)) (c : Fin s → K) :
    (grad Xs c).degree < (n + s : ℕ) := deg_sum_lt _ fun j _ =>
  deg_mul_lt (natDegree_C _).le (n := n + s) (by rw [degree_map, hX]; exact_mod_cast by omega) le_rfl
lemma grad_ge {Xs : Fin s → B[X]} {n : ℕ} (hX : ∀ j, (Xs j).degree = (n + j : ℕ)) {c : Fin s → K}
    (h : (grad Xs c).degree < n) : c = 0 := by
  by_contra hc
  obtain ⟨j, hj, hm⟩ := exists_max_image {j | c j ≠ 0} (fun j : Fin s => j) (by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    exact ⟨j, by simpa using hj⟩)
  have := coeff_eq_zero_of_degree_lt (deg_lt_mono h (Nat.le_add_right n j))
  rw [grad, finsetSum_coeff, sum_eq_single j (fun b _ hb => ?_) (by simp), coeff_C_mul, coeff_map] at this
  · exact mul_ne_zero (by simpa using hj) (by simpa using coeff_ne_zero_of_eq_degree (hX j)) this
  · rw [coeff_C_mul, coeff_map]
    by_cases h0 : c b = 0
    · simp [h0]
    have : b < j := lt_of_le_of_ne (hm b (by simpa using h0)) hb
    rw [coeff_eq_zero_of_degree_lt (by rw [hX]; exact_mod_cast by omega)]; simp

lemma div_lt {N H : K[X]} (h1 : N.Monic) {n : ℕ} (h : H.degree < (n + N.natDegree : ℕ)) : (H /ₘ N).degree < n := by
  refine deg_of_mul h1.ne_zero ?_
  rw [eq_sub_of_add_eq' (modByMonic_add_div H N)]
  exact deg_sub_lt h (deg_lt_mono ((degree_modByMonic_lt H h1).trans_le degree_le_natDegree) (by omega))

theorem spec_mod (Xs : Fin s → B[X]) (hX : ∀ j, (Xs j).degree = (j : ℕ)) (Xt : K[X]) (h1 : Xt.Monic)
    (h2 : Xt.natDegree = s) : ∃ e : (Fin s → K) ≃ (Fin s → K), ∀ c, Mod (e c) = Xt + grad Xs c := by
  have hX' : ∀ j, (Xs j).degree = (0 + j : ℕ) := by simpa using hX
  obtain ⟨c₀, rfl⟩ := Mod_surj h1 h2
  choose f hf using fun c : Fin s → K => pol_surj (deg_add_lt (pol_deg c₀) (by simpa using grad_lt hX' c))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun a b e => sub_eq_zero.1 (grad_ge hX' ?_)),
    fun c => by rw [Equiv.ofBijective_apply, Mod, hf, Mod, add_assoc]⟩
  rw [grad_sub, add_left_cancel ((hf a).symm.trans (e ▸ hf b))]; simp

theorem spec_gam (c : Fin s → K) (N : K[X]) (h1 : N.Monic) (h2 : s ≤ N.natDegree) (Xs : Fin s → B[X])
    (hX : ∀ j, (Xs j).degree = (N.natDegree - s + j : ℕ)) :
    ∃ e : (Fin s → K) ≃ (Fin s → K), ∀ S, pol (e S) = Mod c * grad Xs S /ₘ N := by
  choose f hf using fun S : Fin s → K => pol_surj (div_lt h1 (n := s)
    (deg_mul_lt (Mod_deg c).le (grad_lt hX S) (by omega)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun a b e => sub_eq_zero.1 (grad_ge hX ?_)), hf⟩
  refine deg_of_mul (Mod_monic c).ne_zero ?_
  rw [Mod_deg, Nat.sub_add_cancel h2, ← degree_eq_natDegree h1.ne_zero, ← divByMonic_eq_zero_iff h1, grad_sub,
    mul_sub, sub_divByMonic, ← hf, ← hf, e, sub_self]

lemma hi_eq {M N ψ : K[X]} (hM : M.Monic) (hN : N.Monic) (h : ψ.natDegree ≤ M.natDegree) (Sh : K[X]) :
    (M * Sh /ₘ N) * ψ /ₘ M = ψ * Sh /ₘ N := by
  refine (div_modByMonic_unique _ ((M * Sh /ₘ N) * ψ - M * (ψ * Sh /ₘ N)) hM ⟨by ring, ?_⟩).1
  rw [degree_eq_natDegree hM.ne_zero]
  refine deg_of_mul hN.ne_zero ?_
  have r := fun H => (degree_modByMonic_lt H hN).trans_le degree_le_natDegree
  rw [show N * ((M * Sh /ₘ N) * ψ - M * (ψ * Sh /ₘ N)) = M * (ψ * Sh %ₘ N) - ψ * (M * Sh %ₘ N) by
    linear_combination ψ * modByMonic_add_div (M * Sh) N - M * modByMonic_add_div (ψ * Sh) N]
  exact deg_sub_lt (deg_mul_lt le_rfl (r _) (by omega)) (deg_mul_lt h (r _) (by omega))

lemma pi_inv (τ : K →ₗ[B] B) (c π₀ : Fin s → K) {a : B} (ha : (Mod c).eval (algebraMap B K a) ≠ 0) (h : K[X]) :
    piOf τ c π₀ (Ring.inverse (algebraMap B (Rg c) a - AdjoinRoot.root _) * AdjoinRoot.mk _ h) =
      τ (h.eval (algebraMap B K a) * ((pol π₀).eval (algebraMap B K a) / (Mod c).eval (algebraMap B K a)) -
        (pol π₀ * h /ₘ Mod c).eval (algebraMap B K a)) := by
  set ρ := h.eval (algebraMap B K a) / (Mod c).eval (algebraMap B K a) with hρ
  have e := congrArg (eval a) (quo_pi τ c π₀ (C ρ * Mod c - h))
  have q := congrArg (eval (algebraMap B (Rg c) a)) (quo_mul (AdjoinRoot.root (Mod c))
    ((C ρ * Mod c - h).map (algebraMap K (Rg c))))
  rw [eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, eval_map_algebraMap, eval_map_algebraMap,
    AdjoinRoot.aeval_eq, IsScalarTower.algebraMap_apply B K (Rg c), aeval_algebraMap_apply_eq_algebraMap_eval,
    ← IsScalarTower.algebraMap_apply, eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ ha, sub_self, map_zero,
    map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, zero_sub, zero_sub, neg_neg] at q
  rw [hX_eval, hX_eval] at e
  rw [← q, Ring.inverse_mul_cancel_left _ _ ((free_iff c a).2 ha), e, mul_sub, sub_divByMonic, ← mul_assoc,
    mul_comm _ (Mod c), mul_divByMonic_cancel_left _ (Mod_monic c), eval_sub, eval_mul, eval_C, hρ]
  congr 2; ring

theorem spec_test (x : First B K W L G V s dd) (o : Coin1 K V s) (τ : K →ₗ[B] B) {N : K[X]} (hN : N.Monic)
    (Sh y : K[X]) (π₀ : Fin s → K) (h : pol π₀ = Mod o.1 * Sh /ₘ N) (m : B[X]) (R' : W → B[X]) (z : B[X])
    (a : B) (u : W → B) :
    SpecTest x o τ N Sh y m R' z a u ↔ Agrees (AdjoinRoot.root _) (x.ψ o) (AdjoinRoot.mk _ y) m R'
      (piOf τ o.1 π₀) (z + shift τ o.1 π₀ y m) a u := by
  simp only [SpecTest, Agrees, free_iff]
  refine and_congr_right fun ha => ?_
  have hd : ∀ g, (x.psi o g).natDegree ≤ (Mod o.1).natDegree := fun g => by
    rw [Mod_deg]
    cases g with
    | none => simp [First.psi]
    | some g => exact natDegree_le_iff_degree_le.2 (le_of_lt (by
        simpa [First.psi] using grad_lt (n := 0) (by simpa using x.Xb_deg) _))
  have e : ∀ i, piOf τ o.1 π₀ (Ring.inverse (algebraMap B (Rg o.1) a - AdjoinRoot.root _) * u i • x.ψ o i) =
      τ (((x.psi o (x.num i).1).eval (algebraMap B K a) *
        ((pol π₀).eval (algebraMap B K a) / (Mod o.1).eval (algebraMap B K a)) -
        (x.psi o (x.num i).1 * Sh /ₘ N).eval (algebraMap B K a)) * (u i • x.κ (x.num i).2)) := fun i => by
    rw [mul_smul_comm, map_smul, mul_smul_comm, map_smul,
      show x.ψ o i = AdjoinRoot.mk _ (x.κ (x.num i).2 • x.psi o (x.num i).1) by rw [smul_eq_C_mul]; rfl,
      pi_inv τ _ _ ha, mul_smul_comm, smul_divByMonic, h, hi_eq (Mod_monic _) hN (hd _)]
    simp only [eval_smul, smul_eq_mul]
    congr 2; ring
  rw [qu, mul_sub, mul_sum, map_sub, map_sub, map_sum, map_sum, pi_inv τ _ _ ha, map_sub, eval_add, shift,
    eval_mul, hX_eval, ← h, mul_comm (eval _ y)]
  simp only [e]
  constructor <;> intro h <;> linear_combination h
end

section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

lemma rd_lift_mul (y : Layout F B J μ k₀) (g : F[X]) (f : B[X]) : y.rd (y.lift g * f) = g * y.rd f := by
  induction g using Polynomial.induction_on with
  | C a => rw [Layout.lift, C_comp, map_C, ← smul_eq_C_mul, algebraMap_smul, map_smul, smul_eq_C_mul]
  | add p q hp hq => rw [Layout.lift, add_comp, Polynomial.map_add, add_mul, map_add, add_mul, ← hp, ← hq]; rfl
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Layout.lift, mul_comp, X_comp, Polynomial.map_mul, mul_comm _ (y.σ.map _),
      mul_assoc, y.rd_σ, mul_comm _ X, mul_assoc, ← ih]; rfl

theorem spec_checks (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl) (hs : s ≤ μ * k₀) (τ : K →ₗ[B] B)
    (c π₀ : Fin s → K) {η : K[X]} (hη : η.degree < s) (l : V' → K) (P₁ P₂ P₃ : K[X]) (r : K × K × K)
    (v v₀ : K[X]) (θ ξ : K) (z : B[X]) :
    Checks y n l P₁ P₂ P₃ r v v₀ θ ξ (z + shift τ c π₀ η (y.m θ)) ↔ Checks y n l P₁ P₂ P₃ r v v₀ θ ξ z := by
  have : Module.Finite F K := Module.Finite.of_finite
  have d : (shift τ c π₀ η (y.m θ)).degree < (μ * k₀ + finrank F K * μ : ℕ) :=
    deg_mul_lt (d := finrank F K * μ) (natDegree_map_le.trans (natDegree_comp_le.trans
      (Nat.mul_le_mul (minpoly.natDegree_le θ) y.deg.le)))
      (hX_deg τ (div_lt (Mod_monic c) (n := s) (deg_mul_lt (natDegree_le_iff_degree_le.2 (pol_deg π₀).le) hη
        (by rw [Mod_deg])))) (by omega)
  have e : aeval θ (y.rd (z + shift τ c π₀ η (y.m θ))) = aeval θ (y.rd z) := by
    rw [map_add, map_add, shift, Layout.m, rd_lift_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact ⟨fun h => { h with dz := by simpa using deg_sub_lt h.dz d, c4 := e ▸ h.c4 },
    fun h => { h with dz := deg_add_lt h.dz d, c4 := e.trans h.c4 }⟩
end
end ClaimLayer.LayerProofs
