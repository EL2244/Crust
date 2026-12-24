import LayoutProtocol.UniformProbability
/-! The modulus and the form π. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
section
variable {E : Type} [Field E] {s : ℕ}
lemma pol_deg (c : Fin s → E) : (pol c).degree < s := degree_sum_fin_lt c
lemma pol_coeff (c : Fin s → E) (j : Fin s) : (pol c).coeff j = c j := by
  simp only [pol, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Fin.val_inj]
  simp
lemma pol_inj : Function.Injective (pol : (Fin s → E) → E[X]) := fun a b h =>
  funext fun j => by rw [← pol_coeff a, h, pol_coeff]
lemma pol_surj {p : E[X]} (h : p.degree < s) : ∃ c : Fin s → E, pol c = p := by
  refine ⟨fun j => p.coeff j, ?_⟩
  ext n
  by_cases hn : n < s
  · exact pol_coeff _ ⟨n, hn⟩
  · rw [coeff_eq_zero_of_degree_lt (deg_lt_mono (pol_deg _) (not_lt.1 hn)),
      coeff_eq_zero_of_degree_lt (deg_lt_mono h (not_lt.1 hn))]
lemma pol_add (a b : Fin s → E) : pol (a + b) = pol a + pol b := by
  simp [pol, add_mul, sum_add_distrib]
lemma Mod_degree (c : Fin s → E) : (Mod c).degree = s := by
  rw [Mod, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact pol_deg c), degree_X_pow]
lemma Mod_deg (c : Fin s → E) : (Mod c).natDegree = s := natDegree_eq_of_degree_eq_some (Mod_degree c)
lemma Mod_inj : Function.Injective (Mod : (Fin s → E) → E[X]) := fun a b h =>
  pol_inj (add_left_cancel h)
lemma Mod_surj {M : E[X]} (h : M.Monic) (hd : M.natDegree = s) : ∃ c : Fin s → E, Mod c = M := by
  have : (M - X ^ s : E[X]).degree < (s : WithBot ℕ) := by
    have e : M.degree = s := by rw [degree_eq_natDegree h.ne_zero, hd]
    rw [← e]
    exact degree_sub_lt (by rw [e, degree_X_pow]) h.ne_zero (by rw [h.leadingCoeff, leadingCoeff_X_pow])
  obtain ⟨c, hc⟩ := pol_surj this
  exact ⟨c, by rw [Mod, hc]; ring⟩
end
section
variable {B K W L G V : Type} [Field B] [Field K] [Algebra B K] [Fintype B] [Fintype K] [Fintype W]
  [Fintype L] [Fintype V] {s dd : ℕ}

lemma alg_mk (M : K[X]) (x : B) : algebraMap B (AdjoinRoot M) x = AdjoinRoot.mk M (C (algebraMap B K x)) := by
  rw [IsScalarTower.algebraMap_apply B K (AdjoinRoot M)]; rfl

lemma aeval_mk (M : K[X]) (f : B[X]) :
    aeval (AdjoinRoot.root M) f = AdjoinRoot.mk M (f.map (algebraMap B K)) := by
  rw [← AdjoinRoot.aeval_eq, aeval_map_algebraMap]

lemma piOf_mk (τ : K →ₗ[B] B) (c π₀ : Fin s → K) (h : K[X]) :
    piOf τ c π₀ (AdjoinRoot.mk _ h) = τ (((pol π₀ * h) %ₘ Mod c).coeff (s - 1)) := by
  simp only [piOf, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.mulLeft_apply,
    ← map_mul, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]

theorem free_iff (c : Fin s → K) (x : B) :
    Free (AdjoinRoot.root (Mod c)) x ↔ (Mod c).eval (algebraMap B K x) ≠ 0 := by
  rw [Free, alg_mk]
  set a := algebraMap B K x
  constructor
  · intro h e
    have := h.map (AdjoinRoot.lift (RingHom.id K) a (by simpa using e))
    simp at this
  · intro h
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := Mod c) (a := a)
    have e := congrArg (AdjoinRoot.mk (Mod c)) hq
    rw [map_sub, AdjoinRoot.mk_self, map_mul, map_sub, AdjoinRoot.mk_X] at e
    have u : IsUnit (AdjoinRoot.mk (Mod c) (C (eval a (Mod c)))) := (isUnit_C.2 h.isUnit).map _
    refine isUnit_of_mul_isUnit_left (y := AdjoinRoot.mk (Mod c) q) ?_
    convert u using 1
    linear_combination e

theorem mod_bijective :
    Set.BijOn (Mod : (Fin s → K) → K[X]) Set.univ {M | M.Monic ∧ M.natDegree = s} :=
  ⟨fun c _ => ⟨Mod_monic c, Mod_deg c⟩, Mod_inj.injOn, fun M h =>
    let ⟨c, hc⟩ := Mod_surj h.1 h.2; ⟨c, trivial, hc⟩⟩

theorem pi_bijective {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (c : Fin s → K) : Function.Bijective (piOf τ c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    by_contra hab
    have h0 : pol a - pol b ≠ 0 := sub_ne_zero.2 fun e => hab (pol_inj e)
    set δ := pol a - pol b with hδ
    have hd : δ.natDegree < s := (natDegree_lt_iff_degree_lt h0).2 (deg_sub_lt (pol_deg a) (pol_deg b))
    refine hτ (LinearMap.ext fun y => ?_)
    have := congrArg (fun f => f (AdjoinRoot.mk _ (C (y / δ.leadingCoeff) * X ^ (s - 1 - δ.natDegree)))) h
    simp only [piOf_mk] at this
    rw [← sub_eq_zero, ← map_sub, ← coeff_sub, ← sub_modByMonic, ← sub_mul, ← hδ,
      (modByMonic_eq_self_iff (Mod_monic c)).2, ← mul_assoc, coeff_mul_X_pow', if_pos (by omega),
      show s - 1 - (s - 1 - δ.natDegree) = δ.natDegree by omega, coeff_mul_C, coeff_natDegree,
      mul_div_cancel₀ _ (leadingCoeff_ne_zero.2 h0)] at this
    · exact this
    · rw [Mod_degree, mul_comm]
      exact deg_mul_lt (n := δ.natDegree + 1) (natDegree_C_mul_X_pow_le _ _)
        ((deg_lt_iff _ _).2 (.inr (by omega))) (by omega)
  · have : Module.Finite B (Rg c) := Module.Finite.of_finite
    have h2 : Module.Finite K (Rg c) := Module.Finite.of_finite
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := Rg c →ₗ[B] B),
      Module.natCard_eq_pow_finrank (K := B) (V := Rg c →ₗ[B] B), Subspace.dual_finrank_eq,
      ← Module.natCard_eq_pow_finrank, Module.natCard_eq_pow_finrank (K := K) (V := Rg c),
      (AdjoinRoot.powerBasis' (Mod_monic c)).finrank, AdjoinRoot.powerBasis'_dim, Mod_deg]
    simp
end
end ClaimLayer.LayerProofs
