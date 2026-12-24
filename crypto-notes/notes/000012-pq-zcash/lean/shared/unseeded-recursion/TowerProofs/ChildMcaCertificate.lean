import TowerProofs.CubeRootFoldCount
import TowerProofs.ChildCommitBuiltField
import CorrelatedAgreementBound
import ExceptionalChallengeCount
/-! Mutual correlated agreement (MCA) for the history proof's three levels, from integer certificates: by bad_count at the Johnson radius, and by mca_cube at the cube-root radius. -/
open Finset Polynomial Classical
namespace TowerProofs.HiddenFolds
variable {K : Type} [Field K] [Fintype K] (pt : ℕ → K)
omit [Fintype K] in
/-- N rows over K are one word over K(T): pk packs, and a K-linear map reads row ρ back -/
theorem unpack (N ρ : ℕ) (h : ρ < N) : ∃ l : RatFunc K →ₗ[K] K, ∀ s : ℕ → K, l (∑ j ∈ range N, RatFunc.X ^ j * RatFunc.C (s j)) = s ρ := by
  obtain ⟨g, e⟩ := (Algebra.linearMap K[X] (RatFunc K) |>.restrictScalars K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (IsFractionRing.injective K[X] _))
  refine ⟨(lcoeff K ρ).comp g, fun s => ?_⟩
  have := LinearMap.congr_fun e (∑ j ∈ range N, X ^ j * C (s j))
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Algebra.linearMap_apply, LinearMap.id_apply] at this
  rw [map_sum (algebraMap _ _)] at this; simp only [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at this
  rw [LinearMap.comp_apply, this]; simp [h]
omit [Fintype K] in
theorem proj {E : Type} [Field E] [Algebra K E] (l : E →ₗ[K] K) (p : E[X]) {k} (d : p.natDegree < k) : ∃ q : K[X], q.degree < k ∧ ∀ x, q.eval x = l (p.eval (algebraMap K E x)) :=
  ⟨∑ i : Fin k, C (l (p.coeff i)) * X ^ i.1, degree_sum_fin_lt _, fun x => by
    rw [eval_eq_sum_range' d, sum_range, map_sum, eval_finset_sum]; refine sum_congr rfl fun i _ => ?_
    rw [← map_pow, mul_comm (p.coeff _), ← Algebra.smul_def, map_smul]; rw [eval_C_mul, eval_pow, eval_X, smul_eq_mul, mul_comm]⟩
variable {pt}
theorem mca_of [CharP K 2] {n k a B} (m b H) (i : Function.Injective fun x : Fin n => pt x)
    (h : 0 < k ∧ k ≤ a ∧ a ≤ n ∧ CorrAgreeCount.Cert n (k - 1) a m b H ∧ CorrAgreeCount.bound n (k - 1) a b H ≤ B) : MCA pt n k a B := fun N u v => by
  obtain ⟨k0, ka, an, c, e⟩ := h
  rw [← Fintype.card_fin n] at an c e
  have : CharP (RatFunc K) 2 := charP_of_injective_algebraMap (algebraMap K _).injective 2
  let pk := fun s : ℕ → K => ∑ j ∈ range N, RatFunc.X ^ j * RatFunc.C (s j)
  rw [← card_image_of_injective _ (RatFunc.C (K := K)).injective]
  refine (CorrAgreeCount.bad_count (w := fun x : Fin n => RatFunc.C (pt x)) (f := fun x => pk (u x)) (g := fun x => pk (v x)) (fun _ _ e => i (RatFunc.C.injective e)) (by omega) an 2 m b H _ le_rfl c.count _ fun z y => ?_).trans e
  obtain ⟨z, y', rfl⟩ := mem_image.1 y
  obtain ⟨I, l, x, y⟩ := (mem_filter.1 y').2
  choose! p x w using x
  have w : ∀ j ∈ I, (∑ ρ ∈ range N, C (RatFunc.X ^ ρ) * (p ρ).map RatFunc.C).eval (RatFunc.C (pt j)) = pk (u j) + RatFunc.C z * pk (v j) := fun j o => by
    simp only [pk, eval_finset_sum, eval_C_mul, eval_map_apply, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun ρ t => ?_
    rw [w ρ (mem_range.1 t) j o, map_add, map_mul]; ring
  refine ⟨_, natDegree_sum_le_of_forall_le _ _ fun ρ t => (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_), l.trans (card_le_card fun j o => mem_filter.2 ⟨mem_univ _, w j o⟩), fun ⟨r, s, a, b, t⟩ => y fun ρ o => ?_⟩
  · have := x ρ (mem_range.1 t); by_cases z : p ρ = 0; simp [z]; rw [← natDegree_lt_iff_degree_lt z] at this; omega
  obtain ⟨L, hL⟩ := unpack (K := K) N ρ o
  obtain ⟨r', r1, r2⟩ := proj L r (k := k) (by omega); obtain ⟨s', s1, s2⟩ := proj L s (k := k) (by omega)
  exact ⟨r', s', r1, s1, fun j o => ⟨(r2 _).trans ((congrArg L (t j (w j o)).1).trans (hL _)), (s2 _).trans ((congrArg L (t j (w j o)).2).trans (hL _))⟩⟩
/-- the premise MCA at the child's three levels -/
theorem mca_hcChild : ∀ u ∈ [s0, s1, s2], MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B := by
  have i : ∀ n ≤ 2 ^ 32, Function.Injective fun x : Fin n => ptE x := fun n l x y e => Fin.ext (om_inj cantor 32 le_rfl _ (by omega) _ (by omega) e)
  simp only [List.forall_mem_cons]
  exact rung(⟨mca_of 24 143 2631 (i _ (by decide)) (by decide +kernel), mca_of 11 193 1792 (i _ (by decide)) (by decide +kernel), mca_of 10 589 4192 (i _ (by decide)) (by decide +kernel), nofun⟩, ⟨mca_cube (i _ (by decide)) (by decide) (by decide +kernel), mca_cube (i _ (by decide)) (by decide) (by decide +kernel), mca_cube (i _ (by decide)) (by decide) (by decide +kernel), nofun⟩)
#print axioms mca_hcChild
end TowerProofs.HiddenFolds
