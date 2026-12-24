import ProjectedQuotients.WholeSetCounts
/-! What a cheating prover can do. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d s : ℕ} {x : ι → B} {U : ι → W → B}
  {S : Finset ι} {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {ψ : W → M} {v : M}

theorem interp_points (O : Finset W) (hS : Tr x S) (hc : #S ≤ d) (γ : M × (O → B) →ₗ[B] Fin s → B) :
    ∃ g, ∀ p ∈ S, Agrees d x U O ψ v γ g p :=
  ⟨fun a => ⟨Lagrange.interpolate S x fun p => γ (word x U O ψ v p) a, mem_degreeLT.2
    ((Lagrange.degree_interpolate_lt _ hS).trans_le (by exact_mod_cast hc))⟩,
    fun p hp a => Lagrange.eval_interpolate_at_node _ hS hp⟩

/-- the converse of `whole_cost` on fitted points -/
theorem cost_le_fit (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) {φ : Vec B W} (h0 : φ.1 ≠ 0)
    (hf : ∀ p ∈ S, Fits x U φ p) : cost d x U ∅ ψ v S ≤ nrm d φ + ord B (defect ψ v φ) := by
  obtain ⟨G, g1, g2, g3, -⟩ := ord_spec (B := B) (defect ψ v φ)
  have c := cost_add (U := U) (O := ∅) (ψ := ψ) (v := v) hM hS hd
  have := VS_fin (U := U) hS hd
  have : FiniteDimensional B (NS d x U ∅ ψ v S) := Submodule.finiteDimensional_of_le NS_le
  obtain ⟨m, hm⟩ : ∃ m, m = #S - d - (nrm d φ + ord B (defect ψ v φ)) := ⟨_, rfl⟩
  let L : degreeLT B m →ₗ[B] NS d x U ∅ ψ v S := LinearMap.codRestrict _
    ((LinearMap.toSpanSingleton B[X] _ (G • φ)).restrictScalars B ∘ₗ Submodule.subtype _) fun f => by
      show f.1 • G • φ ∈ _
      by_cases z : f.1 = 0
      · rw [z, zero_smul]; exact zero_mem _
      have := (natDegree_lt_iff_degree_lt z).2 (mem_degreeLT.1 f.2)
      refine mem_NS.2 ⟨?_, by rw [map_smul, map_smul, g2, smul_zero], by simp⟩
      rw [← mul_smul]
      exact smul_mem_Lev (by have := natDegree_mul_le (p := f.1) (q := G); omega) hf
  have inj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun f h => by
    have : f.1 * (G * φ.1) = 0 := congrArg (fun a : NS d x U ∅ ψ v S => a.1.1) h
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_right (mul_ne_zero g1.ne_zero h0))
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [(degreeLTEquiv B m).finrank_eq, finrank_fin_fun] at this
  omega

theorem pass_fit (hM : Gap B M 2) (hS : Tr x S) {φ : Vec B W} (h0 : φ.1 ≠ 0) (hf : ∀ p ∈ S, Fits x U φ p)
    {m : ℕ} (hm : nrm d φ + ord B (defect ψ v φ) ≤ m) :
    1 / (Fintype.card B : ℝ) ^ (s * m) ≤
      Pr fun γ : M × ((∅ : Finset W) → B) →ₗ[B] Fin s → B => ∃ g, ∀ p ∈ S, Agrees d x U ∅ ψ v γ g p := by
  have q := Q_gt (B := B)
  rcases le_total d #S with hd | hd
  · rw [PolyMultLevels.Pr_congr fun γ => agrees_iff hM hS hd γ, Pr_kills]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ q.le (Nat.mul_le_mul_left _ ((cost_le_fit hM hS hd h0 hf).trans hm)))
  · refine le_trans ?_ (PolyMultLevels.Pr_mono (E := fun γ => ∀ a ∈ (⊥ : Submodule B _), γ a = 0)
      fun γ _ => interp_points ∅ hS hd γ)
    rw [Pr_kills]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q.le (by simp))

lemma nrm_le_of {φ : Vec B W} {m : ℕ} (h1 : φ.1.natDegree ≤ m) (h2 : ∀ i, (φ.2 i).natDegree ≤ d + m) :
    nrm d φ ≤ m := PinProtocolCounts.nrm_le.2 ⟨h1, h2⟩

theorem false_claim (hM : Gap B M 2) (hS : Tr x S) {f : W → B[X]} (hf : ∀ i, (f i).natDegree ≤ d)
    (hU : ∀ p ∈ S, ∀ i, U p i = (f i).eval (x p)) (v₀ : M) :
    1 / (Fintype.card B : ℝ) ^ (s * ord B v₀) ≤ Pr fun γ : M × ((∅ : Finset W) → B) →ₗ[B] Fin s → B =>
      ∃ g, ∀ p ∈ S, Agrees d x U ∅ ψ (∑ i, f i • ψ i + v₀) γ g p := by
  refine pass_fit (φ := (1, f)) hM hS one_ne_zero (fun p hp i => by simp [hU p hp]) ?_
  have := nrm_le_of (d := d) (φ := ((1 : B[X]), f)) (m := 0) (by simp) hf
  have e : defect ψ (∑ i, f i • ψ i + v₀) ((1 : B[X]), f) = (-LinearMap.id : M →ₗ[B[X]] M) v₀ := by
    simp [defect_apply]
  have := ord_map_le (B := B) (-LinearMap.id : M →ₗ[B[X]] M) v₀
  rw [e]; omega

theorem pole (hM : Gap B M 2) (hS : Tr x S) {θ : B} {P : W → B[X]} (hP : ∀ i, (P i).natDegree ≤ d + 1)
    (hθ : ∀ p ∈ S, x p ≠ θ) (hU : ∀ p ∈ S, ∀ i, U p i = (P i).eval (x p) / (x p - θ))
    (hv : (X - C θ : B[X]) • v = ∑ i, P i • ψ i) :
    1 / (Fintype.card B : ℝ) ^ s ≤ Pr fun γ : M × ((∅ : Finset W) → B) →ₗ[B] Fin s → B =>
      ∃ g, ∀ p ∈ S, Agrees d x U ∅ ψ v γ g p := by
  have := pass_fit (d := d) (s := s) (U := U) (ψ := ψ) (v := v) (φ := (X - C θ, P)) (m := 1) hM hS
    (X_sub_C_ne_zero θ) (fun p hp i => by
      have := sub_ne_zero.2 (hθ p hp)
      simp only [hU p hp, eval_sub, eval_X, eval_C]; field_simp) (by
      rw [ord_eq_zero.2 (by rw [defect_apply, hv, sub_self])]
      exact nrm_le_of (by simp) hP)
  rwa [mul_one] at this

theorem honest_pass (hM : Gap B M 2) (hS : Tr x S) {f : W → B[X]} (hf : ∀ i, (f i).natDegree ≤ d)
    (hU : ∀ p ∈ S, ∀ i, U p i = (f i).eval (x p)) (hv : v = ∑ i, f i • ψ i)
    (γ : M × ((∅ : Finset W) → B) →ₗ[B] Fin s → B) : ∃ g, ∀ p ∈ S, Agrees d x U ∅ ψ v γ g p := by
  rcases le_total d #S with hd | hd
  swap
  · exact interp_points ∅ hS hd γ
  have : Module.Finite B M := Module.Finite.of_finite
  have c := cost_le_fit (U := U) (ψ := ψ) (v := v) (φ := (1, f)) hM hS hd one_ne_zero fun p hp i => by simp [hU p hp]
  have := nrm_le_of (d := d) (φ := ((1 : B[X]), f)) (m := 0) (by simp) hf
  rw [ord_eq_zero.2 (by simp [defect_apply, hv])] at c
  have z : IS d x U ∅ ψ v S = ⊥ := Submodule.finrank_eq_zero.1 (by unfold cost at c; omega)
  exact (agrees_iff hM hS hd γ).2 fun a ha => by rw [z] at ha; simp [show a = 0 from ha]

theorem long_list {R : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
    (hR : Gap B R 2) (ψ : W → R) {As : ℕ} (F : Finset (W → B[X])) (hF : Nat.card R < #F)
    (h : ∀ f ∈ F, (∀ i, (f i).natDegree ≤ d) ∧ ∃ S, Tr x S ∧ #S = As ∧ ∀ p ∈ S, ∀ i, U p i = (f i).eval (x p)) :
    ∃ v : R, ∃ f₁ ∈ F, ∃ f₂ ∈ F, f₁ ≠ f₂ ∧ ∀ f ∈ ({f₁, f₂} : Set (W → B[X])), Gap B M 2 → ∀ ψ' : W → M,
      ∀ γ : (R × M) × ((∅ : Finset W) → B) →ₗ[B] Fin s → B, ∃ g S, Tr x S ∧ #S = As ∧
        ∀ p ∈ S, Fits x U (1, f) p ∧ Agrees d x U ∅ (fun i => (ψ i, ψ' i)) (v, ∑ i, f i • ψ' i) γ g p := by
  have := Fintype.ofFinite R
  obtain ⟨f₁, h1, f₂, h2, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := F) (t := (univ : Finset R))
    (by rwa [card_univ, ← Nat.card_eq_fintype_card]) (f := fun f => ∑ i, f i • ψ i) fun _ _ => mem_univ _
  refine ⟨∑ i, f₁ i • ψ i, f₁, h1, f₂, h2, ne, fun f hf hM ψ' γ => ?_⟩
  have k : f ∈ F ∧ ∑ i, f₁ i • ψ i = ∑ i, f i • ψ i := by
    rcases hf with rfl | rfl
    exacts [⟨h1, rfl⟩, ⟨h2, e⟩]
  obtain ⟨a, S, s1, s2, s3⟩ := h f k.1
  obtain ⟨g, hg⟩ := honest_pass (ψ := fun i => (ψ i, ψ' i)) (v := (∑ i, f₁ i • ψ i, ∑ i, f i • ψ' i))
    (hR.prod hM) s1 a s3 (by rw [k.2]; ext <;> simp [Prod.fst_sum, Prod.snd_sum]) γ
  exact ⟨g, S, s1, s2, fun p hp => ⟨fun i => by simp [s3 p hp], hg p hp⟩⟩
end ProjQuotientTest
