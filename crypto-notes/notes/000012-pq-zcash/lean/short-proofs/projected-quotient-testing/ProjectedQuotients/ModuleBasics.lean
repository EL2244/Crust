import ProjectedQuotients.SampleLawDefinitions
import PolyMultipliers.UniformProbability
import Support.TransversalLevelDefs
/-! Modules: gap, order, inverses, and bridges. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
section
variable {B : Type} [Field B] {W : Type} [Fintype W]
  {R : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]

lemma aeval_lsmul (f : B[X]) (v : R) : aeval (Algebra.lsmul B B R (X : B[X])) f v = f • v := by
  rw [aeval_algHom_apply, aeval_X_left_apply]; rfl

lemma defect_apply (ψ : W → R) (v : R) (φ : Vec B W) : defect ψ v φ = ∑ i, φ.2 i • ψ i - φ.1 • v := rfl

variable [Finite R]
lemma min_monic : (minpoly B (Algebra.lsmul B B R (X : B[X]))).Monic :=
  have : Module.Finite B R := Module.Finite.of_finite
  minpoly.monic (LinearMap.isIntegral _)
lemma min_smul (v : R) : minpoly B (Algebra.lsmul B B R (X : B[X])) • v = 0 := by
  rw [← aeval_lsmul, minpoly.aeval]; rfl

/-- the working form of the gap -/
theorem gap_iff {c : ℕ} : Gap B R c ↔ ∀ G : B[X], G ≠ 0 → G.natDegree < c → ∀ v : R, G • v = 0 → v = 0 := by
  constructor
  · intro h G hG hd v hv
    have : IsCoprime G (minpoly B (Algebra.lsmul B B R (X : B[X]))) :=
      isCoprime_of_irreducible_dvd (by simp [hG]) fun p hp h1 h2 =>
        absurd ((h p hp h2).trans (natDegree_le_of_dvd h1 hG)) (by omega)
    obtain ⟨a, b, e⟩ := this
    rw [← one_smul B[X] v, ← e, add_smul, mul_smul, mul_smul, hv, min_smul]; simp
  · rintro h p hp ⟨q, e⟩
    by_contra hc
    have hm := (min_monic (B := B) (R := R)).ne_zero
    have hq : q ≠ 0 := by rintro rfl; simp [e] at hm
    have : aeval (Algebra.lsmul B B R (X : B[X])) q = 0 := by
      ext v
      rw [aeval_lsmul]
      exact h p hp.ne_zero (by omega) _ (by rw [← mul_smul, ← e, min_smul])
    have h1 := natDegree_le_of_dvd (minpoly.dvd B _ this) hq
    rw [e, natDegree_mul hp.ne_zero hq] at h1
    have := hp.natDegree_pos
    omega

lemma Gap.mono {c c' : ℕ} (h : Gap B R c) (hc : c' ≤ c) : Gap B R c' := fun p hp hd => hc.trans (h p hp hd)

lemma Gap.prod {R' : Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R']
    [Finite R'] {c : ℕ} (h : Gap B R c) (h' : Gap B R' c) : Gap B (R × R') c :=
  gap_iff.2 fun G hG hd v hv => Prod.ext (gap_iff.1 h G hG hd _ (congrArg Prod.fst hv))
    (gap_iff.1 h' G hG hd _ (congrArg Prod.snd hv))

lemma ord_le {v : R} {G : B[X]} (hG : G ≠ 0) (h : G • v = 0) : ord B v ≤ G.natDegree :=
  Nat.sInf_le ⟨G * C G.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hG, by rw [mul_comm, mul_smul, h, smul_zero],
    natDegree_mul_leadingCoeff_inv _ hG⟩

/-- the generator of the annihilator -/
lemma ord_spec (v : R) : ∃ G : B[X], G.Monic ∧ G • v = 0 ∧ G.natDegree = ord B v ∧
    ∀ f : B[X], f • v = 0 → G ∣ f := by
  obtain ⟨G, h1, h2, h3⟩ : ord B v ∈ {m | ∃ G : B[X], G.Monic ∧ G • v = 0 ∧ G.natDegree = m} :=
    Nat.sInf_mem ⟨_, _, min_monic, min_smul v, rfl⟩
  refine ⟨G, h1, h2, h3, fun f hf => ?_⟩
  rw [← modByMonic_eq_zero_iff_dvd h1]
  by_contra h0
  have e : (f %ₘ G) • v = 0 := by
    have := modByMonic_add_div f G
    rw [← this, add_smul, mul_comm, mul_smul, h2, smul_zero, add_zero] at hf
    exact hf
  have := ord_le h0 e
  have := natDegree_lt_natDegree h0 (degree_modByMonic_lt f h1)
  omega

lemma ord_eq_zero {v : R} : ord B v = 0 ↔ v = 0 := by
  constructor
  · intro h
    obtain ⟨G, h1, h2, h3, -⟩ := ord_spec (B := B) v
    rw [h, h1.natDegree_eq_zero] at h3
    simpa [h3] using h2
  · rintro rfl
    exact Nat.le_zero.1 ((ord_le (G := 1) one_ne_zero (by simp)).trans (by simp))

lemma Gap.le_ord {c : ℕ} (h : Gap B R c) {v : R} (hv : v ≠ 0) : c ≤ ord B v := by
  obtain ⟨G, h1, h2, h3, -⟩ := ord_spec (B := B) v
  by_contra hc
  exact hv (gap_iff.1 h G h1.ne_zero (by omega) v h2)

lemma ord_comb_le (f f' : B[X]) (v v' : R) : ord B (f • v + f' • v') ≤ ord B v + ord B v' := by
  obtain ⟨G, h1, h2, h3, -⟩ := ord_spec (B := B) v
  obtain ⟨G', h1', h2', h3', -⟩ := ord_spec (B := B) v'
  rw [← h3, ← h3', ← h1.natDegree_mul h1']
  refine ord_le (h1.mul h1').ne_zero ?_
  rw [smul_add, smul_comm _ f, smul_comm _ f', mul_smul G G' v', h2', mul_comm, mul_smul, h2]; simp

/-- a `B[X]`-linear map does not raise the order -/
lemma ord_map_le {R' : Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R']
    [Finite R'] (L : R →ₗ[B[X]] R') (v : R) : ord B (L v) ≤ ord B v := by
  obtain ⟨G, h1, h2, h3, -⟩ := ord_spec (B := B) v
  exact h3 ▸ ord_le h1.ne_zero (by rw [← map_smul, h2, map_zero])

lemma unit_of_inj {Z : B[X]} (h : ∀ v : R, Z • v = 0 → v = 0) : IsUnit (algebraMap B[X] (End B[X] R) Z) := by
  rw [Module.End.isUnit_iff]
  have : Function.Injective (algebraMap B[X] (End B[X] R) Z) := (injective_iff_map_eq_zero _).2 h
  exact ⟨this, Finite.injective_iff_surjective.1 this⟩
lemma smul_inv {Z : B[X]} (h : ∀ v : R, Z • v = 0 → v = 0) (v : R) : Z • inv Z v = v :=
  congrArg (fun f : End B[X] R => f v) (Ring.mul_inverse_cancel _ (unit_of_inj h))
lemma inv_smul {Z : B[X]} (h : ∀ v : R, Z • v = 0 → v = 0) (v : R) : inv Z (Z • v) = v := by
  rw [map_smul, smul_inv h]

lemma Gap.lin (h : Gap B R 2) (a : B) (v : R) (e : (X - C a : B[X]) • v = 0) : v = 0 :=
  gap_iff.1 h _ (X_sub_C_ne_zero a) (by simp) v e
lemma Gap.lin' (h : Gap B R 2) (a : B) (v : R) (e : (C a - X : B[X]) • v = 0) : v = 0 :=
  h.lin a v (by rw [← neg_sub, neg_smul, e, neg_zero])
lemma Gap.Z {ι : Type} (h : Gap B R 2) (x : ι → B) (S : Finset ι) (v : R) (e : Z x S • v = 0) : v = 0 := by
  induction S using Finset.induction_on generalizing v with
  | empty => simpa [ProjQuotientTest.Z] using e
  | insert p S hp ih =>
    rw [ProjQuotientTest.Z, prod_insert hp, mul_smul] at e
    exact ih v (h.lin _ _ e)
end

/-! ### bridges -/
lemma Pr_cast {Ω : Type} [Fintype Ω] (E : Ω → Prop) : Pr E = (UniformProbability.Pr E : ℚ) := by
  unfold Pr UniformProbability.Pr; push_cast; congr
lemma Ex_cast {Ω : Type} [Fintype Ω] (f : Ω → ℚ) : Ex (fun o => (f o : ℝ)) = (SampledLists.Ex f : ℚ) := by
  unfold Ex SampledLists.Ex; push_cast; rfl

variable {B W ι : Type} [Field B] [Fintype W] [Fintype ι] {d : ℕ} {x : ι → B} {U : ι → W → B}
lemma mem_Lev {S : Finset ι} {j : ℕ} {φ : Vec B W} : φ ∈ Lev d x U S j ↔
    φ.1.degree < j ∧ (∀ i, (φ.2 i).degree < (d + j : ℕ)) ∧ ∀ p ∈ S, Fits x U φ p := Iff.rfl
lemma Lev_eq (S : Finset ι) (j : ℕ) : Lev d x U S j = SampledLists.Vs x U d S j := by
  ext φ
  rw [mem_Lev, degree_lt_iff_coeff_zero]
  simp only [degree_lt_iff_coeff_zero]
  rfl
lemma Z_eq (S : Finset ι) : Z x S = PinProtocolCounts.Z x S := rfl
lemma Tr_eq (S : Finset ι) : Tr x S = PinProtocolCounts.Tr x S := rfl
lemma nrm_eq (φ : Vec B W) : nrm d φ = PinProtocolCounts.nrm d φ := rfl
lemma miss_eq (As : ℕ) (φ : Vec B W) : miss x U As φ = PinProtocolCounts.uu x U As φ := by
  unfold miss PinProtocolCounts.uu PinProtocolCounts.Ag Fits; congr
lemma bvec_eq (T : Finset ι) (a b : Vec B W) : bvec x T a b = SampledLists.beta x T b a := by
  funext i; simp [bvec, SampledLists.beta, PinProtocolCounts.cross, Z_eq, mul_comm]

lemma isFrac_iff {φ : Vec B W} : IsFrac φ ↔ PinProtocolCounts.Red φ := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨g, φ', h3, h4, h5⟩ := PinProtocolCounts.reduce φ h1.ne_zero
    have hg : g = 1 := by
      have hm : g.Monic := h3.1.of_mul_monic_left (by rw [mul_comm, ← h4]; exact h1)
      exact hm.eq_one_of_isUnit (h2 g ⟨_, h4⟩ fun i => ⟨_, h5 i⟩)
    have : φ = φ' := Prod.ext (by simp [h4, hg]) (funext fun i => by simp [h5, hg])
    exact this ▸ h3
  · rintro ⟨h1, a, b, e⟩
    exact ⟨h1, fun g h2 h3 => isUnit_of_dvd_one
      (e ▸ dvd_add (h2.mul_left _) (dvd_sum fun i _ => (h3 i).mul_left _))⟩

lemma indep_of_cross {a b : Vec B W} (h : PinProtocolCounts.cross a b ≠ 0) : LinearIndependent B[X] ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e1 : s * a.1 + t * b.1 = 0 := congrArg Prod.fst e
  have e2 : ∀ i, s * a.2 i + t * b.2 i = 0 := fun i => congrFun (congrArg Prod.snd e) i
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hi : a.2 i * b.1 - b.2 i * a.1 ≠ 0 := hi
  exact ⟨(mul_eq_zero.1 (show s * (a.2 i * b.1 - b.2 i * a.1) = 0 by
      linear_combination b.1 * e2 i - b.2 i * e1)).resolve_right hi,
    (mul_eq_zero.1 (show t * (a.2 i * b.1 - b.2 i * a.1) = 0 by
      linear_combination a.2 i * e1 - a.1 * e2 i)).resolve_right hi⟩

lemma cross_of_indep {a b : Vec B W} (ha : a.1 = 0 → a = 0) (h : LinearIndependent B[X] ![a, b]) :
    PinProtocolCounts.cross a b ≠ 0 := by
  intro e
  rw [LinearIndependent.pair_iff] at h
  have := (h b.1 (-a.1) (Prod.ext (by simp [mul_comm]) (funext fun i => by
    have : a.2 i * b.1 - b.2 i * a.1 = 0 := congrFun e i
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero,
      Pi.zero_apply]
    linear_combination this))).2
  have h0 := ha (neg_eq_zero.1 this)
  exact one_ne_zero (h 1 0 (by simp [h0])).1

lemma Lev_det {T : Finset ι} (hT : Tr x T) {j : ℕ} (hc : d + j ≤ #T) {φ : Vec B W} (h : φ ∈ Lev d x U T j)
    (e : φ.1 = 0) : φ = 0 := SampledLists.Vs_det hT hc (Lev_eq (d := d) (x := x) (U := U) T j ▸ h) e

lemma rank2_iff {T : Finset ι} (hT : Tr x T) {j : ℕ} (hc : d + j ≤ #T) {𝒦 : Submodule B (Vec B W)}
    (h : 𝒦 ≤ Lev d x U T j) : Rank2 𝒦 ↔ SampledLists.Rk2 𝒦 :=
  ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, cross_of_indep (Lev_det hT hc (h ha)) e⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, indep_of_cross e⟩⟩
end ProjQuotientTest
