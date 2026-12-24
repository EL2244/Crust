import Proof.Weil.Ring
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.DirectSum.Finite

/-! # Zeros of a function, and independence over powers -/
namespace HashToGroup.Proof.Weil
open Polynomial
variable {K : Type*} [Field K] {g h : K[X]}

/-- The norm down to `K[x]`. -/
noncomputable def nrm (f : R2 g h) : K[X] := QuadraticAlgebra.norm (QuadraticAlgebra.norm f)

theorem algebra_norm_quad {R : Type*} [CommRing R] {a b : R} (z : QuadraticAlgebra R a b) :
    Algebra.norm R z = QuadraticAlgebra.norm z := by
  rw [← QuadraticAlgebra.det_toLinearMap_eq_norm, Algebra.norm_apply]
  congr 1

theorem algebra_norm_eq (f : R2 g h) : Algebra.norm K[X] f = nrm f := by
  rw [← Algebra.norm_norm (S := R1 g), algebra_norm_quad, algebra_norm_quad, nrm]

theorem nrm_eq (f : R2 g h) : nrm f =
    (f.re.re ^ 2 + g * f.re.im ^ 2 - h * (f.im.re ^ 2 + g * f.im.im ^ 2)) ^ 2
      - g * (2 * f.re.re * f.re.im - 2 * h * f.im.re * f.im.im) ^ 2 := by
  simp [nrm, QuadraticAlgebra.norm_def, QuadraticAlgebra.algebraMap_eq]
  ring

theorem natDegree_nrm_le {n : ℕ} {f : R2 g h} (hf : f ∈ Lsp g h n) :
    (nrm f).natDegree ≤ 4 * n + 2 * (g.natDegree + h.natDegree) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  rw [nrm_eq]
  set A := f.re.re
  set B := f.re.im
  set Cc := f.im.re
  set D := f.im.im
  have sq : ∀ {P : K[X]} {m : ℕ}, P.natDegree ≤ m → (P ^ 2).natDegree ≤ 2 * m := fun hP =>
    natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hP)
  have mul : ∀ {P Q : K[X]} {m k : ℕ}, P.natDegree ≤ m → Q.natDegree ≤ k → (P * Q).natDegree ≤ m + k :=
    fun hP hQ => natDegree_mul_le.trans (Nat.add_le_add hP hQ)
  have add : ∀ {P Q : K[X]} {m : ℕ}, P.natDegree ≤ m → Q.natDegree ≤ m → (P + Q).natDegree ≤ m :=
    fun hP hQ => (natDegree_add_le _ _).trans (max_le hP hQ)
  have sub : ∀ {P Q : K[X]} {m : ℕ}, P.natDegree ≤ m → Q.natDegree ≤ m → (P - Q).natDegree ≤ m :=
    fun hP hQ => (natDegree_sub_le _ _).trans (max_le hP hQ)
  have two : (2 : K[X]).natDegree ≤ 0 := by simp
  have e1 : (A ^ 2 + g * B ^ 2).natDegree ≤ g.natDegree + 2 * n :=
    add ((sq h1).trans (by omega)) (mul le_rfl (sq h2))
  have e2 : (Cc ^ 2 + g * D ^ 2).natDegree ≤ g.natDegree + 2 * n :=
    add ((sq h3).trans (by omega)) (mul le_rfl (sq h4))
  have e3 : (A ^ 2 + g * B ^ 2 - h * (Cc ^ 2 + g * D ^ 2)).natDegree ≤ h.natDegree + (g.natDegree + 2 * n) :=
    sub (e1.trans (by omega)) (mul le_rfl e2)
  have e4 : (2 * A * B - 2 * h * Cc * D).natDegree ≤ h.natDegree + 2 * n :=
    sub ((mul (mul two h1) h2).trans (by omega)) ((mul (mul (mul two le_rfl) h3) h4).trans (by omega))
  exact sub ((sq e3).trans (by omega)) ((mul le_rfl (sq e4)).trans (by omega))

theorem dvd_nrm (f : R2 g h) : f ∣ algebraMap K[X] (R2 g h) (nrm f) := by
  rw [IsScalarTower.algebraMap_apply K[X] (R1 g) (R2 g h), nrm,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  exact Dvd.dvd.mul_right (Dvd.intro _ rfl) _

theorem nrm_ne_zero (G : Good g h) {f : R2 g h} (h0 : f ≠ 0) : nrm f ≠ 0 := by
  haveI := G.isDomain
  haveI : Module.Free K[X] (R2 g h) := Module.Free.trans (S := R1 g)
  haveI : Module.Finite K[X] (R2 g h) := Module.Finite.trans (R1 g) _
  rw [← algebra_norm_eq]
  exact Algebra.norm_ne_zero_iff.2 h0

theorem card_zeros_le (G : Good g h) {n : ℕ} {f : R2 g h} (hf : f ∈ Lsp g h n) (h0 : f ≠ 0)
    (S : Finset (K × K × K)) (hS : ∀ Z ∈ S, ∃ hZ : OnY g h Z, ev hZ f = 0) :
    S.card ≤ 4 * n + 2 * (g.natDegree + h.natDegree) := by
  haveI := G.isDomain
  haveI : Module.Free K[X] (R2 g h) := Module.Free.trans (S := R1 g)
  haveI : Module.Finite K[X] (R2 g h) := Module.Finite.trans (R1 g) _
  let b := Module.Free.chooseBasis K[X] (R2 g h)
  have hr := finrank_quotient_span_eq_natDegree_norm (F := K) b h0
  haveI : FiniteDimensional K (R2 g h ⧸ Ideal.span ({f} : Set (R2 g h))) :=
    (Ideal.quotientEquivDirectSum K b (Ideal.span_singleton_eq_bot.not.2 h0)).symm.finiteDimensional
  have hc := card_algHom_le_finrank K (R2 g h ⧸ Ideal.span ({f} : Set (R2 g h))) K
  rw [hr, algebra_norm_eq] at hc
  refine le_trans ?_ (hc.trans (natDegree_nrm_le hf))
  let F : S → (R2 g h ⧸ Ideal.span ({f} : Set (R2 g h))) →ₐ[K] K := fun Z =>
    Ideal.Quotient.liftₐ _ (ev (hS Z.1 Z.2).1) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, (hS Z.1 Z.2).2, mul_zero])
  have hF : Function.Injective F := by
    intro Z Z' e
    have k : ∀ a, ev (hS Z.1 Z.2).1 a = ev (hS Z'.1 Z'.2).1 a := fun a => by
      have := congrArg (fun φ => φ (Ideal.Quotient.mk _ a)) e
      exact this
    have kx := k (rx g h)
    have ky := k (ry g h)
    have kw := k (rw g h)
    rw [ev_rx, ev_rx] at kx
    rw [ev_ry, ev_ry] at ky
    rw [ev_rw, ev_rw] at kw
    exact Subtype.ext (Prod.ext kx (Prod.ext ky kw))
  have := Nat.card_le_card_of_injective F hF
  simpa using this

theorem exists_sqrt_series [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (F : PowerSeries K)
    (hF : PowerSeries.constantCoeff F ≠ 0) : ∃ Y : PowerSeries K, Y ^ 2 = F := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff F) (n := 2) (by norm_num)
  have c0 : c ≠ 0 := by rintro rfl; apply hF; rw [← hc]; simp
  have H := (IsAdicComplete.henselianRing (PowerSeries K) (Ideal.span {PowerSeries.X})).is_henselian
    (X ^ 2 - C F) (monic_X_pow_sub_C F (by norm_num)) (PowerSeries.C c)
    (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      simp [hc])
    (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have e : (PowerSeries.constantCoeff (2 : PowerSeries K)) = 2 := map_ofNat _ 2
      simpa [c0, one_add_one_eq_two, e] using h2)
  obtain ⟨Y, hY, -⟩ := H
  refine ⟨Y, ?_⟩
  simpa [sub_eq_zero] using hY

/-- A homomorphism given by the images of `x`, `y` and `w`. -/
noncomputable def liftR {A : Type*} [CommRing A] [Algebra K A] (ψ : K[X] →ₐ[K] A) (Y W : A)
    (hY : Y ^ 2 = ψ g) (hW : W ^ 2 = ψ h) : R2 g h →ₐ[K] A where
  toFun f := ψ f.re.re + ψ f.re.im * Y + (ψ f.im.re + ψ f.im.im * Y) * W
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' u v := by
    simp [QuadraticAlgebra.algebraMap_eq, ← hY, ← hW]
    ring
  map_zero' := by simp
  map_add' u v := by simp; ring
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem liftR_algebraMap {A : Type*} [CommRing A] [Algebra K A] (ψ : K[X] →ₐ[K] A) (Y W : A)
    (hY : Y ^ 2 = ψ g) (hW : W ^ 2 = ψ h) (P : K[X]) :
    liftR ψ Y W hY hW (algebraMap K[X] (R2 g h) P) = ψ P := by
  rw [IsScalarTower.algebraMap_apply K[X] (R1 g) (R2 g h)]
  simp [liftR, QuadraticAlgebra.algebraMap_eq]

/-- Expansion at a point of the line over which both square roots are regular. -/
theorem exists_expansion [IsAlgClosed K] (G : Good g h) : ∃ φ : R2 g h →ₐ[K] PowerSeries K,
    ∀ (n s : ℕ) (f : R2 g h), f ∈ Lsp g h n → 4 * n + 2 * (g.natDegree + h.natDegree) < s →
      PowerSeries.X ^ s ∣ φ f → f = 0 := by
  have hg : g ≠ 0 := by rintro rfl; simpa using G.odd_g
  have hh : h ≠ 0 := by rintro rfl; simpa using G.odd_h
  obtain ⟨x0, hx0⟩ : ∃ x0 : K, (g * h).eval x0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero hg hh (Polynomial.funext (by simpa using hcon))
  rw [eval_mul] at hx0
  let ψ : K[X] →ₐ[K] PowerSeries K := (Polynomial.coeToPowerSeries.algHom K).comp (taylorAlgHom x0)
  have hψ : ∀ P, ψ P = ((taylor x0 P : K[X]) : PowerSeries K) := fun P => by
    simp [ψ, Polynomial.coeToPowerSeries.algHom_apply]
  have cc : ∀ P, PowerSeries.constantCoeff (ψ P) = P.eval x0 := fun P => by
    rw [hψ]; simp [taylor_coeff_zero]
  obtain ⟨Y, hY⟩ := exists_sqrt_series G.two (ψ g) (by rw [cc]; exact left_ne_zero_of_mul hx0)
  obtain ⟨W, hW⟩ := exists_sqrt_series G.two (ψ h) (by rw [cc]; exact right_ne_zero_of_mul hx0)
  refine ⟨liftR ψ Y W hY hW, fun n s f hf hs hd => ?_⟩
  by_contra h0
  have h1 := hd.trans (map_dvd (liftR ψ Y W hY hW) (dvd_nrm f))
  rw [liftR_algebraMap, hψ, PowerSeries.X_pow_dvd_iff] at h1
  have hN := nrm_ne_zero G h0
  have hT : taylor x0 (nrm f) ≠ 0 := fun e => hN (taylor_injective x0 (by simpa using e))
  have := h1 (taylor x0 (nrm f)).natDegree (by rw [natDegree_taylor]; exact (natDegree_nrm_le hf).trans_lt hs)
  rw [Polynomial.coeff_coe] at this
  exact hT (leadingCoeff_eq_zero.1 this)

theorem indep_pow [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] (G : Good g h) {n j : ℕ}
    (hn : 4 * n + 2 * (g.natDegree + h.natDegree) < p ^ j) {ι : Type*} [Fintype ι] (m u : ι → R2 g h)
    (hm : ∀ i, m i ∈ Lsp g h n) (hi : LinearIndependent K m) (hs : ∑ i, m i * u i ^ p ^ j = 0) : ∀ i, u i = 0 := by
  obtain ⟨φ, hφ⟩ := exists_expansion G
  haveI : CharP (PowerSeries K) p := charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective p
  have hs' : ∑ i, φ (m i) * φ (u i) ^ p ^ j = 0 := by
    have := congrArg φ hs
    simpa [map_sum] using this
  have key : ∀ e i, (PowerSeries.X : PowerSeries K) ^ e ∣ φ (u i) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      choose v hv using ih
      have hX : ((PowerSeries.X : PowerSeries K) ^ e) ^ p ^ j ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ PowerSeries.X_ne_zero)
      have h1 : ∑ i, φ (m i) * v i ^ p ^ j = 0 := by
        apply mul_left_cancel₀ hX
        rw [mul_zero, Finset.mul_sum, ← hs']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hv i, mul_pow]; ring
      have h2 : ∀ i, ∃ r, v i = PowerSeries.X * r + PowerSeries.C (PowerSeries.constantCoeff (v i)) :=
        fun i => ⟨_, PowerSeries.eq_X_mul_shift_add_const (v i)⟩
      choose r hr using h2
      set c : ι → K := fun i => PowerSeries.constantCoeff (v i) with hc
      have h3 : PowerSeries.X ^ p ^ j ∣ φ (∑ i, (c i ^ p ^ j) • m i) := by
        refine ⟨-∑ i, φ (m i) * r i ^ p ^ j, ?_⟩
        rw [mul_neg, eq_neg_iff_add_eq_zero, ← h1, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [hr i, add_pow_char_pow, mul_pow, ← map_pow]
        rw [map_smul, Algebra.smul_def, ← PowerSeries.C_eq_algebraMap]
        ring
      have h4 := hφ n _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)) hn h3
      have h5 := Fintype.linearIndependent_iff.1 hi _ h4
      intro i
      have h6 : c i = 0 := pow_eq_zero_iff (pow_ne_zero j (Fact.out : p.Prime).ne_zero) |>.1 (h5 i)
      refine ⟨r i, ?_⟩
      rw [hv i, hr i]
      have : PowerSeries.constantCoeff (v i) = 0 := h6
      rw [this, map_zero, add_zero, pow_succ, mul_assoc]
  intro i
  obtain ⟨k, hk⟩ := exists_Lsp (u i)
  exact hφ k _ _ hk (Nat.lt_succ_self _) (key _ i)

end HashToGroup.Proof.Weil
