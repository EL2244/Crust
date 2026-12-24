import LayoutProtocol.ProjectionSumcheck
/-! The layout of the honest prover exists. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs

section
variable {F B : Type} [Field F] [Field B] [Algebra F B]

lemma piX_coeff' (π : B →ₗ[F] F) (H : B[X]) (n : ℕ) : (piX π H).coeff n = π (H.coeff n) := by
  simp only [piX, Polynomial.sum, finsetSum_coeff, coeff_monomial, sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

lemma rd_exists (π : B →ₗ[F] F) {s : B[X]} (h : s.Monic) (h0 : 0 < s.natDegree) : ∃ rd : B[X] →ₗ[F] F[X],
    (∀ f, rd (s * f) = X * rd f) ∧ ∀ f : B[X], f.degree < s.natDegree → rd f = C (π (f.coeff (s.natDegree - 1))) := by
  set g : B[X][X] := s.map C - C X with hg
  have d1 : (C X : B[X][X]).degree < (s.map C).degree := by
    rw [h.degree_map]; exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 h0)
  have gm : g.Monic := (h.map C).sub_of_left d1
  have gd : g.degree = s.natDegree := by
    rw [hg, degree_sub_eq_left_of_degree_lt d1, h.degree_map, degree_eq_natDegree h.ne_zero]
  refine ⟨⟨⟨fun f => piX π ((f.map C %ₘ g).coeff (s.natDegree - 1)), fun a b => ?_⟩, fun c a => ?_⟩,
    fun f => ?_, fun f hf => ?_⟩
  · ext n; simp [piX_coeff', add_modByMonic]
  · ext n
    have : (c • a).map (C : B →+* B[X]) = (C (algebraMap F B c) : B[X]) • a.map C := by
      ext; simp [Algebra.smul_def]
    simp only [piX_coeff', this, smul_modByMonic, coeff_smul, smul_eq_mul, coeff_C_mul, RingHom.id_apply,
      ← Algebra.smul_def, map_smul]
  · have : (s * f).map (C : B →+* B[X]) = g * f.map C + (X : B[X]) • f.map C := by
      rw [Polynomial.map_mul, hg, smul_eq_C_mul]; ring
    show piX _ _ = X * piX _ _
    rw [this, add_modByMonic, self_mul_modByMonic gm, zero_add, smul_modByMonic, coeff_smul, smul_eq_mul]
    ext n
    cases n <;> simp [piX_coeff']
  · show piX _ _ = _
    rw [(modByMonic_eq_self_iff gm).2 (degree_map_le.trans_lt (gd ▸ hf)), coeff_map]
    ext n
    simp only [piX_coeff', coeff_C]
    split_ifs <;> simp

lemma horner {π : B →ₗ[F] F} {s : B[X]} {μ : ℕ} (h : s.Monic) (hd : s.natDegree = μ) {rd : B[X] →ₗ[F] F[X]}
    (h1 : ∀ f, rd (s * f) = X * rd f) (h2 : ∀ f : B[X], f.degree < μ → rd f = C (π (f.coeff (μ - 1))))
    {p : ℕ} (hp : p < μ) (a : B) {f : B[X]} (hf : f.degree < μ) :
    rd (C a * (s /ₘ X ^ (p + 1)) * f) = C (π (a * f.coeff p)) := by
  have e := modByMonic_add_div s (X ^ (p + 1))
  have lo : (s %ₘ X ^ (p + 1)).degree < (p + 1 : ℕ) := by
    rw [← degree_X_pow (R := B)]; exact degree_modByMonic_lt _ (monic_X_pow _)
  have hi : (s /ₘ X ^ (p + 1)).natDegree = μ - (p + 1) := by
    rw [natDegree_divByMonic _ (monic_X_pow _), hd, natDegree_X_pow]
  have z : ∀ g : B[X], g.degree < (μ - 1 : ℕ) → rd g = 0 := fun g hg => by
    rw [h2 g (deg_lt_mono hg (Nat.sub_le _ _)), coeff_eq_zero_of_degree_lt hg]; simp
  have key : ∀ n < μ, ∀ b : B, rd (C b * (s /ₘ X ^ (p + 1)) * X ^ n) = if n = p then C (π b) else 0 := by
    intro n hn b
    have dd : (C b * (s /ₘ X ^ (p + 1)) * X ^ n).natDegree ≤ μ - (p + 1) + n :=
      natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans hi.le) (natDegree_X_pow_le _))
    rcases lt_trichotomy n p with c | rfl | c
    · rw [if_neg c.ne]
      exact z _ ((deg_lt_iff _ _).2 (.inr (by omega)))
    · rw [if_pos rfl, h2 _ ((deg_lt_iff _ _).2 (.inr (by omega))), coeff_mul_X_pow', if_pos (by omega),
        coeff_C_mul, show μ - 1 - n = (s /ₘ X ^ (n + 1)).natDegree by omega, coeff_natDegree,
        leadingCoeff_divByMonic_of_monic (monic_X_pow _) (by
          rw [degree_X_pow, degree_eq_natDegree h.ne_zero, hd]; exact_mod_cast hp), h.leadingCoeff, mul_one]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt c
      have dj : (C b * X ^ j : B[X]).natDegree ≤ j := natDegree_C_mul_X_pow_le _ _
      rw [if_neg c.ne', show C b * (s /ₘ X ^ (p + 1)) * X ^ (p + j + 1) =
        s * (C b * X ^ j) - C b * X ^ j * (s %ₘ X ^ (p + 1)) by linear_combination (C b * X ^ j) * e,
        map_sub, h1, z _ ((deg_lt_iff _ _).2 (.inr (by omega))), z _ (deg_mul_lt dj lo (by omega))]
      simp
  have hn : f.natDegree < μ := by
    rcases (deg_lt_iff _ _).1 hf with rfl | h
    exacts [by simp; omega, h]
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hn, mul_sum, map_sum]
  rw [sum_congr rfl fun n hn => (congrArg rd (by rw [C_mul]; ring)).trans
    (key n (mem_range.1 hn) (a * f.coeff n)), sum_ite_eq', if_pos (mem_range.2 hp)]

lemma step_down {s f : B[X]} (h : s.Monic) {μ n : ℕ} (hd : s.natDegree = μ) (hf : f.degree < (μ * (n + 1) : ℕ)) :
    (f /ₘ s).degree < (μ * n : ℕ) ∧ (f %ₘ s).degree < μ := by
  refine ⟨?_, by rw [← hd, ← degree_eq_natDegree h.ne_zero]; exact degree_modByMonic_lt _ h⟩
  rw [deg_lt_iff] at *
  rcases hf with rfl | hf
  · simp
  by_cases c : f.degree < s.degree
  · exact .inl ((divByMonic_eq_zero_iff h).2 c)
  · have := natDegree_le_natDegree (not_lt.1 c)
    rw [natDegree_divByMonic _ h, mul_add] at *
    omega
end

variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

theorem layout_exists {E : Type} [Fintype E] (e : Basis E F B) (σ : F[X]) (h1 : σ.Monic) (h2 : σ.natDegree = μ)
    (hμ : 1 ≤ μ) : ∃ y : Layout F B (E × Fin μ) μ k₀, y.σ = σ ∧ (∀ g, y.pr g = g %ₘ X ^ k₀) ∧
      ∀ f : B[X], f = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * y.lift (y.cmp f j) := by
  have : Module.Finite F B := Module.Finite.of_finite
  have sm : (σ.map (algebraMap F B)).Monic := h1.map _
  have sd : (σ.map (algebraMap F B)).natDegree = μ := by rw [natDegree_map, h2]
  obtain ⟨rd, r1, r2⟩ := rd_exists (Algebra.trace F B) sm (by omega)
  rw [sd] at r2
  set s := σ.map (algebraMap F B) with hs
  let β : E × Fin μ → B[X] := fun j => C (e.traceDual j.1) * (s /ₘ X ^ (j.2 + 1 : ℕ))
  have low : ∀ j (f : B[X]), f.degree < μ → rd (β j * f) = C (e.repr (f.coeff j.2) j.1) := fun j f hf => by
    rw [horner sm sd r1 r2 j.2.2 _ hf]
    congr 1
    conv_lhs => rw [← e.sum_repr (f.coeff j.2), mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, Basis.trace_traceDual_mul, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]
  have st : ∀ j f, rd (β j * f) = X * rd (β j * (f /ₘ s)) + rd (β j * (f %ₘ s)) := fun j f => by
    rw [← r1, ← map_add]
    congr 1
    linear_combination (-β j) * modByMonic_add_div f s
  have both : ∀ (n : ℕ) (f : B[X]), f.degree < (μ * n : ℕ) → (∀ j, (rd (β j * f)).degree < n) ∧
      f = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * aeval s (rd (β j * f)) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      obtain rfl : f = 0 := by simpa using (deg_lt_iff _ _).1 hf
      simp
    | succ n ih =>
      intro f hf
      obtain ⟨a, b⟩ := step_down sm sd hf
      obtain ⟨i1, i2⟩ := ih _ a
      refine ⟨fun j => ?_, ?_⟩
      · rw [st, low j _ b]
        exact deg_add_lt (deg_mul_lt natDegree_X_le (i1 j) le_rfl) ((deg_lt_iff _ _).2 (.inr (by simp)))
      · have hn : (f %ₘ s).natDegree < μ := by
          rcases (deg_lt_iff _ _).1 b with h | h
          exacts [by rw [h]; simp; omega, h]
        have e3 : f %ₘ s = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * aeval s (rd (β j * (f %ₘ s))) := by
          simp only [fun j => low j _ b, aeval_C]
          rw [Fintype.sum_prod_type_right]
          conv_lhs => rw [(f %ₘ s).as_sum_range_C_mul_X_pow' hn, ← Fin.sum_univ_eq_sum_range
            (fun i => C ((f %ₘ s).coeff i) * X ^ i)]
          refine sum_congr rfl fun p _ => ?_
          conv_lhs => rw [← e.sum_repr ((f %ₘ s).coeff p), map_sum, sum_mul]
          refine sum_congr rfl fun u _ => ?_
          rw [Algebra.smul_def, C_mul, Polynomial.algebraMap_apply]; ring
        simp only [fun j => st j f, map_add, map_mul, aeval_X, mul_add, sum_add_distrib, mul_left_comm _ s,
          ← mul_sum, ← i2, ← e3]
        rw [add_comm, modByMonic_add_div]
  refine ⟨⟨σ, h1, h2, rd, r1, β, fun j => (deg_lt_iff _ _).2 (.inr ((natDegree_C_mul_le _ _).trans_lt ?_)),
    fun j f n hf => (both n f hf).1 j, modByMonicHom (X ^ k₀), fun g => ?_, fun g hg => ?_⟩, rfl,
    fun _ => rfl, fun f => ?_⟩
  · rw [natDegree_divByMonic _ (monic_X_pow _), sd, natDegree_X_pow]; omega
  · rw [← degree_X_pow (R := F)]; exact degree_modByMonic_lt _ (monic_X_pow _)
  · exact (modByMonic_eq_self_iff (monic_X_pow _)).2 (by rwa [degree_X_pow])
  · simp only [lift_eq]
    exact (both (f.natDegree + 1) f ((deg_lt_iff _ _).2 (.inr (by nlinarith)))).2
end ClaimLayer.LayerProofs
