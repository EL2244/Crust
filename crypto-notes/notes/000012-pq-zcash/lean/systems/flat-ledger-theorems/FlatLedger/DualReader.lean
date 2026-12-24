import Mathlib
/-! Components, dual multipliers and rd for any monic sigma. -/
open Finset Polynomial
set_option linter.deprecated false
namespace TraceReader
/-- Components of B[X] over k[T], T = io X (T = X at mu = 1, T = s(X) for long columns). -/
structure Reader (k B : Type*) [Field k] [Field B] [Algebra k B] (C : Type*) [Fintype C] (μ d : ℕ) where
  io : k[X] →ₐ[k] B[X]
  el : C → B[X]
  du : C → B[X]
  comp : C → B[X] →ₗ[k] k[X]
  rd : B[X] →ₗ[k] k[X]
  pos : 0 < μ
  dpos : 0 < d
  io_deg : ∀ g, (io g).natDegree = μ * g.natDegree
  io_ne : ∀ g, g ≠ 0 → io g ≠ 0
  el_deg : ∀ c, (el c).natDegree < μ
  du_deg : ∀ c, (du c).natDegree < μ
  rd_io : ∀ g f, rd (io g * f) = g * rd f
  rd_du : ∀ c f, rd (du c * f) = comp c f
  comp_deg : ∀ c (f : B[X]) (n : ℕ), f.degree < (μ * n : ℕ) → (comp c f).degree < n
  recon : ∀ f, f = ∑ c, el c * io (comp c f)
  comp_el : ∀ c (g : C → k[X]), comp c (∑ c', el c' * io (g c')) = g c
  norm : ∀ D : B[X], D ≠ 0 → ∃ ν : k[X], ν ≠ 0 ∧ ν.natDegree ≤ d * D.natDegree ∧ D ∣ io ν
variable {k B : Type*} [Field k] [Field B] [Algebra k B]
section adic
variable (s : B[X]) (μ : ℕ)
noncomputable def Phi : (Fin μ → B[X]) →ₗ[B] B[X] where
  toFun g := ∑ p : Fin μ, X ^ (p : ℕ) * (g p).comp s
  map_add' a b := by simp [mul_add, sum_add_distrib]
  map_smul' c a := by simp [smul_sum]
variable {s μ} (hs : s.Monic) (hd : s.natDegree = μ) (hμ : 0 < μ)
lemma Phi_step (a : Fin μ → B) (g : Fin μ → B[X]) :
    Phi s μ (fun p => C (a p) + X * g p) = ∑ p : Fin μ, monomial p (a p) + s * Phi s μ g := by
  simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, add_comp, C_comp, mul_comp, X_comp, mul_add, sum_add_distrib,
    mul_sum, ← C_mul_X_pow_eq_monomial]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring
lemma low_eq {l : B[X]} (h : l.degree < μ) : ∑ p : Fin μ, monomial p (l.coeff p) = l := by
  ext n
  simp only [finset_sum_coeff, coeff_monomial]
  by_cases hn : n < μ
  · rw [sum_eq_single ⟨n, hn⟩ (fun b _ x => if_neg fun e => x (Fin.ext e)) (by simp)]; simp
  · rw [sum_eq_zero fun p _ => if_neg (by omega), coeff_eq_zero_of_degree_lt (h.trans_le (by exact_mod_cast not_lt.1 hn))]
include hs hd hμ
lemma Phi_ex : ∀ (n : ℕ) (f : B[X]), f.degree < (μ * n : ℕ) → ∃ g, Phi s μ g = f ∧ ∀ p, (g p).degree < n
  | 0, f, h => ⟨0, by rw [map_zero]; exact (by simpa using h : f = 0).symm, by simp⟩
  | n + 1, f, h => by
    have ds : s.degree = μ := by rw [degree_eq_natDegree hs.ne_zero, hd]
    obtain ⟨g, e, d⟩ := Phi_ex n (f /ₘ s) (by
      by_cases z : f /ₘ s = 0
      · simp [z]; exact WithBot.bot_lt_coe _
      have f0 : f ≠ 0 := by rintro rfl; simp at z
      have := (divByMonic_eq_zero_iff hs).not.1 z
      rw [ds, degree_eq_natDegree f0, Nat.cast_lt] at this
      rw [degree_eq_natDegree f0, Nat.cast_lt, Nat.mul_succ] at h
      rw [degree_eq_natDegree z, Nat.cast_lt, natDegree_divByMonic f hs]; omega)
    refine ⟨fun p => C ((f %ₘ s).coeff p) + X * g p, ?_, fun p => ?_⟩
    · rw [Phi_step, low_eq (ds ▸ degree_modByMonic_lt f hs), e, modByMonic_add_div]
    · refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by exact_mod_cast n.succ_pos)) ?_)
      rw [mul_comm, degree_mul_X]; push_cast
      exact WithBot.add_lt_add_right (by simp) (d p)
lemma Phi_inj : Function.Injective (Phi s μ) := by
  rw [injective_iff_map_eq_zero]
  have st : ∀ g, Phi s μ g = 0 → (∀ p, (g p).coeff 0 = 0) ∧ Phi s μ (fun p => (g p).divX) = 0 := fun g h => by
    have e : g = fun p => C ((g p).coeff 0) + X * (g p).divX := funext fun p => by rw [add_comm, X_mul_divX_add]
    rw [e, Phi_step] at h
    have z : ∑ p : Fin μ, monomial p ((g p).coeff 0) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt (p := s) ⟨-Phi s μ fun p => (g p).divX, by linear_combination h⟩ ?_
      have : (∑ p : Fin μ, monomial p ((g p).coeff 0)).natDegree ≤ μ - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_monomial_le _).trans (by omega)
      omega
    rw [z, zero_add] at h
    exact ⟨fun p => by simpa [finset_sum_coeff, coeff_monomial, Fin.val_inj] using congrArg (fun q : B[X] => q.coeff p) z,
      (mul_eq_zero.1 h).resolve_left hs.ne_zero⟩
  have : ∀ j g, Phi s μ g = 0 → ∀ p, (g p).coeff j = 0 := fun j => by
    induction j with
    | zero => exact fun g h => (st g h).1
    | succ j ih => exact fun g h p => by rw [← coeff_divX]; exact ih _ (st g h).2 p
  exact fun g h => funext fun p => Polynomial.ext fun j => this j g h p
/-- the coordinates of f on X^p over B[T]. -/
noncomputable def Psi : B[X] ≃ₗ[B] (Fin μ → B[X]) := (LinearEquiv.ofBijective (Phi s μ) ⟨Phi_inj hs hd hμ, fun f =>
  (Phi_ex hs hd hμ (f.natDegree + 1) f (degree_le_natDegree.trans_lt (by rw [Nat.cast_lt]; nlinarith))).imp fun _ h => h.1⟩).symm
lemma Psi_Phi (g) : Psi hs hd hμ (Phi s μ g) = g := LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective _ _) g
lemma Phi_Psi (f) : Phi s μ (Psi hs hd hμ f) = f := (Psi hs hd hμ).injective (Psi_Phi hs hd hμ _)
lemma Psi_mul (g f : B[X]) (p) : Psi hs hd hμ (g.comp s * f) p = g * Psi hs hd hμ f p := by
  have : g.comp s * f = Phi s μ fun p => g * Psi hs hd hμ f p := by
    conv_lhs => rw [← Phi_Psi hs hd hμ f]
    simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, mul_sum, mul_comp]
    exact sum_congr rfl fun _ _ => by ring
  rw [this, Psi_Phi]
lemma Psi_low {l : B[X]} (h : l.degree < μ) (p) : Psi hs hd hμ l p = C (l.coeff p) := by
  have := Phi_step (s := s) (fun p : Fin μ => l.coeff p) 0
  rw [low_eq h, map_zero, mul_zero, add_zero] at this
  conv_lhs => rw [← this, Psi_Phi]
  simp
omit hs hd hμ in
lemma coeff_it (n j : ℕ) : (divX^[n] s).coeff j = s.coeff (j + n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; omega
omit hs hd hμ in
lemma it_succ (n : ℕ) : divX^[n + 1] s * X = divX^[n] s - C (s.coeff n) := by
  rw [Function.iterate_succ_apply', eq_sub_iff_add_eq]; simpa [coeff_it] using divX_mul_X_add (divX^[n] s)
omit hs hμ in
lemma it_deg (n : ℕ) : (divX^[n + 1] s).degree < μ :=
  (degree_lt_iff_coeff_zero _ _).2 fun m hm => by rw [coeff_it]; exact coeff_eq_zero_of_natDegree_lt (by omega)
omit hs hμ in
/-- beta_p := divX^(p+1) s are the coefficients in Y of (s(Y) - s(X))/(Y - X). -/
theorem beta_eq : (X - C X) * ∑ p ∈ range μ, C (divX^[p + 1] s) * X ^ p = s.map C - C s := by
  have : ∀ m, (X - C X) * ∑ p ∈ range m, C (divX^[p + 1] s) * X ^ p =
      ∑ p ∈ range m, C (C (s.coeff p)) * X ^ p + C (divX^[m] s) * X ^ m - C s := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := congrArg (C : B[X] → B[X][X]) (it_succ (s := s) m)
      rw [map_mul, map_sub] at this
      rw [sum_range_succ, sum_range_succ, mul_add, ih]; linear_combination (-X ^ m) * this
  rw [this]; congr 1
  have e : divX^[μ] s = C (s.coeff μ) := by
    ext j; rw [coeff_it, coeff_C]; split_ifs with h
    · simp [h]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [e, ← sum_range_succ fun p => C (C (s.coeff p)) * X ^ p]
  conv_rhs => rw [s.as_sum_range_C_mul_X_pow, hd]
  simp [Polynomial.map_sum]
lemma euler0 : ∀ p' < μ, ∀ n, (n = 0 → p' < μ - 1) →
    Psi hs hd hμ (divX^[n] s * X ^ p') ⟨μ - 1, by omega⟩ = if n = p' + 1 then 1 else 0 := by
  have xp : ∀ p' < μ - 1, Psi hs hd hμ (X ^ p') ⟨μ - 1, by omega⟩ = 0 := fun p' h => by
    rw [Psi_low hs hd hμ (by rw [degree_X_pow]; exact_mod_cast (by omega)), coeff_X_pow, if_neg (by simp; omega), map_zero]
  have z : ∀ p' < μ - 1, Psi hs hd hμ (divX^[0] s * X ^ p') ⟨μ - 1, by omega⟩ = 0 := fun p' h => by
    have := Psi_mul hs hd hμ X (X ^ p') ⟨μ - 1, by omega⟩
    rw [X_comp, xp p' h, mul_zero] at this; exact this
  intro p'
  induction p' with
  | zero =>
    rintro _ (_ | n) h
    · simpa using z 0 (h rfl)
    · rw [pow_zero, mul_one, Psi_low hs hd hμ (it_deg hd n), coeff_it]
      split_ifs with e
      · rw [show μ - 1 + (n + 1) = s.natDegree by omega, hs.coeff_natDegree, map_one]
      · rw [coeff_eq_zero_of_natDegree_lt (by simp; omega), map_zero]
  | succ p' ih =>
    rintro hp (_ | n) h
    · simpa using z _ (h rfl)
    · rw [pow_succ', ← mul_assoc, it_succ, sub_mul, map_sub, ← smul_eq_C_mul, map_smul, Pi.sub_apply, Pi.smul_apply,
        xp p' (by omega), ih (by omega) n (by omega)]
      simp
/-- Euler: the top coordinate of beta_p f is the coordinate p of f. -/
lemma euler (p : Fin μ) (f : B[X]) : Psi hs hd hμ (divX^[p + 1] s * f) ⟨μ - 1, by omega⟩ = Psi hs hd hμ f p := by
  conv_lhs => rw [← Phi_Psi hs hd hμ f]
  simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, mul_sum, map_sum, Finset.sum_apply]
  have : ∀ p' : Fin μ, Psi hs hd hμ (divX^[p + 1] s * (X ^ (p' : ℕ) * (Psi hs hd hμ f p').comp s)) ⟨μ - 1, by omega⟩ =
      if p = p' then Psi hs hd hμ f p' else 0 := fun p' => by
    rw [← mul_assoc, mul_comm, Psi_mul, euler0 hs hd hμ p' p'.2 _ (by omega)]; simp [Fin.val_inj]
  simp only [this, sum_ite_eq, mem_univ, if_true]
end adic

/-- a k-functional of B on each coefficient. -/
noncomputable def cf (l : B →ₗ[k] k) : B[X] →ₗ[k] k[X] := Polynomial.lsum fun n => (monomial n) ∘ₗ l
lemma cf_coeff (l : B →ₗ[k] k) (f : B[X]) (n) : (cf l f).coeff n = l (f.coeff n) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a => simp [cf, lsum_apply, sum_monomial_index, coeff_monomial, apply_ite l]
lemma cf_mul (l : B →ₗ[k] k) (g : k[X]) (f : B[X]) : cf l (g.map (algebraMap k B) * f) = g * cf l f := by
  ext n; simp [cf_coeff, coeff_mul, ← Algebra.smul_def]

variable {U : Type*} [Fintype U] [DecidableEq U] (e : Module.Basis U k B) (es : U → B) (tr : B →ₗ[k] k)
  (hdu : ∀ u u', tr (es u * e u') = if u' = u then 1 else 0) {s : B[X]} {μ : ℕ}
  (hs : s.Monic) (hd : s.natDegree = μ) (hμ : 0 < μ)
noncomputable def rdl (l : B →ₗ[k] k) (p : Fin μ) : B[X] →ₗ[k] k[X] :=
  cf l ∘ₗ (LinearMap.proj p ∘ₗ (Psi hs hd hμ).toLinearMap).restrictScalars k
lemma rdl_apply (l : B →ₗ[k] k) (p f) : rdl hs hd hμ l p f = cf l (Psi hs hd hμ f p) := rfl
lemma io_eq (g : k[X]) : aeval s g = (g.map (algebraMap k B)).comp s := by
  rw [comp_eq_aeval, aeval_map_algebraMap]
lemma el_sum (g : U × Fin μ → k[X]) : ∑ c, C (e c.1) * X ^ (c.2 : ℕ) * aeval s (g c) =
    Phi s μ fun p => ∑ u, (g (u, p)).map (algebraMap k B) * C (e u) := by
  simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, io_eq, Polynomial.sum_comp, mul_comp, C_comp, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
/-- **The reader**: basis e_u X^p, dual e*_u beta_p, rd = tr of the coefficient of X^(mu-1), norm degree [B:k]. -/
noncomputable def Reader.ofMonic : Reader k B (U × Fin μ) μ (Fintype.card U) where
  io := aeval s
  el c := C (e c.1) * X ^ (c.2 : ℕ)
  du c := C (es c.1) * divX^[c.2 + 1] s
  comp c := rdl hs hd hμ (e.coord c.1) c.2
  rd := rdl hs hd hμ tr ⟨μ - 1, by omega⟩
  pos := hμ
  dpos := by haveI := e.index_nonempty; exact Fintype.card_pos
  io_deg g := by rw [io_eq, natDegree_comp, natDegree_map, hd, mul_comm]
  io_ne g h := by
    rw [io_eq, Ne, comp_eq_zero_iff]
    rintro (z | ⟨_, z⟩)
    · exact h (by simpa using z)
    · rw [z, natDegree_C] at hd; omega
  el_deg c := (natDegree_C_mul_X_pow_le _ _).trans_lt c.2.2
  du_deg c := (natDegree_C_mul_le _ _).trans_lt (by
    by_cases z : divX^[c.2 + 1] s = 0
    · rw [z]; simpa using hμ
    · exact (natDegree_lt_iff_degree_lt z).2 (it_deg hd _))
  rd_io g f := by
    rw [rdl_apply, rdl_apply, io_eq, Psi_mul, cf_mul]
  rd_du c f := by
    rw [rdl_apply, rdl_apply, mul_assoc, ← smul_eq_C_mul, map_smul, Pi.smul_apply, euler]
    have : tr ∘ₗ LinearMap.mulLeft k (es c.1) = e.coord c.1 := e.ext fun u => by simp [hdu, Finsupp.single_apply]
    ext n; simp [cf_coeff, ← this]
  comp_deg c f n h := by
    obtain ⟨g, rfl, d⟩ := Phi_ex hs hd hμ n f h
    rw [rdl_apply, Psi_Phi]
    exact (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
      rw [cf_coeff, (degree_lt_iff_coeff_zero _ _).1 (d c.2) m hm, map_zero]
  recon f := by
    rw [el_sum]
    conv_lhs => rw [← Phi_Psi hs hd hμ f]
    congr 1; funext p; ext n
    simp [rdl_apply, finset_sum_coeff, cf_coeff, ← Algebra.smul_def]
  comp_el c g := by
    rw [rdl_apply, el_sum, Psi_Phi]
    ext n; simp [finset_sum_coeff, cf_coeff, ← Algebra.smul_def, Finsupp.single_apply]
  norm D hD := by
    haveI : Module.Finite k B := Module.Finite.of_basis e
    haveI : Module.Finite B (AdjoinRoot D) := (AdjoinRoot.powerBasis hD).finite
    haveI : Module.Finite k (AdjoinRoot D) := Module.Finite.trans B _
    let x : AdjoinRoot D := aeval (AdjoinRoot.root D) s
    have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
    refine ⟨minpoly k x, minpoly.ne_zero hx, ?_, ?_⟩
    · refine (minpoly.natDegree_le x).trans ?_
      rw [← Module.finrank_mul_finrank k B (AdjoinRoot D), (AdjoinRoot.powerBasis hD).finrank,
        AdjoinRoot.powerBasis_dim, Module.finrank_eq_card_basis e]
    · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
      exact (aeval_algHom_apply ((aeval (AdjoinRoot.root D) : B[X] →ₐ[B] _).restrictScalars k) s _).symm.trans
        (minpoly.aeval k x)
/-- rd on z = sum z_(I,p) X^p b_I(T) is sum tr(z_(I,mu-1)) b_I. -/
theorem rd_formula {N : Type*} [Fintype N] (b : N → k[X]) (z : N → Fin μ → B) :
    (Reader.ofMonic e es tr hdu hs hd hμ).rd (∑ n, ∑ p, aeval s (b n) * (C (z n p) * X ^ (p : ℕ))) =
      ∑ n, tr (z n ⟨μ - 1, by omega⟩) • b n := by
  rw [map_sum]; refine sum_congr rfl fun n _ => ?_
  rw [← mul_sum]
  refine ((Reader.ofMonic e es tr hdu hs hd hμ).rd_io _ _).trans ?_
  change b n * rdl hs hd hμ tr _ _ = _
  rw [rdl_apply]
  have := Phi_step (s := s) (z n) 0
  simp only [map_zero, mul_zero, add_zero, Pi.zero_apply, ← C_mul_X_pow_eq_monomial] at this
  rw [← this, Psi_Phi, smul_eq_C_mul, mul_comm]; congr 1
  ext j; simp [cf_coeff, coeff_C, apply_ite tr]
/-- the trace-dual basis meets hdu. -/
theorem traceDual_ok [FiniteDimensional k B] [Algebra.IsSeparable k B] (u u' : U) :
    Algebra.trace k B (e.traceDual u * e u') = if u' = u then 1 else 0 := by
  simp [Module.Basis.trace_traceDual_mul]
end TraceReader
