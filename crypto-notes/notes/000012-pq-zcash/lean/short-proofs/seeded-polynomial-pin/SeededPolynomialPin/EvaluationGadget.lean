import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Tactic

/-! The evaluation gadget, denominators cleared. -/
open Polynomial Finset
set_option linter.deprecated false
namespace EvaluationGadget

section Sec
variable {F : Type*} [Field F]

/-- `sec mu j G = G_j` in G = sum_j X^j G_j(X^mu). -/
noncomputable def sec (mu j : ℕ) (p : F[X]) : F[X] := contract mu (divX^[j] p)

lemma coeff_iter (j : ℕ) (p : F[X]) (n : ℕ) : (divX^[j] p).coeff n = p.coeff (n + j) := by
  induction j generalizing p with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply, ih, coeff_divX]; rfl

lemma coeff_sec {mu : ℕ} (h : mu ≠ 0) (j : ℕ) (p : F[X]) (a : ℕ) :
    (sec mu j p).coeff a = p.coeff (a * mu + j) := by
  rw [sec, coeff_contract h, coeff_iter]

lemma sec_add {mu : ℕ} (h : mu ≠ 0) (j : ℕ) (p q : F[X]) :
    sec mu j (p + q) = sec mu j p + sec mu j q := by
  ext a; simp [coeff_sec h]

lemma sec_C_mul {mu : ℕ} (h : mu ≠ 0) (j : ℕ) (c : F) (p : F[X]) :
    sec mu j (C c * p) = C c * sec mu j p := by
  ext a; simp [coeff_sec h]

lemma sec_sum {ι : Type*} {mu : ℕ} (h : mu ≠ 0) (j : ℕ) (s : Finset ι) (p : ι → F[X]) :
    sec mu j (∑ i ∈ s, p i) = ∑ i ∈ s, sec mu j (p i) := by
  ext a; simp [coeff_sec h]

lemma sec_expand_mul {mu j : ℕ} (hj : j < mu) (q p : F[X]) :
    sec mu j (expand F mu q * p) = q * sec mu j p := by
  have h : mu ≠ 0 := by omega
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 => rw [map_add, add_mul, sec_add h, h1, h2, add_mul]
  | monomial n c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc,
      sec_C_mul h, mul_assoc]
    congr 1
    ext a
    rw [coeff_sec h, coeff_X_pow_mul', coeff_X_pow_mul']
    by_cases hn : n ≤ a
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [if_pos hn, if_pos (by nlinarith), coeff_sec h]
      congr 1
      rw [add_mul, Nat.add_sub_cancel_left]; omega
    · rw [if_neg hn, if_neg]
      have : a + 1 ≤ n := by omega
      have := Nat.mul_le_mul_right mu this
      rw [add_mul] at this; omega

lemma sec_shift {mu j : ℕ} (hj : j < mu) (p : F[X]) :
    sec mu (mu - 1) (X ^ (mu - 1 - j) * p) = sec mu j p := by
  have h : mu ≠ 0 := by omega
  ext a
  rw [coeff_sec h, coeff_sec h, coeff_X_pow_mul', if_pos (by omega)]
  congr 1; omega

lemma coeff_eq_sec {mu : ℕ} (h : mu ≠ 0) (p : F[X]) (n : ℕ) :
    p.coeff n = (sec mu (n % mu) p).coeff (n / mu) := by
  rw [coeff_sec h, Nat.div_add_mod']

lemma sec_ext {mu : ℕ} (h : mu ≠ 0) {p q : F[X]} (e : ∀ j < mu, sec mu j p = sec mu j q) :
    p = q := by
  ext n
  rw [coeff_eq_sec h p, coeff_eq_sec h q, e _ (Nat.mod_lt _ (by omega))]

lemma sec_X_pow {mu i j : ℕ} (hi : i < mu) (hj : j < mu) :
    sec mu j (X ^ i : F[X]) = if i = j then 1 else 0 := by
  have h : mu ≠ 0 := by omega
  ext a
  rw [coeff_sec h, coeff_X_pow]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · by_cases e : i = j
    · simp [e]
    · simp [e, Ne.symm e]
  · have : mu ≤ a * mu := Nat.le_mul_of_pos_left _ ha
    rw [if_neg (by omega)]
    split_ifs
    · rw [coeff_one, if_neg (by omega)]
    · simp

lemma degree_sec {mu : ℕ} (h : mu ≠ 0) (j H : ℕ) {p : F[X]} (hp : p.degree < (mu * H : ℕ)) :
    (sec mu j p).degree < H := by
  rw [degree_lt_iff_coeff_zero] at *
  intro a ha
  rw [coeff_sec h]
  apply hp
  have := Nat.mul_le_mul_left mu ha
  rw [mul_comm a]; omega

/-- `u^ = sum_j u_j X^(mu-1-j)`. -/
noncomputable def uhat {mu : ℕ} (u : Fin mu → F) : F[X] := ∑ j, C (u j) * X ^ (mu - 1 - j)

/-- `sum_j u_j p_j`. -/
noncomputable def comb {mu : ℕ} (u : Fin mu → F) (p : F[X]) : F[X] := ∑ j, C (u j) * sec mu j p

lemma sec_uhat {mu : ℕ} (h : mu ≠ 0) (u : Fin mu → F) (p : F[X]) :
    sec mu (mu - 1) (uhat u * p) = comb u p := by
  rw [uhat, sum_mul, sec_sum h, comb]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, sec_C_mul h, sec_shift j.2]

lemma natDegree_uhat {mu : ℕ} (u : Fin mu → F) : (uhat u).natDegree ≤ mu - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma degree_comb {mu : ℕ} (h : mu ≠ 0) (u : Fin mu → F) (H : ℕ) {p : F[X]}
    (hp : p.degree < (mu * H : ℕ)) : (comb u p).degree < H := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro j _
  rw [C_mul']
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_sec h j H hp))

lemma deg_mul_lt {p q : F[X]} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.degree < b) :
    (p * q).degree < (b + a : ℕ) := by
  by_cases h0 : p * q = 0
  · rw [h0]; exact WithBot.bot_lt_coe _
  have hq0 : q ≠ 0 := right_ne_zero_of_mul h0
  rw [← natDegree_lt_iff_degree_lt h0]
  rw [← natDegree_lt_iff_degree_lt hq0] at hq
  have := natDegree_mul_le (p := p) (q := q)
  omega

/-- The norm of D from F[X] to F[X^mu]. -/
lemma exists_norm (mu : ℕ) {D : F[X]} (hD : D ≠ 0) :
    ∃ Nm E : F[X], Nm ≠ 0 ∧ Nm.natDegree = D.natDegree ∧ expand F mu Nm = D * E := by
  have pb := AdjoinRoot.powerBasis hD
  have := pb.finite
  let f := Algebra.lmul F (AdjoinRoot D) (AdjoinRoot.root D ^ mu)
  have h1 : aeval (AdjoinRoot.root D ^ mu) (LinearMap.charpoly f) = 0 := by
    apply Algebra.lmul_injective (R := F)
    rw [← aeval_algHom_apply, map_zero]
    exact LinearMap.aeval_self_charpoly f
  rw [← expand_aeval, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h1
  obtain ⟨E, hE⟩ := h1
  refine ⟨_, E, (LinearMap.charpoly_monic f).ne_zero, ?_, hE⟩
  rw [LinearMap.charpoly_natDegree, (AdjoinRoot.powerBasis hD).finrank,
    AdjoinRoot.powerBasis_dim]
end Sec

section Br
variable {B F : Type*} [Field B] [Field F] [Algebra B F] (pb : PowerBasis B F) (mu : ℕ)

/-- B-linear, zeta^a ↦ X^a. -/
noncomputable def lift : F →ₗ[B] B[X] := pb.basis.constr B fun a => X ^ (a : ℕ)

/-- pi_x : B-linear, zeta^a ↦ x^(a mu). -/
noncomputable def piX (x : B) : F →ₗ[B] B := pb.basis.constr B fun a => x ^ ((a : ℕ) * mu)

/-- The bracket zeta^a X^n ↦ X^(a mu + n), extended to all of F[X]. -/
noncomputable def br (p : F[X]) : B[X] := p.sum fun n f => expand B mu (lift pb f) * X ^ n

lemma br_add (p q : F[X]) : br pb mu (p + q) = br pb mu p + br pb mu q := by
  unfold br; rw [sum_add_index] <;> intros <;> simp [add_mul]

lemma br_monomial (n : ℕ) (f : F) :
    br pb mu (monomial n f) = expand B mu (lift pb f) * X ^ n := by
  unfold br; rw [sum_monomial_index]; simp

lemma br_basis (n : ℕ) (a : Fin pb.dim) :
    br pb mu (monomial n (pb.gen ^ (a : ℕ))) = X ^ ((a : ℕ) * mu + n) := by
  rw [br_monomial, ← pb.basis_eq_pow, lift, Module.Basis.constr_basis, map_pow, expand_X,
    ← pow_mul, pow_add, mul_comm mu]

lemma br_map_mul (q : B[X]) (p : F[X]) :
    br pb mu (q.map (algebraMap B F) * p) = q * br pb mu p := by
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 => rw [Polynomial.map_add, add_mul, br_add, h1, h2, add_mul]
  | monomial n c =>
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => rw [mul_add, br_add, h1, h2, br_add, mul_add]
    | monomial m f =>
      rw [map_monomial, monomial_mul_monomial, br_monomial, br_monomial, ← Algebra.smul_def,
        map_smul, map_smul, ← C_mul_X_pow_eq_monomial, ← C_mul', pow_add]
      ring

lemma aeval_lift (f : F) : aeval pb.gen (lift pb f) = f := by
  have : (aeval pb.gen : B[X] →ₐ[B] F).toLinearMap ∘ₗ lift pb = LinearMap.id := by
    apply pb.basis.ext
    intro a
    rw [LinearMap.comp_apply, lift, Module.Basis.constr_basis]
    simp
  exact LinearMap.congr_fun this f

lemma eval_lift (x : B) (f : F) : (lift pb f).eval (x ^ mu) = piX pb mu x f := by
  have : (aeval (x ^ mu) : B[X] →ₐ[B] B).toLinearMap ∘ₗ lift pb = piX pb mu x := by
    apply pb.basis.ext
    intro a
    rw [LinearMap.comp_apply, lift, piX, Module.Basis.constr_basis, Module.Basis.constr_basis]
    simp [← pow_mul, mul_comm]
  simpa using LinearMap.congr_fun this f

lemma natDegree_lift (f : F) : (lift pb f).natDegree ≤ pb.dim - 1 := by
  rw [lift, Module.Basis.constr_apply_fintype]
  apply natDegree_sum_le_of_forall_le
  intro a _
  refine (natDegree_smul_le _ _).trans ?_
  rw [natDegree_X_pow]; omega

lemma eval_br (x : B) (p : F[X]) :
    (br pb mu p).eval x = piX pb mu x (p.eval (algebraMap B F x)) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [br_add, eval_add, h1, h2, eval_add, map_add]
  | monomial m f =>
    rw [br_monomial, eval_mul, expand_eval, eval_lift, eval_monomial, ← map_pow, mul_comm f,
      ← Algebra.smul_def, map_smul]
    simp [mul_comm]

lemma degree_br {p : F[X]} {d : ℕ} (hp : p.degree < d) :
    (br pb mu p).degree < (d + (pb.dim - 1) * mu : ℕ) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro n hn
  rw [mem_degreeLT]
  apply deg_mul_lt
  · rw [natDegree_expand]; exact Nat.mul_le_mul_right _ (natDegree_lift pb _)
  · rw [degree_X_pow]; exact lt_of_le_of_lt (le_degree_of_mem_supp n hn) hp

lemma lam_br {mu j : ℕ} (hj : j < mu) (p : F[X]) :
    (sec mu j ((br pb mu p).map (algebraMap B F))).eval pb.gen = (sec mu j p).eval pb.gen := by
  have h : mu ≠ 0 := by omega
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    rw [br_add, Polynomial.map_add, sec_add h, eval_add, h1, h2, sec_add h, eval_add]
  | monomial m f =>
    rw [br_monomial, Polynomial.map_mul, map_expand, sec_expand_mul hj, eval_mul,
      eval_map_algebraMap, aeval_lift, ← C_mul_X_pow_eq_monomial, sec_C_mul h]
    simp
end Br

section FinalChecks
variable {B F : Type*} [Field B] [Field F] [Algebra B F]

/-- The verifier's coefficient check: sum_a g2[a mu + mu - 1] zeta^a = h(zeta). -/
def coeffCheck (mu n : ℕ) (z : F) (g2 : B[X]) (h : F[X]) : Prop :=
  ∑ a ∈ range n, algebraMap B F (g2.coeff (a * mu + (mu - 1))) * z ^ a = h.eval z

/-- The query check at x. -/
def queryCheck (pb : PowerBasis B F) {mu : ℕ} (u : Fin mu → F) (V : B → F) (g2 : B[X]) (x : B) : Prop :=
  g2.eval x = piX pb mu x (V x * (uhat u).eval (algebraMap B F x))

lemma eval_range {p : F[X]} {n : ℕ} (hp : p.degree < n) (z : F) :
    p.eval z = ∑ a ∈ range n, p.coeff a * z ^ a := by
  by_cases h0 : p = 0
  · simp [h0]
  · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hp) z

lemma coeffCheck_iff {mu n : ℕ} (h : mu ≠ 0) (z : F) {g2 : B[X]} (hg : g2.degree < (mu * n : ℕ))
    (hh : F[X]) : coeffCheck mu n z g2 hh ↔
      (sec mu (mu - 1) (g2.map (algebraMap B F))).eval z = hh.eval z := by
  rw [eval_range (degree_sec h (mu - 1) n (by rwa [degree_map])) z, coeffCheck]
  simp [coeff_sec h]

lemma roots_finset {p : F[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree ≤ n) :
    ∃ Z : Finset F, Z.card ≤ n ∧ ∀ z ∉ Z, p.eval z ≠ 0 := by
  classical
  refine ⟨p.roots.toFinset, ((Multiset.toFinset_card_le _).trans (card_roots' p)).trans hn, ?_⟩
  intro z hz he
  exact hz (Multiset.mem_toFinset.2 ((mem_roots hp).2 he))

/-- Coefficient and query checks: if Nm h ≠ ∑ u_j M_j (M_j the sections of M = E N) then, off at most r+H-1 values of zeta,
any g2 of degree < Kg = mu H + c mu - 1 (c = [F:B]) passing the coefficient check passes the query check on fewer than Kg + r points of S. -/
theorem final_checks_sound {mu H r : ℕ} (hmu : mu ≠ 0) {D Nm E : B[X]} (hD : D ≠ 0) (hDr : D.natDegree ≤ r)
    (hNm : Nm ≠ 0) (hNd : Nm.natDegree = D.natDegree) (hE : expand B mu Nm = D * E)
    {N : F[X]} (hN : N.degree < (mu * H + r : ℕ)) (S : Finset B) (V : B → F)
    (hS : ∀ x ∈ S, algebraMap B F (D.eval x) * V x = N.eval (algebraMap B F x))
    (u : Fin mu → F) {h : F[X]} (hh : h.degree < H)
    (hne : comb u (E.map (algebraMap B F) * N) ≠ Nm.map (algebraMap B F) * h) :
    ∃ Z : Finset F, Z.card ≤ r + H - 1 ∧ ∀ pb : PowerBasis B F, pb.gen ∉ Z → ∀ g2 : B[X],
      g2.degree < (mu * H + pb.dim * mu - 1 : ℕ) → coeffCheck mu (H + pb.dim) pb.gen g2 h →
      ∀ S' ⊆ S, (∀ x ∈ S', queryCheck pb u V g2 x) → S'.card < mu * H + pb.dim * mu - 1 + r := by
  obtain ⟨m, rfl⟩ : ∃ m, mu = m + 1 := ⟨mu - 1, by omega⟩
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero, expand_eq_zero (by omega)] at hE
    exact hNm hE
  have hEd : (E.map (algebraMap B F)).natDegree ≤ m * r := by
    have := congrArg natDegree hE
    rw [natDegree_expand, natDegree_mul hD hE0, hNd] at this
    rw [natDegree_map]
    nlinarith [Nat.mul_le_mul_left m hDr]
  have hM : (E.map (algebraMap B F) * N).degree < ((m + 1) * (H + r) : ℕ) := by
    convert deg_mul_lt hEd hN using 2; ring
  have h1 := degree_comb hmu u _ hM
  have h2 : (Nm.map (algebraMap B F) * h).degree < (H + r : ℕ) :=
    deg_mul_lt (by rw [natDegree_map]; omega) hh
  have hne' := sub_ne_zero.2 hne
  have h3 := (natDegree_lt_iff_degree_lt hne').2
    (lt_of_le_of_lt (degree_sub_le _ _) (max_lt h1 h2))
  obtain ⟨Z, hZ, hZ'⟩ := roots_finset hne' (n := r + H - 1) (by omega)
  refine ⟨Z, hZ, fun pb hz g2 hg hc S' hS' hd => ?_⟩
  obtain ⟨c, hc'⟩ : ∃ c, pb.dim = c + 1 := ⟨pb.dim - 1, by have := pb.dim_pos; omega⟩
  by_contra hcard
  rw [not_lt] at hcard
  have d1 : (D * g2).degree < ((m + 1) * H + pb.dim * (m + 1) - 1 + r : ℕ) := deg_mul_lt hDr hg
  have d2 : (br pb (m + 1) (uhat u * N)).degree
      < ((m + 1) * H + pb.dim * (m + 1) - 1 + r : ℕ) := by
    convert degree_br pb (m + 1) (deg_mul_lt (natDegree_uhat u) hN) using 2
    rw [hc', add_mul c, Nat.add_sub_cancel, Nat.add_sub_cancel]; omega
  have heq : D * g2 = br pb (m + 1) (uhat u * N) := by
    apply eq_of_degrees_lt_of_eval_finset_eq S'
    · exact lt_of_lt_of_le d1 (by exact_mod_cast hcard)
    · exact lt_of_lt_of_le d2 (by exact_mod_cast hcard)
    · intro x hx
      rw [eval_mul, hd x hx, eval_br, eval_mul, ← hS x (hS' hx), ← smul_eq_mul, ← map_smul,
        Algebra.smul_def]
      congr 1; ring
  have heq2 : expand B (m + 1) Nm * g2
      = br pb (m + 1) (uhat u * (E.map (algebraMap B F) * N)) := by
    rw [mul_left_comm, br_map_mul, ← heq, hE]; ring
  have hl := lam_br pb (mu := m + 1) (j := m + 1 - 1) (by omega)
    (uhat u * (E.map (algebraMap B F) * N))
  rw [← heq2, sec_uhat hmu, Polynomial.map_mul, map_expand, sec_expand_mul (by omega),
    eval_mul] at hl
  rw [coeffCheck_iff hmu _ (lt_of_lt_of_le hg (by
    apply Nat.cast_le.2; rw [mul_add (m + 1) H, mul_comm pb.dim]; omega))] at hc
  apply hZ' _ hz
  rw [eval_sub, ← hl, eval_mul, hc, sub_self]

/-- Completeness of the coefficient and query checks for a polynomial word: g2 = [u^ G], h = sum u_j G_j. -/
theorem final_checks_complete {mu H : ℕ} (hmu : mu ≠ 0) (pb : PowerBasis B F) (u : Fin mu → F) {G : F[X]}
    (hG : G.degree < (mu * H : ℕ)) :
    (comb u G).degree < H ∧
    (br pb mu (uhat u * G)).degree < (mu * H + pb.dim * mu - 1 : ℕ) ∧
    coeffCheck mu (H + pb.dim) pb.gen (br pb mu (uhat u * G)) (comb u G) ∧
    ∀ x, queryCheck pb u (fun x => G.eval (algebraMap B F x)) (br pb mu (uhat u * G)) x := by
  obtain ⟨c, hc'⟩ : ∃ c, pb.dim = c + 1 := ⟨pb.dim - 1, by have := pb.dim_pos; omega⟩
  have d2 : (br pb mu (uhat u * G)).degree < (mu * H + pb.dim * mu - 1 : ℕ) := by
    convert degree_br pb mu (deg_mul_lt (natDegree_uhat u) hG) using 2
    rw [hc', add_mul c, Nat.add_sub_cancel]; omega
  refine ⟨degree_comb hmu u H hG, d2, ?_, fun x => ?_⟩
  · rw [coeffCheck_iff hmu _ (lt_of_lt_of_le d2 (by
      apply Nat.cast_le.2; rw [mul_add, mul_comm pb.dim]; omega)), lam_br pb (by omega),
      sec_uhat hmu]
  · rw [queryCheck, eval_br, eval_mul, mul_comm]
end FinalChecks

section Fold
variable {F : Type*} [Field F]

/-- <w, g> on the first H coefficients. -/
def ip (H : ℕ) (w : ℕ → F) (g : F[X]) : F := ∑ a ∈ range H, w a * g.coeff a

/-- All m_t/Nm are polynomials of degree < H and the claim is true. -/
def Holds {J : Type*} [Fintype J] (H : ℕ) (Nm : F[X]) (m : J → F[X]) (w : J → ℕ → F) (y : F) :
    Prop :=
  ∃ g : J → F[X], (∀ t, (g t).degree < H ∧ m t = Nm * g t) ∧ ∑ t, ip H (w t) (g t) = y

theorem round_abs {J : Type*} [Fintype J] {R H : ℕ} {Nm : F[X]} (hNm : Nm ≠ 0)
    (ν : Fin R → F) (L : Fin R → F[X]) (hLd : ∀ i, (L i).natDegree ≤ R - 1)
    (hL : ∀ i i', (L i).eval (ν i') = if i = i' then 1 else 0)
    (m : Fin R × J → F[X]) (w : Fin R × J → ℕ → F) (y : F) (hn : ¬ Holds H Nm m w y)
    (s : F[X]) (hs : s.natDegree ≤ 2 * (R - 1)) (hy : ∑ i, s.eval (ν i) = y) :
    ∃ Z : Finset F, Z.card ≤ 2 * (R - 1) ∧ ∀ ρ ∉ Z,
      ¬ Holds H Nm (fun t => ∑ i, C ((L i).eval ρ) * m (i, t))
        (fun t a => ∑ i, (L i).eval ρ * w (i, t) a) (s.eval ρ) := by
  have hint : ∀ c : Fin R → F, (∑ i, C (c i) * L i).natDegree ≤ R - 1 := fun c =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hLd i)
  have hev : ∀ (c : Fin R → F) i', (∑ i, C (c i) * L i).eval (ν i') = c i' := by
    intro c i'; simp [eval_finsetSum, hL]
  by_cases hall : ∀ t, ∃ g : F[X], g.degree < H ∧ m t = Nm * g
  · choose g hg using hall
    let q : F[X] := ∑ t, ∑ a ∈ range H,
      (∑ i, C (w (i, t) a) * L i) * (∑ i, C ((g (i, t)).coeff a) * L i)
    have hq : q.natDegree ≤ 2 * (R - 1) := by
      refine natDegree_sum_le_of_forall_le _ _ fun t _ =>
        natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_
      have h1 := hint fun i => w (i, t) a
      have h2 := hint fun i => (g (i, t)).coeff a
      omega
    have hne : q - s ≠ 0 := by
      intro h0
      apply hn
      refine ⟨g, hg, ?_⟩
      rw [← hy, ← sub_eq_zero.1 h0, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [q]
      rw [eval_finsetSum]
      refine sum_congr rfl fun t _ => ?_
      rw [eval_finsetSum, ip]
      refine sum_congr rfl fun a _ => ?_
      rw [eval_mul, hev (fun i => w (i, t) a), hev (fun i => (g (i, t)).coeff a)]
    obtain ⟨Z, hZ, hZ'⟩ := roots_finset hne ((natDegree_sub_le _ _).trans (max_le hq hs))
    refine ⟨Z, hZ, fun ρ hρ ⟨g', hg', hy'⟩ => hZ' ρ hρ ?_⟩
    rw [eval_sub, ← hy', sub_eq_zero]
    simp only [q]
    rw [eval_finsetSum]
    refine sum_congr rfl fun t _ => ?_
    have : g' t = ∑ i, C ((L i).eval ρ) * g (i, t) := by
      apply mul_left_cancel₀ hNm
      rw [← (hg' t).2, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [(hg (i, t)).2]; ring
    rw [eval_finsetSum, ip, this]
    refine sum_congr rfl fun a _ => ?_
    simp [eval_finsetSum, mul_comm]
  · rw [not_forall] at hall
    obtain ⟨⟨i0, t0⟩, h0⟩ := hall
    let W : Submodule F F[X] := (degreeLT F H).map (LinearMap.mulLeft F Nm)
    have hW : ∀ p, p ∈ W ↔ ∃ g : F[X], g.degree < H ∧ p = Nm * g := by
      intro p
      simp only [W, Submodule.mem_map, mem_degreeLT, LinearMap.mulLeft_apply]
      exact exists_congr fun g => and_congr_right fun _ => eq_comm
    obtain ⟨φ, hφ, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (p := W) (x := m (i0, t0)) (fun h => h0 ((hW _).1 h)) inferInstance
    have hne : (∑ i, C (φ (m (i, t0))) * L i) ≠ 0 := by
      intro h
      have := hev (fun i => φ (m (i, t0))) i0
      rw [h, eval_zero] at this
      exact hφ this.symm
    obtain ⟨Z, hZ, hZ'⟩ := roots_finset hne (hint _)
    refine ⟨Z, by omega, fun ρ hρ ⟨g', hg', _⟩ => hZ' ρ hρ ?_⟩
    have hmem : φ (∑ i, C ((L i).eval ρ) * m (i, t0)) ∈ W.map φ :=
      Submodule.mem_map_of_mem ((hW _).2 ⟨g' t0, hg' t0⟩)
    rw [hφW, Submodule.mem_bot] at hmem
    rw [← hmem]
    simp only [eval_finsetSum, C_mul', map_sum, map_smul, eval_smul, smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Folded weight vector: a ↦ sum_j u_j bw(a mu + j). -/
def foldW {mu : ℕ} (bw : ℕ → F) (u : Fin mu → F) (a : ℕ) : F := ∑ j, u j * bw (a * mu + j)

/-- One radix-R fold of the coefficient vectors with Lagrange weights at the nodes. -/
noncomputable def foldU {J : Type*} {mu R : ℕ} (ν : Fin R → F) (U : Fin R × J → Fin mu → F)
    (ρ : F) (t : J) (j : Fin mu) : F :=
  ∑ i, (Lagrange.basis univ ν i).eval ρ * U (i, t) j

/-- The state function ("not doomed") in terms of the coefficient vectors. -/
def St {J : Type*} [Fintype J] {mu : ℕ} (H : ℕ) (Nm M : F[X]) (bw : ℕ → F)
    (U : J → Fin mu → F) (y : F) : Prop :=
  Holds H Nm (fun t => comb (U t) M) (fun t => foldW bw (U t)) y

/-- One radix-R fold round: at most 2(R-1) challenges leave the doomed set. -/
theorem fold_round_sound {J : Type*} [Fintype J] {mu R H : ℕ} {Nm : F[X]} (hNm : Nm ≠ 0) (M : F[X])
    (bw : ℕ → F) (ν : Fin R → F) (hν : Function.Injective ν) (U : Fin R × J → Fin mu → F) (y : F)
    (hn : ¬ St H Nm M bw U y)
    (s : F[X]) (hs : s.natDegree ≤ 2 * (R - 1)) (hy : ∑ i, s.eval (ν i) = y) :
    ∃ Z : Finset F, Z.card ≤ 2 * (R - 1) ∧
      ∀ ρ ∉ Z, ¬ St H Nm M bw (foldU ν U ρ) (s.eval ρ) := by
  obtain ⟨Z, hZ, hZ'⟩ := round_abs hNm ν (fun i => Lagrange.basis univ ν i)
    (fun i => by rw [Lagrange.natDegree_basis hν.injOn (mem_univ i)]; simp)
    (fun i i' => by
      split_ifs with e
      · subst e; exact Lagrange.eval_basis_self hν.injOn (mem_univ i)
      · exact Lagrange.eval_basis_of_ne e (mem_univ i')) _ _ y hn s hs hy
  refine ⟨Z, hZ, fun ρ hρ h => hZ' ρ hρ ?_⟩
  unfold St at h
  convert h using 2 with t t
  · simp only [comb, foldU, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  · ext a
    simp only [foldW, foldU, sum_mul, mul_sum, mul_assoc]
    exact sum_comm

lemma sum_range_mul (mu H : ℕ) (f : ℕ → F) :
    ∑ d ∈ range (mu * H), f d = ∑ a ∈ range H, ∑ j : Fin mu, f (a * mu + j) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ, mul_comm mu H,
      Fin.sum_univ_eq_sum_range (fun j => f (H * mu + j))]

/-- Initial state: not doomed iff G = N/D is a polynomial of degree < mu H with the claim. -/
theorem step_init {J : Type*} [Fintype J] {mu H : ℕ} (hmu : mu ≠ 0) {D Nm E N : F[X]}
    (hNm : Nm ≠ 0) (hE : expand F mu Nm = D * E) (bw : ℕ → F) (e : J ≃ Fin mu) (y : F) :
    St H Nm (E * N) bw (fun t j => if e t = j then 1 else 0) y ↔
      ∃ G : F[X], G.degree < (mu * H : ℕ) ∧ N = D * G ∧ ip (mu * H) bw G = y := by
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero, expand_eq_zero (by omega)] at hE
    exact hNm hE
  have hc : ∀ (t : J) (M : F[X]), comb (fun j => if e t = j then 1 else 0) M = sec mu (e t) M := by
    intro t M; simp [comb, apply_ite C]
  have hip : ∀ G : F[X], ∑ t, ip H (foldW bw fun j => if e t = j then 1 else 0) (sec mu (e t) G)
      = ip (mu * H) bw G := by
    intro G
    rw [ip, sum_range_mul, sum_comm, ← e.sum_comp]
    refine sum_congr rfl fun t _ => ?_
    simp [ip, foldW, coeff_sec hmu]
  constructor
  · rintro ⟨g, hg, hy⟩
    let G : F[X] := ∑ t, expand F mu (g t) * X ^ (e t : ℕ)
    have hG : ∀ t, sec mu (e t) G = g t := by
      intro t
      simp only [G]
      rw [sec_sum hmu, sum_eq_single t]
      · rw [sec_expand_mul (e t).2, sec_X_pow (e t).2 (e t).2]; simp
      · intro b _ hb
        rw [sec_expand_mul (e t).2, sec_X_pow (e b).2 (e t).2, if_neg, mul_zero]
        exact fun h => hb (e.injective (Fin.ext h))
      · simp
    refine ⟨G, ?_, ?_, ?_⟩
    · rw [degree_lt_iff_coeff_zero]
      intro n hn
      have := hG (e.symm ⟨n % mu, Nat.mod_lt _ (by omega)⟩)
      rw [e.apply_symm_apply] at this
      rw [coeff_eq_sec hmu, this]
      apply (degree_lt_iff_coeff_zero _ _).1 (hg _).1
      rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hn
    · apply mul_left_cancel₀ hE0
      rw [← mul_assoc, mul_comm E D, ← hE]
      apply sec_ext hmu
      intro j hj
      have h1 := hG (e.symm ⟨j, hj⟩)
      have h2 := (hg (e.symm ⟨j, hj⟩)).2
      simp only [hc] at h2
      rw [e.apply_symm_apply] at h1 h2
      rw [sec_expand_mul hj, h1, h2]
    · rw [← hip, ← hy]; simp only [hG]
  · rintro ⟨G, hG, rfl, hy⟩
    refine ⟨fun t => sec mu (e t) G, fun t => ⟨degree_sec hmu _ _ hG, ?_⟩, by rw [hip, hy]⟩
    simp only [hc]
    rw [← mul_assoc, mul_comm E D, ← hE, sec_expand_mul (e t).2]
end Fold

section Game
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

/-- Mixed-radix digit strings. -/
def Idx : List ℕ → Type
  | [] => Unit
  | R :: l => Fin R × Idx l

instance instFin : (l : List ℕ) → Fintype (Idx l)
  | [] => inferInstanceAs (Fintype Unit)
  | R :: l => letI := instFin l; inferInstanceAs (Fintype (Fin R × Idx l))

open Classical in
/-- Success probability of the adaptive prover P over the sumcheck fold rounds, uniform
challenges in F; fin is the success probability of what follows. -/
noncomputable def val {mu : ℕ} (ν : ℕ → F) (P : List F → F[X])
    (fin : List F → (Fin mu → F) → F → ℚ) :
    (l : List ℕ) → List F → (Idx l → Fin mu → F) → F → ℚ
  | [], hist, U, y => fin hist (U ()) y
  | R :: l, hist, U, y =>
    if (P hist).natDegree ≤ 2 * (R - 1) ∧ ∑ i : Fin R, (P hist).eval (ν i) = y then
      (∑ ρ : F, val ν P fin l (ρ :: hist) (foldU (fun i : Fin R => ν i) U ρ) ((P hist).eval ρ))
        / Fintype.card F
    else 0

lemma val_le_one {mu : ℕ} (ν : ℕ → F) (P : List F → F[X])
    (fin : List F → (Fin mu → F) → F → ℚ) (h1 : ∀ a b c, fin a b c ≤ 1) :
    ∀ l hist U y, val ν P fin l hist U y ≤ 1
  | [], _, _, _ => h1 _ _ _
  | R :: l, hist, U, y => by
    have hq : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    rw [val]
    split_ifs
    · rw [div_le_one hq]
      refine (sum_le_sum fun ρ _ => val_le_one ν P fin h1 l _ _ _).trans ?_
      simp
    · norm_num

lemma val_le {mu H : ℕ} {Nm : F[X]} (hNm : Nm ≠ 0) (M : F[X]) (bw : ℕ → F) (ν : ℕ → F)
    (P : List F → F[X]) (fin : List F → (Fin mu → F) → F → ℚ) (h1 : ∀ a b c, fin a b c ≤ 1)
    (ε : ℚ) (hε : 0 ≤ ε)
    (hfin : ∀ hist u y, ¬ St H Nm M bw (fun _ : Unit => u) y → fin hist u y ≤ ε) :
    ∀ l : List ℕ, (∀ R ∈ l, Function.Injective fun i : Fin R => ν i) → ∀ hist U y,
      ¬ St H Nm M bw U y → val ν P fin l hist U y
        ≤ ((l.map fun R => 2 * (R - 1)).sum : ℕ) / (Fintype.card F : ℚ) + ε
  | [], _, hist, U, y, hn => by simpa [val] using hfin hist (U ()) y hn
  | R :: l, hν, hist, U, y, hn => by
    classical
    have hq : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    rw [val]
    split_ifs with hc
    · obtain ⟨Z, hZ, hZ'⟩ := fold_round_sound (J := Idx l) hNm M bw _ (hν R (by simp)) U y hn _ hc.1 hc.2
      set b : ℚ := ((l.map fun R => 2 * (R - 1)).sum : ℕ) / (Fintype.card F : ℚ) + ε with hb
      have hb0 : 0 ≤ b := by positivity
      have hle : ∀ ρ ∈ (univ : Finset F), val ν P fin l (ρ :: hist)
          (foldU (fun i : Fin R => ν i) U ρ) ((P hist).eval ρ)
            ≤ (if ρ ∈ Z then 1 else 0) + b := by
        intro ρ _
        split_ifs with hρ
        · exact (val_le_one ν P fin h1 l _ _ _).trans (by linarith)
        · rw [zero_add]
          exact val_le hNm M bw ν P fin h1 ε hε hfin l (fun R hR => hν R (by simp [hR])) _ _ _
            (hZ' ρ hρ)
      rw [div_le_iff₀ hq]
      refine (sum_le_sum hle).trans ?_
      have hZq : (Z.card : ℚ) ≤ (2 * (R - 1) : ℕ) := by exact_mod_cast hZ
      rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul, List.map_cons,
        List.sum_cons, Nat.cast_add, add_div, add_assoc, ← hb, add_mul, div_mul_cancel₀ _ hq.ne']
      simp only [filter_mem_eq_inter, univ_inter]
      linarith
    · positivity

open Classical in
/-- Final checks: probability over zeta uniform in Fo that h and g2 pass their checks and
at least Kg + r points of S pass the query check, Kg = mu H + c mu - 1 with c = [F:B]. -/
noncomputable def finVal {mu : ℕ} (H r : ℕ) (bw : ℕ → F) (S : Finset B) (V : B → F)
    (Fo : Finset F) (pb : F → PowerBasis B F) (h : List F → F[X]) (g2 : List F → F → B[X])
    (hist : List F) (u : Fin mu → F) (y : F) : ℚ :=
  if (h hist).degree < H ∧ ip H (foldW bw u) (h hist) = y then
    ((Fo.filter fun z =>
      (g2 hist z).degree < (mu * H + Module.finrank B F * mu - 1 : ℕ) ∧
      coeffCheck mu (H + Module.finrank B F) z (g2 hist z) (h hist) ∧
      mu * H + Module.finrank B F * mu - 1 + r
        ≤ (S.filter (queryCheck (pb z) u V (g2 hist z))).card).card : ℚ) / Fo.card
  else 0

/-- The evaluation gadget, composed: error at most the sum of 2(R-1)/|F| over the fold rounds plus (r + H - 1)/|F°| at zeta. -/
theorem eval_gadget_sharp {mu H r : ℕ} (hmu : mu ≠ 0) {D : B[X]} (hD : D ≠ 0) (hDr : D.natDegree ≤ r)
    {N : F[X]} (hN : N.degree < (mu * H + r : ℕ)) (S : Finset B) (V : B → F)
    (hS : ∀ x ∈ S, algebraMap B F (D.eval x) * V x = N.eval (algebraMap B F x))
    (bw : ℕ → F) (y : F)
    (hbad : ¬ ∃ G : F[X], G.degree < (mu * H : ℕ) ∧ N = D.map (algebraMap B F) * G ∧
      ip (mu * H) bw G = y)
    (l : List ℕ) (e : Idx l ≃ Fin mu) (ν : ℕ → F)
    (hν : ∀ R ∈ l, Function.Injective fun i : Fin R => ν i)
    (Fo : Finset F) (pb : F → PowerBasis B F) (hpb : ∀ z ∈ Fo, (pb z).gen = z)
    (P h : List F → F[X]) (g2 : List F → F → B[X]) :
    val ν P (finVal H r bw S V Fo pb h g2) l [] (fun t j => if e t = j then 1 else 0) y
      ≤ ((l.map fun R => 2 * (R - 1)).sum : ℕ) / (Fintype.card F : ℚ)
        + ((r + H - 1 : ℕ) : ℚ) / Fo.card := by
  classical
  obtain ⟨Nm, E, hNm, hNd, hE⟩ := exists_norm mu hD
  have hNm' : Nm.map (algebraMap B F) ≠ 0 := Polynomial.map_ne_zero hNm
  have hE' : expand F mu (Nm.map (algebraMap B F))
      = D.map (algebraMap B F) * E.map (algebraMap B F) := by
    rw [← map_expand, hE, Polynomial.map_mul]
  apply val_le (H := H) hNm' (E.map (algebraMap B F) * N) bw ν P _ _ _ (by positivity) _ l hν
  · rwa [step_init hmu hNm' hE']
  · intro hist u y
    unfold finVal
    split_ifs
    · exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity)
    · norm_num
  · intro hist u y hn
    unfold finVal
    split_ifs with hc
    · obtain ⟨Z, hZ, hZ'⟩ := final_checks_sound hmu hD hDr hNm hNd hE hN S V hS u hc.1
        (fun he => hn ⟨fun _ => h hist, fun _ => ⟨hc.1, he⟩, by simpa using hc.2⟩)
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.2
      refine (card_le_card fun z hz => ?_).trans hZ
      obtain ⟨hz, h1, h2, h3⟩ := mem_filter.1 hz
      by_contra hzZ
      rw [(pb z).finrank] at h1 h2 h3
      have := hZ' (pb z) (by rwa [hpb z hz]) _ h1 (by rwa [hpb z hz]) _ (filter_subset _ S)
        (fun x hx => (mem_filter.1 hx).2)
      exact absurd this (not_lt.2 (by convert h3))
    · positivity
end Game

/-- Form of the honest message: [u^ G] = sum_d X^d [G_d u^]. -/
theorem br_mul_sum {B F : Type*} [Field B] [Field F] [Algebra B F] (pb : PowerBasis B F) (mu : ℕ)
    (q G : F[X]) : br pb mu (q * G) = G.sum fun d c => X ^ d * br pb mu (C c * q) := by
  induction G using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    rw [mul_add, br_add, h1, h2, sum_add_index]
    · intro i; simp [br]
    · intro a b c; rw [map_add, add_mul, br_add, mul_add]
  | monomial n c =>
    rw [sum_monomial_index _ _ (by simp [br]), ← br_map_mul, ← C_mul_X_pow_eq_monomial]
    congr 1; simp; ring

/-- Completeness of one fold round. -/
theorem fold_round_complete {F : Type*} [Field F] {J : Type*} [Fintype J] {mu R H : ℕ} (Nm M : F[X])
    (bw : ℕ → F) (ν : Fin R → F) (hν : Function.Injective ν) (U : Fin R × J → Fin mu → F) (y : F)
    (hst : St H Nm M bw U y) :
    ∃ s : F[X], s.natDegree ≤ 2 * (R - 1) ∧ ∑ i, s.eval (ν i) = y ∧
      ∀ ρ, St H Nm M bw (foldU ν U ρ) (s.eval ρ) := by
  obtain ⟨g, hg, hy⟩ := hst
  let L : Fin R → F[X] := fun i => Lagrange.basis univ ν i
  have hLd : ∀ i, (L i).natDegree ≤ R - 1 := fun i => by
    simp only [L]; rw [Lagrange.natDegree_basis hν.injOn (mem_univ i)]; simp
  have hL : ∀ i i', (L i).eval (ν i') = if i = i' then 1 else 0 := fun i i' => by
    split_ifs with e
    · subst e; exact Lagrange.eval_basis_self hν.injOn (mem_univ i)
    · exact Lagrange.eval_basis_of_ne e (mem_univ i')
  have hint : ∀ c : Fin R → F, (∑ i, C (c i) * L i).natDegree ≤ R - 1 := fun c =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hLd i)
  refine ⟨∑ t, ∑ a ∈ range H, (∑ i, C (foldW bw (U (i, t)) a) * L i)
    * (∑ i, C ((g (i, t)).coeff a) * L i), ?_, ?_, fun ρ => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun t _ =>
      natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_
    have h1 := hint fun i => foldW bw (U (i, t)) a
    have h2 := hint fun i => (g (i, t)).coeff a
    omega
  · rw [← hy, Fintype.sum_prod_type]
    simp [eval_finsetSum, hL, ip]
  · refine ⟨fun t => ∑ i, C ((L i).eval ρ) * g (i, t), fun t => ⟨?_, ?_⟩, ?_⟩
    · rw [← mem_degreeLT]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [C_mul']
      exact Submodule.smul_mem _ _ (mem_degreeLT.2 (hg _).1)
    · have : ∀ i, Nm * (C ((L i).eval ρ) * g (i, t)) = C ((L i).eval ρ) * comb (U (i, t)) M :=
        fun i => by rw [mul_left_comm, ← (hg (i, t)).2]
      simp only [mul_sum, this]
      simp only [comb, foldU, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    · have : ∀ t a, foldW bw (foldU ν U ρ t) a = ∑ i, (L i).eval ρ * foldW bw (U (i, t)) a := by
        intro t a
        simp only [foldW, foldU, sum_mul, mul_sum, mul_assoc]
        exact sum_comm
      simp [eval_finsetSum, ip, this, mul_comm]

/-- The index bijection exists when the radices multiply to mu. -/
theorem idx_equiv (l : List ℕ) : Nonempty (Idx l ≃ Fin l.prod) := by
  induction l with
  | nil => exact ⟨(Equiv.ofUnique Unit (Fin 1))⟩
  | cons R l ih =>
    obtain ⟨e⟩ := ih
    exact ⟨((Equiv.refl (Fin R)).prodCongr e).trans finProdFinEquiv⟩

/-- Every generator of F over B carries a power basis. -/
theorem pb_of_gen {B F : Type*} [Field B] [Field F] [Algebra B F] [Module.Finite B F] (z : F)
    (hz : Algebra.adjoin B {z} = ⊤) : ∃ pb : PowerBasis B F, pb.gen = z :=
  ⟨(Algebra.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := B) z)).map
    ((Subalgebra.equivOfEq _ _ hz).trans Subalgebra.topEquiv), by simp⟩

end EvaluationGadget
#print axioms EvaluationGadget.fold_round_complete
#print axioms EvaluationGadget.idx_equiv
#print axioms EvaluationGadget.pb_of_gen
#print axioms EvaluationGadget.exists_norm
#print axioms EvaluationGadget.br_basis
#print axioms EvaluationGadget.br_mul_sum
#print axioms EvaluationGadget.step_init
#print axioms EvaluationGadget.fold_round_sound
#print axioms EvaluationGadget.final_checks_sound
#print axioms EvaluationGadget.final_checks_complete
#print axioms EvaluationGadget.eval_gadget_sharp
