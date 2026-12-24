import Mathlib
open Finset Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
/-! Moore determinant, strand identity mod X^e+tau, Corradi's lemma, stratified sampling. -/
namespace ThreeCoinBitLemmas
section Moore
variable {F : Type*} [Field F] {p s : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
lemma frob_comb (b : Fin s → F) (t : Fin s → ZMod p) (c : ℕ) :
    (∑ u, t u • b u) ^ p ^ c = ∑ u, t u • b u ^ p ^ c := by
  rw [sum_pow_char_pow]
  exact sum_congr rfl fun u _ => by rw [_root_.smul_pow, ZMod.pow_card_pow]
/-- The Moore matrix of an F_p-independent family is invertible. -/
theorem moore_det (b : Fin s → F) (hb : LinearIndependent (ZMod p) b) :
    (Matrix.of fun (c u : Fin s) => b u ^ p ^ (c : ℕ)).det ≠ 0 := by
  classical
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : ∀ u, ∑ c, v c * b u ^ p ^ (c : ℕ) = 0 := fun u => congrFun h0 u
  let L : F[X] := ∑ c : Fin s, monomial (p ^ (c : ℕ)) (v c)
  have hL : L = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero L
      (f := fun t : Fin s → ZMod p => ∑ u, t u • b u) (fun t t' e => funext (Fintype.linearIndependent_iffₛ.1 hb t t' e)) ?_ ?_
    · intro t
      simp only [L, eval_finset_sum, eval_monomial, frob_comb, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun u _ => ?_
      simp only [mul_smul_comm, ← smul_sum, h1, smul_zero]
    · have : L.natDegree ≤ p ^ s - 1 := natDegree_sum_le_of_forall_le _ _ fun c _ =>
        (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right hp c.2))
      have h2 : 0 < p ^ s := by positivity
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; omega
  apply hv; funext c
  have := congrArg (coeff · (p ^ (c : ℕ))) hL
  simp only [L, finset_sum_coeff, coeff_monomial, coeff_zero] at this
  rw [sum_eq_single c] at this
  · simpa using this
  · intro d _ hd
    rw [if_neg]; intro e
    exact hd (Fin.ext (Nat.pow_right_injective hp e))
  · simp
theorem moore (b : Fin s → F) (hb : LinearIndependent (ZMod p) b) (z : Fin s → F)
    (h : ∀ c : Fin s, ∑ u, b u ^ p ^ (c : ℕ) * z u = 0) : z = 0 := by
  classical
  by_contra hz
  exact moore_det b hb (Matrix.exists_mulVec_eq_zero_iff.1 ⟨z, hz, funext h⟩)
/-- polynomials of pairwise distinct degrees below |Ag| are independent as functions on Ag -/
lemma indep_on {ι : Type*} [Fintype ι] (e : ι → F[X]) (h0 : ∀ n, e n ≠ 0)
    (hd : Function.Injective fun n => (e n).natDegree) (Ag : Finset F)
    (hA : ∀ n, (e n).natDegree < Ag.card) (d : ι → F)
    (h : ∀ x ∈ Ag, ∑ n, d n * (e n).eval x = 0) : d = 0 := by
  classical
  by_contra hne
  obtain ⟨m, hm, hmax⟩ := (univ.filter fun n => d n ≠ 0).exists_max_image (fun n => (e n).natDegree)
    (by obtain ⟨n, hn⟩ := Function.ne_iff.1 hne; exact ⟨n, by simpa using hn⟩)
  have hL : (∑ n, C (d n) * e n) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Ag (fun x hx => ?_) ?_
    · simpa [eval_finset_sum] using h x hx
    · have : (∑ n, C (d n) * e n).natDegree ≤ Ag.card - 1 := natDegree_sum_le_of_forall_le _ _ fun c _ =>
        (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (hA c))
      have := hA m; omega
  have := congrArg (coeff · (e m).natDegree) hL
  simp only [finset_sum_coeff, coeff_C_mul, coeff_zero] at this
  rw [sum_eq_single m] at this
  · rcases mul_eq_zero.1 this with h | h
    · exact (mem_filter.1 hm).2 h
    · exact h0 m (leadingCoeff_eq_zero.1 h)
  · intro n _ hn
    by_cases dn : d n = 0
    · simp [dn]
    · rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
      exact lt_of_le_of_ne (hmax n (by simpa using dn)) fun e => hn (hd e)
  · simp
/-- Second round, conjugate claims. Basis functions e_n(x)/x^P (Laurent), rows
U_r = sum_n (sum_u bit r u n * b_u) e_n/x^P; f u n is the claimed coefficient of b_u in row n, and it equals sum_r bit r u n * lam r. -/
theorem conj [Finite F] {ι R : Type*} [Fintype ι] [Fintype R]
    (b : Fin s → F) (hb : LinearIndependent (ZMod p) b)
    (e : ι → F[X]) (h0 : ∀ n, e n ≠ 0) (hd : Function.Injective fun n => (e n).natDegree)
    (Ag : Finset F) (hA : ∀ n, (e n).natDegree < Ag.card) (hz : (0 : F) ∉ Ag) (P : ℕ)
    (bit : R → Fin s → ι → ZMod p) (lam : R → F) (f : Fin s → ι → F)
    (h : ∀ x ∈ Ag, ∀ c : Fin s,
      ∑ n, ∑ u, (b u * ((e n).eval x / x ^ P)) ^ p ^ (c : ℕ) * f u n =
      ∑ r, lam r * (∑ n, (∑ u, bit r u n • b u) * ((e n).eval x / x ^ P)) ^ p ^ (c : ℕ)) :
    ∀ u n, f u n = ∑ r, bit r u n • lam r := by
  intro u n
  have key : ∀ c : Fin s, ∑ u, b u ^ p ^ (c : ℕ) * (f u n - ∑ r, bit r u n • lam r) = 0 := by
    intro c
    have sur : Function.Surjective (iterateFrobenius F p c) :=
      Finite.surjective_of_injective (iterateFrobenius F p c).injective
    choose d hdd using fun n => sur (∑ u, b u ^ p ^ (c : ℕ) * (f u n - ∑ r, bit r u n • lam r))
    have : d = 0 := by
      refine indep_on e h0 hd Ag hA d fun x hx => ?_
      have x0 : x ^ P ≠ 0 := pow_ne_zero _ fun e => hz (e ▸ hx)
      have : ∑ n, d n * ((e n).eval x / x ^ P) = 0 := by
        apply (iterateFrobenius F p c).injective
        rw [map_sum, map_zero]
        simp only [map_mul, hdd]
        have h := h x hx c
        have sp : ∀ g : ι → F, (∑ n, g n) ^ p ^ (c : ℕ) = ∑ n, g n ^ p ^ (c : ℕ) := fun g =>
          sum_pow_char_pow _ _ _ _
        simp only [sp, mul_pow, frob_comb, mul_sum] at h
        rw [sum_comm (s := (univ : Finset R)), ← sub_eq_zero, ← sum_sub_distrib] at h
        rw [← h]
        refine sum_congr rfl fun m _ => ?_
        simp only [iterateFrobenius_def, sum_mul, mul_sum, mul_sub, sub_mul, sum_sub_distrib]
        rw [sum_comm (s := (univ : Finset R))]
        congr 1
        · exact sum_congr rfl fun _ _ => by ring
        · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [Algebra.smul_def]; ring
      simp only [← mul_div_assoc, ← sum_div] at this
      exact (div_eq_zero_iff.1 this).resolve_right x0
    rw [← hdd n, this]; simp
  exact sub_eq_zero.1 (congrFun (moore b hb _ key) u)
/-- The converse of conj: the true fold meets every conjugate claim, at every point. -/
theorem conj_complete {ι R : Type*} [Fintype ι] [Fintype R] (b : Fin s → F) (y : ι → F)
    (bit : R → Fin s → ι → ZMod p) (lam : R → F) (c : ℕ) :
    ∑ n, ∑ u, (b u * y n) ^ p ^ c * (∑ r, bit r u n • lam r) = ∑ r, lam r * (∑ n, (∑ u, bit r u n • b u) * y n) ^ p ^ c := by
  have sp : ∀ g : ι → F, (∑ n, g n) ^ p ^ c = ∑ n, g n ^ p ^ c := fun g => sum_pow_char_pow _ _ _ _
  simp only [sp, mul_pow, frob_comb, mul_sum]
  rw [sum_comm (s := (univ : Finset R))]
  refine sum_congr rfl fun n _ => ?_
  simp only [sum_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset R))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [Algebra.smul_def]; ring
/-- The example's fields: 18 elements of GF(2^108), each in the subfield GF(2^18), independent over GF(2). -/
theorem basis_exists : ∃ b : Fin 18 → GaloisField 2 108, LinearIndependent (ZMod 2) b ∧ ∀ u, b u ^ 2 ^ 18 = b u := by
  have h18 := GaloisField.finrank 2 (n := 18) (by norm_num)
  obtain ⟨f⟩ : Nonempty (GaloisField 2 18 →ₐ[ZMod 2] GaloisField 2 108) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rw [h18, GaloisField.finrank 2 (n := 108) (by norm_num)]; norm_num)
  let B := Module.finBasisOfFinrankEq (ZMod 2) _ h18
  refine ⟨f ∘ B, B.linearIndependent.map' f.toLinearMap (LinearMap.ker_eq_bot.2 f.injective), fun u => ?_⟩
  letI : Fintype (GaloisField 2 18) := Fintype.ofFinite _
  have := FiniteField.pow_card (B u)
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 18 (by norm_num)] at this
  rw [Function.comp, ← map_pow, this]
/-- the basis of the rows times X^P: pi^n X^j X^P (j < deg pi) and X^j (j < P), that is, the Laurent rows pi^n X^j and X^(j-P) shifted by X^P -/
noncomputable def bas (pi : F[X]) (P : ℕ) : (ℕ × Fin pi.natDegree) ⊕ Fin P → F[X]
  | .inl a => pi ^ a.1 * X ^ (a.2 : ℕ) * X ^ P
  | .inr j => X ^ (j : ℕ)
theorem bas_ok (pi : F[X]) (h : pi ≠ 0) (P : ℕ) : (∀ n, bas pi P n ≠ 0) ∧
    Function.Injective fun n => (bas pi P n).natDegree := by
  have d : ∀ a, (bas pi P (.inl a)).natDegree = a.1 * pi.natDegree + a.2 + P := fun a => by
    simp only [bas]
    rw [natDegree_mul_X_pow _ (by simp [h]), natDegree_mul_X_pow _ (by simp [h]), natDegree_pow]
  have d' : ∀ a, (bas pi P (.inr a)).natDegree = a := fun a => by simp [bas]
  refine ⟨fun n => by cases n <;> simp [bas, h], ?_⟩
  rintro (⟨a, i⟩ | a) (⟨b, j⟩ | b) e <;> simp only [d, d'] at e
  · have e' : a * pi.natDegree + i = b * pi.natDegree + j := by omega
    have hi := i.2; have hj := j.2
    have h1 := congrArg (· % pi.natDegree) e'
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
    have : a = b := Nat.eq_of_mul_eq_mul_right (by omega : 0 < pi.natDegree) (by omega)
    rw [this, Fin.ext h1]
  · omega
  · omega
  · rw [Fin.ext e]
/-- the left side of conj: (b z^i)^sg f(z^(a sg)) = sum_v (b z^(a v+i))^sg f[v] -/
theorem lhs_form (b z : F) (a i sg k : ℕ) (f : F[X]) (hf : f.natDegree < k) :
    (b * z ^ i) ^ sg * f.eval (z ^ (a * sg)) = ∑ v ∈ range k, (b * z ^ (a * v + i)) ^ sg * f.coeff v := by
  rw [eval_eq_sum_range' hf, mul_sum]
  exact sum_congr rfl fun v _ => by ring
end Moore
section Strand
variable {F : Type*} [Field F] (e : ℕ) (tau : F)
/-- st j Q = sum_n tau^n Q[e n + j] -/
noncomputable def st (j : ℕ) : F[X] →ₗ[F] F :=
  Polynomial.lsum fun m => (if m % e = j then tau ^ (m / e) else 0) • LinearMap.id
lemma st_mono (j m : ℕ) (a : F) :
    st e tau j (monomial m a) = (if m % e = j then tau ^ (m / e) else 0) * a := by
  simp [st]; split_ifs <;> simp
theorem st_eq (j : ℕ) (hj : j < e) (Q : F[X]) (B : ℕ) (hB : Q.natDegree < e * B) :
    st e tau j Q = ∑ n ∈ range B, tau ^ n * Q.coeff (e * n + j) := by
  conv_lhs => rw [Q.as_sum_range' _ hB, map_sum]
  simp only [st_mono, ite_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij (fun n _ => e * n + j) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range] at *
    exact ⟨by nlinarith, by simp [Nat.mod_eq_of_lt hj]⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) (by omega)
  · intro m hm
    simp only [mem_filter, mem_range] at *
    exact ⟨m / e, Nat.div_lt_of_lt_mul hm.1, by rw [← hm.2]; exact Nat.div_add_mod m e⟩
  · intro n _
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
lemma st_Xe (he : 0 < e) (j : ℕ) (Q : F[X]) : st e tau j (X ^ e * Q) = tau * st e tau j Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial m a =>
    rw [X_pow_mul_monomial, st_mono, st_mono, Nat.add_mod_right, Nat.add_div_right _ he]
    split_ifs <;> ring
lemma st_shift (j : ℕ) (h0 : 0 < j) (hj : j < e) (Q : F[X]) :
    st e tau 0 (X ^ (e - j) * Q) = tau * st e tau j Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial m a =>
    rw [X_pow_mul_monomial, st_mono, st_mono]
    have hm := Nat.div_add_mod m e
    have hl := Nat.mod_lt m (by omega : 0 < e)
    by_cases h : m % e = j
    · have : m + (e - j) = e * (m / e + 1) := by rw [mul_add]; omega
      rw [this, if_pos h, if_pos (by simp), Nat.mul_div_cancel_left _ (by omega)]; ring
    · rw [if_neg h, if_neg]; · ring
      have : m + (e - j) = e * (m / e) + (m % e + (e - j)) := by omega
      rw [this, Nat.mul_add_mod]
      generalize m % e = r at *
      rcases Nat.lt_or_ge r j with l | l
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show r + (e - j) = (r - j) + e by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
lemma st_C (j : ℕ) (a : F) (Q : F[X]) : st e tau j (C a * Q) = a * st e tau j Q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
noncomputable def nu (al : ℕ → F) : F[X] := C (al 0) + ∑ j ∈ Ioo 0 e, C (al j / tau) * X ^ (e - j)
lemma st_nu (he : 0 < e) (ht : tau ≠ 0) (al : ℕ → F) (Q : F[X]) :
    st e tau 0 (nu e tau al * Q) = ∑ j ∈ range e, al j * st e tau j Q := by
  have : range e = insert 0 (Ioo 0 e) := by ext; simp; omega
  rw [this, sum_insert (by simp), nu, add_mul, map_add, st_C, sum_mul, map_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ioo] at hj
  rw [mul_assoc, st_C, st_shift _ _ _ hj.1 hj.2]; field_simp
/-- Strand identity, Laurent rows: Q, M are X^(eM0) times the Laurent rows. -/
theorem strand [CharP F 2] {ι : Type*} (S : Finset ι) (he : 0 < e) (ht : tau ≠ 0) (al : ι → ℕ → F)
    (Q : ι → F[X]) (g : F) (M rem : F[X]) (M0 : ℕ) (hr : rem.natDegree < e)
    (h : X ^ e + C tau ∣ (∑ i ∈ S, nu e tau (al i) * Q i + C g * M) + X ^ (e * M0) * rem) :
    tau ^ M0 * rem.coeff 0 =
      ∑ i ∈ S, ∑ j ∈ range e, al i j * st e tau j (Q i) + g * st e tau 0 M := by
  obtain ⟨H, hH⟩ := h
  have h1 : ∀ k, st e tau 0 (X ^ (e * k) * rem) = tau ^ k * rem.coeff 0 := by
    intro k
    induction k with
    | zero => simp [st_eq e tau 0 he rem 1 (by simpa)]
    | succ k ih => rw [mul_add, mul_one, add_comm, pow_add, mul_assoc, st_Xe _ _ he, ih]; ring
  have := congrArg (st e tau 0) hH
  rw [add_mul, map_add, map_add, map_add, st_Xe _ _ he, st_C, st_C, h1, map_sum,
    CharTwo.add_self_eq_zero] at this
  simp only [st_nu e tau he ht] at this
  exact (CharTwo.add_eq_zero.1 this).symm
/-- remainder form: the constant coefficient of the sum reduced modulo X^e+tau -/
theorem strand_mod [CharP F 2] {ι : Type*} (S : Finset ι) (he : 0 < e) (ht : tau ≠ 0) (al : ι → ℕ → F)
    (Q : ι → F[X]) (g : F) (M : F[X]) :
    ((∑ i ∈ S, nu e tau (al i) * Q i + C g * M) %ₘ (X ^ e + C tau)).coeff 0 =
      ∑ i ∈ S, ∑ j ∈ range e, al i j * st e tau j (Q i) + g * st e tau 0 M := by
  have hm : (X ^ e + C tau : F[X]).Monic := monic_X_pow_add_C _ he.ne'
  have hd : (X ^ e + C tau : F[X]).natDegree = e := natDegree_X_pow_add_C
  set N := ∑ i ∈ S, nu e tau (al i) * Q i + C g * M
  have := strand e tau S he ht al Q g M (N %ₘ (X ^ e + C tau)) 0
    (by have := natDegree_modByMonic_lt N hm (fun h => by rw [h] at hd; simp at hd; omega); omega)
    ⟨N /ₘ (X ^ e + C tau), by
      have := modByMonic_add_div N (X ^ e + C tau)
      have h2 := CharTwo.add_self_eq_zero (N %ₘ (X ^ e + C tau))
      simp only [mul_zero, pow_zero, one_mul]
      linear_combination h2 - this⟩
  simpa using this
/-- strand with an extra factor X^k, which may be dropped since X is a unit modulo X^e+tau -/
theorem strand_unit [CharP F 2] {ι : Type*} (S : Finset ι) (he : 0 < e) (ht : tau ≠ 0) (al : ι → ℕ → F)
    (Q : ι → F[X]) (g : F) (M rem : F[X]) (M0 k : ℕ) (hr : rem.natDegree < e)
    (h : X ^ e + C tau ∣ X ^ k * ((∑ i ∈ S, nu e tau (al i) * Q i + C g * M) + X ^ (e * M0) * rem)) :
    tau ^ M0 * rem.coeff 0 =
      ∑ i ∈ S, ∑ j ∈ range e, al i j * st e tau j (Q i) + g * st e tau 0 M := by
  refine strand e tau S he ht al Q g M rem M0 hr (IsCoprime.dvd_of_dvd_mul_left (IsCoprime.pow_right ?_) h)
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  refine ⟨C tau⁻¹, -(C tau⁻¹ * X ^ d), ?_⟩
  have : (C tau⁻¹ * C tau : F[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ ht, C_1]
  linear_combination this
/-- (mu_Q Q)[P-1] = sum_(n<P) Gam_n Q[n], rows shifted by X^M -/
theorem mu_coeff (P M : ℕ) (Gam : ℕ → F) (Q : F[X]) :
    ((∑ n ∈ range P, C (Gam n) * X ^ (P - 1 - n)) * Q).coeff (P - 1 + M) =
      ∑ n ∈ range P, Gam n * Q.coeff (n + M) := by
  rw [sum_mul, finset_sum_coeff]
  refine sum_congr rfl fun n hn => ?_
  have := mem_range.1 hn
  rw [mul_assoc, coeff_C_mul, show P - 1 + M = n + M + (P - 1 - n) by omega, coeff_X_pow_mul]
end Strand
/-- AM-GM over t equal strata of size m, a j agreement points in stratum j -/
theorem strata (t : ℕ) (ht : 0 < t) (m B : ℝ) (hm : 0 < m) (a : Fin t → ℝ) (ha : ∀ j, 0 ≤ a j)
    (h : ∑ j, a j ≤ B) : ∏ j, a j / m ≤ (B / (t * m)) ^ t := by
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have nn : ∀ j, 0 ≤ a j / m := fun j => div_nonneg (ha j) hm.le
  have := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin t => (t:ℝ)⁻¹) (fun j => a j / m)
    (fun _ _ => by positivity) (by simp [tp.ne']) (fun j _ => nn j)
  rw [Real.finset_prod_rpow _ _ (fun j _ => nn j), ← mul_sum, ← sum_div] at this
  have p : 0 ≤ ∏ j, a j / m := prod_nonneg fun j _ => nn j
  rw [← Real.rpow_inv_natCast_pow p ht.ne']
  refine pow_le_pow_left₀ (by positivity) (this.trans ?_) _
  rw [← div_div, div_right_comm, div_eq_inv_mul (B / m)]
  gcongr
section CountingBounds
/-- Corradi -/
theorem corradi {α ι : Type*} [DecidableEq α] [Fintype ι] (D : Finset α) (S : ι → Finset α) (A Dg : ℕ)
    (hAD : Dg ≤ A) (hS : ∀ i, S i ⊆ D) (hA : ∀ i, A ≤ (S i).card)
    (hI : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ Dg) :
    (Fintype.card ι : ℤ) * (A ^ 2 - D.card * Dg) ≤ D.card * (A - Dg) := by
  classical
  choose T hT hc using fun i => exists_subset_card_eq (hA i)
  let d : α → ℤ := fun x => ∑ i, if x ∈ T i then 1 else 0
  have cnt : ∀ W : Finset α, W ⊆ D → (∑ x ∈ D, if x ∈ W then (1:ℤ) else 0) = W.card := by
    intro W hW; simp [inter_eq_right.2 hW]
  have h1 : ∑ x ∈ D, d x = Fintype.card ι * A := by
    simp only [d]; rw [sum_comm]
    simp only [fun i => cnt (T i) ((hT i).trans (hS i)), hc]; simp
  have h2 : ∑ x ∈ D, d x ^ 2 ≤ Fintype.card ι * (A - Dg + Fintype.card ι * Dg) := by
    simp only [d, sq, sum_mul_sum]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ ((A:ℤ) - Dg + Fintype.card ι * Dg) fun i _ => ?_).trans (by simp)
    rw [sum_comm]
    have : ∀ j, (∑ x ∈ D, (if x ∈ T i then (1:ℤ) else 0) * if x ∈ T j then 1 else 0)
        ≤ (if j = i then (A:ℤ) - Dg else 0) + Dg := by
      intro j
      have : (∑ x ∈ D, (if x ∈ T i then (1:ℤ) else 0) * if x ∈ T j then 1 else 0) = (T i ∩ T j).card := by
        rw [← cnt _ (inter_subset_left.trans ((hT i).trans (hS i)))]
        refine sum_congr rfl fun x _ => ?_
        by_cases a : x ∈ T i <;> by_cases b : x ∈ T j <;> simp [a, b]
      rw [this]
      split_ifs with h
      · subst h; simp [hc]
      · have := (card_le_card (inter_subset_inter (hT i) (hT j))).trans (hI i j (Ne.symm h))
        simpa using this
    refine (sum_le_sum fun j _ => this j).trans ?_
    simp [sum_add_distrib]
  have h3 := sq_sum_le_card_mul_sum_sq (s := D) (f := d)
  rw [h1] at h3
  have hD : (0:ℤ) ≤ D.card := by positivity
  have hAD' : (Dg:ℤ) ≤ A := by exact_mod_cast hAD
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · rw [h]; simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg hD (by linarith)
  have hL : (0:ℤ) < Fintype.card ι := by exact_mod_cast h
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 hD)
  refine le_of_mul_le_mul_left ?_ hL
  nlinarith
/-- Corradi, second bound: at most one set if 2A > n + D -/
theorem corradi_one {α ι : Type*} [DecidableEq α] (D : Finset α) (S : ι → Finset α) (A Dg : ℕ)
    (h2 : D.card + Dg < 2 * A) (hS : ∀ i, S i ⊆ D) (hA : ∀ i, A ≤ (S i).card)
    (hI : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ Dg) (i j : ι) : i = j := by
  by_contra h
  have := card_union_add_card_inter (S i) (S j)
  have := card_le_card (union_subset (hS i) (hS j))
  have := hA i; have := hA j; have := hI i j h
  omega
/-- One uniform point in each of t strata of size m: all lie in S for at most a fraction (|S|/(t m))^t of the draws -/
theorem strata_count (t m : ℕ) (ht : 0 < t) (hm : 0 < m) (S : Finset (Fin t × Fin m)) :
    (#{x : Fin t → Fin m | ∀ j, (j, x j) ∈ S} : ℝ) / Fintype.card (Fin t → Fin m) ≤ (S.card / (t * m)) ^ t := by
  have e : ({x : Fin t → Fin m | ∀ j, (j, x j) ∈ S} : Finset _) = Fintype.piFinset fun j => {y | (j, y) ∈ S} := by
    ext x; simp
  have := strata t ht m S.card (by exact_mod_cast hm) (fun j => #{y : Fin m | (j, y) ∈ S}) (fun _ => by positivity) (le_of_eq (by
    rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
    congr 1
    refine sum_congr rfl fun j _ => card_bij (fun y _ => (j, y)) (by simp) (by simp) ?_
    rintro ⟨a, b⟩ h
    simp only [mem_filter] at h
    obtain ⟨h, rfl⟩ := h
    exact ⟨b, by simpa using h, rfl⟩))
  rw [e, Fintype.card_piFinset, Fintype.card_fun]
  simpa [prod_div_distrib] using this
end CountingBounds
end ThreeCoinBitLemmas
#print axioms ThreeCoinBitLemmas.moore_det
#print axioms ThreeCoinBitLemmas.moore
#print axioms ThreeCoinBitLemmas.conj
#print axioms ThreeCoinBitLemmas.bas_ok
#print axioms ThreeCoinBitLemmas.lhs_form
#print axioms ThreeCoinBitLemmas.st_eq
#print axioms ThreeCoinBitLemmas.strand
#print axioms ThreeCoinBitLemmas.strand_mod
#print axioms ThreeCoinBitLemmas.strand_unit
#print axioms ThreeCoinBitLemmas.mu_coeff
#print axioms ThreeCoinBitLemmas.strata
#print axioms ThreeCoinBitLemmas.corradi
#print axioms ThreeCoinBitLemmas.corradi_one
#print axioms ThreeCoinBitLemmas.strata_count
#print axioms ThreeCoinBitLemmas.conj_complete
#print axioms ThreeCoinBitLemmas.basis_exists
