import Vrf.Vole.Gadget.Statement
/-! # Residues, remaindering and the product at one place -/
noncomputable section
namespace Vrf.Vole.Crt
open Classical Polynomial Vrf.Math Finset

theorem ofBits_apply {n : ℕ} (a : Bits (Fin n)) : ofBits n a = ∑ s, a s • X ^ s.val := Fintype.linearCombination_apply ..
theorem coeff_ofBits {n : ℕ} (a : Bits (Fin n)) (t : Fin n) : (ofBits n a).coeff t = a t := by
  simp [ofBits_apply, coeff_X_pow, Fin.val_inj]
theorem degree_ofBits {n : ℕ} (a : Bits (Fin n)) : (ofBits n a).degree < n :=
  (degree_lt_iff_coeff_zero _ _).2 fun i l => by
    simp only [ofBits_apply, finsetSum_coeff, coeff_smul, coeff_X_pow]
    exact sum_eq_zero fun s _ => by rw [if_neg (by omega), smul_zero]
theorem eq_of_coeff {n : ℕ} {q r : F2[X]} (hq : q.degree < n) (hr : r.degree < n) (h : ∀ t : Fin n, q.coeff t = r.coeff t) :
    q = r := by
  ext i; by_cases l : i < n
  · exact h ⟨i, l⟩
  · rw [(degree_lt_iff_coeff_zero _ _).1 hq i (by omega), (degree_lt_iff_coeff_zero _ _).1 hr i (by omega)]
theorem residue_apply (m q : F2[X]) (n : ℕ) (t : Fin n) : residue m n q t = (q %ₘ m).coeff t := rfl
section
variable {m : F2[X]} {n : ℕ} (h : m.IsMonicOfDegree n)
include h
theorem degree_eq : m.degree = n := by rw [degree_eq_natDegree h.monic.ne_zero, h.natDegree_eq]
theorem ofBits_residue (q : F2[X]) : ofBits n (residue m n q) = q %ₘ m :=
  eq_of_coeff (degree_ofBits _) (degree_eq h ▸ degree_modByMonic_lt q h.monic) fun t => coeff_ofBits _ t
theorem residue_eq_zero {q : F2[X]} : residue m n q = 0 ↔ m ∣ q := by
  rw [← modByMonic_eq_zero_iff_dvd h.monic]
  exact ⟨fun e => by rw [← ofBits_residue h, e, map_zero], fun e => funext fun t => by rw [residue_apply, e]; rfl⟩
theorem residue_of_lt {q : F2[X]} (l : q.degree < n) (t : Fin n) : residue m n q t = q.coeff t := by
  rw [residue_apply, (modByMonic_eq_self_iff h.monic).2 (degree_eq h ▸ l)]
/-- The residue of a product, from the residues of the factors. -/
theorem residue_mul (q r : F2[X]) :
    residue m n (q * r) = ∑ t, ∑ s, (residue m n r t * residue m n q s) • residue m n (X ^ (s.val + t.val)) := by
  have : residue m n (q * r) = residue m n (ofBits n (residue m n q) * ofBits n (residue m n r)) := by
    funext t; rw [ofBits_residue h, ofBits_residue h, residue_apply, residue_apply, mul_modByMonic]
  rw [this, ofBits_apply, ofBits_apply, mul_sum, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul, map_sum]
  exact sum_congr rfl fun s _ => by rw [smul_mul_smul_comm, ← pow_add, map_smul, mul_comm]
end

section
variable {V : Type} [AddCommGroup V] [Module F2 V] {len : ℕ} {Φ : F2[X] →ₗ[F2] V}
theorem degree_solve (v : V) : (solve len Φ v).degree < len := mem_degreeLT.1 (Subtype.prop _)
variable (inj : ∀ q : F2[X], q.degree < len → Φ q = 0 → q = 0)
include inj
theorem ker_eq : LinearMap.ker (Φ.domRestrict (degreeLT F2 len)) = ⊥ :=
  LinearMap.ker_eq_bot'.2 fun q e => Subtype.ext (inj q (mem_degreeLT.1 q.2) e)
theorem solve_apply {q : F2[X]} (l : q.degree < len) : solve len Φ (Φ q) = q :=
  congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj (ker_eq inj) ⟨q, mem_degreeLT.2 l⟩)
theorem exists_preimage [FiniteDimensional F2 V] (dim : Module.finrank F2 V = len) (v : V) :
    ∃ q : F2[X], q.degree < len ∧ Φ q = v := by
  have e := degreeLTEquiv F2 len
  have : FiniteDimensional F2 (degreeLT F2 len) := e.symm.finiteDimensional
  obtain ⟨q, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [e.finrank_eq, dim]; simp)).1 (LinearMap.ker_eq_bot.1 (ker_eq inj)) v
  exact ⟨q, mem_degreeLT.1 q.2, rfl⟩
theorem apply_solve [FiniteDimensional F2 V] (dim : Module.finrank F2 V = len) (v : V) : Φ (solve len Φ v) = v := by
  obtain ⟨q, l, rfl⟩ := exists_preimage inj dim v
  rw [solve_apply inj l]
end

namespace Place
variable {P : Place} (h : P.Good)
theorem form_apply (e : P.Form) (a : Bits (Fin P.deg)) : P.form e a = ∑ t, a t * bit P.forms[e] t :=
  Fintype.linearCombination_apply ..
include h
theorem Good.isMonic : (poly P.modulus).IsMonicOfDegree P.deg := poly_isMonicOfDegree h.monic
theorem Good.target_eq (t : Fin P.deg) (x : Fin P.deg × Fin P.deg) :
    P.target t x = ∑ e : P.Form, P.gives e t * (bit P.forms[e] x.1 * bit P.forms[e] x.2) := by
  obtain ⟨y, e⟩ := h.span t
  have : (fun e => P.gives e t) = y := by
    rw [← LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 h.once) y, e]; rfl
  rw [← e, ← this, squares, Fintype.linearCombination_apply, Finset.sum_apply]; rfl
/-- The forms multiply modulo the place's polynomial. -/
theorem Good.mul_mod (q r : F2[X]) : Crt.residue (poly P.modulus) P.deg (q * r) =
    ∑ e, (P.form e (Crt.residue (poly P.modulus) P.deg q) * P.form e (Crt.residue (poly P.modulus) P.deg r)) • P.gives e := by
  funext k
  have := fun s t => h.target_eq k (s, t)
  simp only [target] at this
  simp only [residue_mul h.isMonic, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, form_apply, mul_sum, sum_mul]
  refine (sum_congr rfl fun s _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun e _ => sum_congr rfl fun s _ =>
    sum_congr rfl fun t _ => by ring))
theorem Good.residue_inf (i : P.inf) {len : ℕ} (l : P.deg ≤ len) (q : F2[X]) :
    P.residue len q = Crt.residue (poly P.modulus) P.deg (reflect (len - 1) q) := by
  funext t
  have e : poly P.modulus = X ^ P.deg := by conv_lhs => rw [h.top i, poly_two_pow]
  have := t.2
  have c := congrArg (coeff · t) (modByMonic_add_div (reflect (len - 1) q) (X ^ P.deg))
  simp only [coeff_add, coeff_X_pow_mul', if_neg (not_le.2 t.2), add_zero] at c
  rw [residue_apply, e, c, coeff_reflect, revAt_le (by omega), residue, if_pos i]; rfl
theorem Good.mul {b : ℕ} (l : P.deg ≤ b) (l' : b ≤ 128) {u d : F2[X]} (hu : u.degree < (128 : ℕ)) (hd : d.degree < b) :
    P.residue (127 + b) (u * d) = ∑ e, (P.form e (P.residue 128 u) * P.form e (P.residue b d)) • P.gives e := by
  by_cases i : P.inf
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · funext t; have := t.2; omega
    rw [h.residue_inf i l, h.residue_inf i (l.trans l'), h.residue_inf i (by omega), ← h.mul_mod,
      show 127 + b - 1 = (128 - 1) + (b - 1) by omega, reflect_mul]
    · exact natDegree_le_iff_coeff_eq_zero.2 fun N k => (degree_lt_iff_coeff_zero _ _).1 hu N (by omega)
    · exact natDegree_le_iff_coeff_eq_zero.2 fun N k => (degree_lt_iff_coeff_zero _ _).1 hd N (by omega)
  · simp only [residue, if_neg i, h.mul_mod]
theorem Good.onto {b : ℕ} (l : P.deg ≤ b) (a : Bits (Fin P.deg)) : ∃ q : F2[X], q.degree < b ∧ P.residue b q = a := by
  have low : (ofBits _ a).degree < b := (degree_ofBits a).trans_le (by exact_mod_cast l)
  have e : Crt.residue (poly P.modulus) P.deg (ofBits _ a) = a :=
    funext fun t => by rw [residue_of_lt h.isMonic (degree_ofBits a), coeff_ofBits]
  by_cases i : P.inf
  · refine ⟨reflect (b - 1) (ofBits _ a), (degree_lt_iff_coeff_zero _ _).2 fun N k => ?_, by rw [h.residue_inf i l, reflect_reflect, e]⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [coeff_reflect, (degree_lt_iff_coeff_zero _ _).1 low _ (Nat.zero_le _)]
    · rw [coeff_reflect, revAt_eq_self_of_lt (by omega), (degree_lt_iff_coeff_zero _ _).1 low N k]
  · exact ⟨_, low, by rw [residue, if_neg i, e]⟩
end Place
end Vrf.Vole.Crt
