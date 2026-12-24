import Mathlib
/-! Places, as a calculus of limits. -/
open Polynomial Finset
namespace ShortAgreementSets
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- a place of E over K with values in K: Lim x c says that x is finite with value c -/
structure Place (K E : Type*) [Field K] [Field E] [Algebra K E] where
  Lim : E → K → Prop
  const : ∀ c, Lim (algebraMap K E c) c
  add : ∀ {x y c d}, Lim x c → Lim y d → Lim (x + y) (c + d)
  mul : ∀ {x y c d}, Lim x c → Lim y d → Lim (x * y) (c * d)
  uniq : ∀ {x c d}, Lim x c → Lim x d → c = d
  total : ∀ x, (∃ c, Lim x c) ∨ Lim x⁻¹ 0

namespace Place
variable (P : Place K E) {x y : E} {c d : K}
lemma zero : P.Lim 0 0 := by simpa using P.const 0
lemma one : P.Lim 1 1 := by simpa using P.const 1
lemma congr (h : P.Lim x c) (e : x = y) (e' : c = d) : P.Lim y d := e ▸ e' ▸ h
lemma neg (h : P.Lim x c) : P.Lim (-x) (-c) := by simpa using P.mul (P.const (-1)) h
lemma sub (h : P.Lim x c) (h' : P.Lim y d) : P.Lim (x - y) (c - d) := by
  simpa [sub_eq_add_neg] using P.add h (P.neg h')
lemma pow (h : P.Lim x c) (n : ℕ) : P.Lim (x ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using P.one
  | succ n ih => simpa [pow_succ] using P.mul ih h
lemma sum {ι : Type*} (s : Finset ι) {f : ι → E} {g : ι → K} (h : ∀ i ∈ s, P.Lim (f i) (g i)) :
    P.Lim (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.zero
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact P.add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))
/-- two equal elements have equal values -/
lemma eq (h : P.Lim x c) (h' : P.Lim y d) (e : x = y) : c = d := P.uniq (e ▸ h) h'
lemma not_both (hx : x ≠ 0) (h : P.Lim x c) (h' : P.Lim x⁻¹ 0) : False :=
  one_ne_zero ((P.eq P.one (P.mul h h') (mul_inv_cancel₀ hx).symm).trans (mul_zero c))
lemma inv (h : P.Lim x c) (hc : c ≠ 0) : P.Lim x⁻¹ c⁻¹ := by
  have hx : x ≠ 0 := fun e => hc (P.eq h P.zero e)
  rcases P.total x⁻¹ with ⟨d, hd⟩ | h0
  · exact P.congr hd rfl (eq_inv_of_mul_eq_one_right (P.eq (P.mul h hd) P.one (mul_inv_cancel₀ hx)))
  · exact absurd (P.eq h h0 (inv_inv x).symm) hc
lemma of_pow {n : ℕ} (hn : n ≠ 0) (h : P.Lim (x ^ n) c) : ∃ d, P.Lim x d ∧ d ^ n = c := by
  rcases P.total x with ⟨d, hd⟩ | h0
  · exact ⟨d, hd, P.uniq (P.pow hd n) h⟩
  · by_cases hx : x = 0
    · exact ⟨0, hx ▸ P.zero, P.eq (P.pow P.zero n) h (by rw [hx])⟩
    · exact (P.not_both (pow_ne_zero n hx) h (P.congr (P.pow h0 n) (inv_pow _ _) (zero_pow hn))).elim
lemma of_sq (h : P.Lim (x ^ 2) 0) : P.Lim x 0 := by
  obtain ⟨d, hd, e⟩ := P.of_pow two_ne_zero h
  exact P.congr hd rfl (pow_eq_zero_iff two_ne_zero |>.1 e)
/-- the larger of two -/
lemma max2 (x y : E) (hy : y ≠ 0) : ∃ k c d, k ≠ 0 ∧ P.Lim (x / k) c ∧ P.Lim (y / k) d ∧
    (c = 1 ∨ d = 1) := by
  by_cases hx : x = 0
  · exact ⟨y, 0, 1, hy, by simpa [hx] using P.zero, by simpa [hy] using P.one, Or.inr rfl⟩
  rcases P.total (x / y) with ⟨c, hc⟩ | h
  · exact ⟨y, c, 1, hy, hc, by simpa [hy] using P.one, Or.inr rfl⟩
  · exact ⟨x, 1, 0, hx, by simpa [hx] using P.one, by simpa using h, Or.inl rfl⟩
lemma max3 (x y z : E) (hy : y ≠ 0) : ∃ k c d e, k ≠ 0 ∧ P.Lim (x / k) c ∧ P.Lim (y / k) d ∧
    P.Lim (z / k) e ∧ (c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) := by
  obtain ⟨k, c, d, hk, h1, h2, h3⟩ := P.max2 x y hy
  obtain ⟨l, e, f, hl, h4, h5, h6⟩ := P.max2 z k hk
  refine ⟨l, c * f, d * f, e, hl, P.congr (P.mul h1 h5) (by field_simp) rfl,
    P.congr (P.mul h2 h5) (by field_simp) rfl, h4, ?_⟩
  rcases h6 with rfl | rfl
  · simp
  · rcases h3 with rfl | rfl <;> simp

/-- coefficientwise limit -/
def PLim (p : E[X]) (q : K[X]) : Prop := ∀ i, P.Lim (p.coeff i) (q.coeff i)
variable {p p' : E[X]} {q q' : K[X]}
lemma pmap (q : K[X]) : P.PLim (q.map (algebraMap K E)) q := fun i => by
  rw [coeff_map]; exact P.const _
lemma pC (h : P.Lim x c) : P.PLim (C x) (C c) := fun i => by
  simp only [coeff_C]; split_ifs; exacts [h, P.zero]
lemma pX : P.PLim X X := by simpa using P.pmap X
lemma padd (h : P.PLim p q) (h' : P.PLim p' q') : P.PLim (p + p') (q + q') := fun i => by
  simpa using P.add (h i) (h' i)
lemma psub (h : P.PLim p q) (h' : P.PLim p' q') : P.PLim (p - p') (q - q') := fun i => by
  simpa using P.sub (h i) (h' i)
lemma pmul (h : P.PLim p q) (h' : P.PLim p' q') : P.PLim (p * p') (q * q') := fun i => by
  rw [coeff_mul, coeff_mul]; exact P.sum _ fun z _ => P.mul (h _) (h' _)
lemma pcongr (h : P.PLim p q) (e : p = p') (e' : q = q') : P.PLim p' q' := e ▸ e' ▸ h
lemma pdeg {n : ℕ} (h : P.PLim p q) (hp : p.natDegree ≤ n) : q.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
    P.eq (h i) P.zero (coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi))
lemma pdvd {D : K[X]} (h : P.PLim p q) (hD : D.map (algebraMap K E) ∣ p) : D ∣ q := by
  let O : Submodule K E :=
    { carrier := {x | ∃ c, P.Lim x c}
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, P.add h h'⟩
      zero_mem' := ⟨_, P.zero⟩
      smul_mem' := fun c x ⟨_, h⟩ =>
        ⟨_, P.congr (P.mul (P.const c) h) (Algebra.smul_def c x).symm rfl⟩ }
  choose f hf using fun x : O => x.2
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (p := O)
    { toFun := f
      map_add' := fun x y => P.uniq (hf _) (P.add (hf x) (hf y))
      map_smul' := fun c x => P.eq (hf _) (P.mul (P.const c) (hf x)) (Algebra.smul_def c x.1) }
  obtain ⟨g, rfl⟩ := hD
  have hc : ∀ i, (g.sum fun j a => monomial j (π a)).coeff i = π (g.coeff i) := fun i => by
    simp only [Polynomial.sum, finsetSum_coeff, coeff_monomial, sum_ite_eq']
    split_ifs with h0
    · rfl
    · rw [notMem_support_iff.1 h0, map_zero]
  refine ⟨g.sum fun j a => monomial j (π a), Polynomial.ext fun i => ?_⟩
  rw [← P.uniq (hf ⟨_, _, h i⟩) (h i), show f ⟨_, _, h i⟩ = π _ from
    (LinearMap.congr_fun hπ ⟨_, _, h i⟩).symm]
  simp only [Submodule.subtype_apply, coeff_mul, hc, map_sum, coeff_map, ← Algebra.smul_def, map_smul,
    smul_eq_mul]
/-- value at infinity of p(x) / x^n -/
lemma top {n : ℕ} (h : P.PLim p q) (hp : p.natDegree ≤ n) (hx : x ≠ 0) (h0 : P.Lim x⁻¹ 0) :
    P.Lim (p.eval x * x⁻¹ ^ n) (q.coeff n) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), sum_range_succ, add_mul, sum_mul]
  refine P.congr (P.add (P.sum (range n) (f := fun i => p.coeff i * x ^ i * x⁻¹ ^ n)
    (g := fun _ => 0) fun i hi => ?_) (h n)) ?_ (by simp)
  swap
  · rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
  exact P.congr (P.mul (h i) (P.pow h0 (j + 1))) (by
    rw [add_assoc, pow_add _ i, mul_assoc, ← mul_assoc (x ^ i), ← mul_pow, mul_inv_cancel₀ hx, one_pow,
      one_mul]) (by simp)
end Place
end ShortAgreementSets
