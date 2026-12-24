import Mathlib
/-! RMFE facts for an embedding of four bits into a byte, in any commutative ring of characteristic 2 with
x^8+x^4+x^3+x+1 = 0 (bytes read as polynomials in x). -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset
namespace ByteFieldEmbed
def xt (a : ℕ) : ℕ := if a < 128 then 2 * a else (2 * a) ^^^ 283
def gm : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => (if b % 2 = 1 then a else 0) ^^^ gm n (xt a) (b / 2)
def gfr : ℕ → ℕ → ℕ
  | 0, a => a
  | j+1, a => gfr j (gm 8 a a)
def gtr : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, a => a ^^^ gtr j (gm 8 a a)

variable {K : Type*} [CommRing K] [CharP K 2] (x : K)
def ev : ℕ → ℕ → K
  | 0, _ => 0
  | n+1, a => (if a % 2 = 1 then 1 else 0) + x * ev n (a / 2)

lemma ev_zero (n) : ev x n 0 = 0 := by induction n <;> simp [ev, *]
lemma ev_xor (n a b) : ev x n (a ^^^ b) = ev x n a + ev x n b := by
  induction n generalizing a b with
  | zero => simp [ev]
  | succ n ih =>
    simp only [ev, Nat.xor_div_two, ih, Nat.xor_mod_two_eq_one]
    have h2 : (2:K) = 0 := CharTwo.two_eq_zero
    by_cases p : a % 2 = 1 <;> by_cases q : b % 2 = 1 <;> simp only [p, q] <;> simp
    · linear_combination -h2
    all_goals ring
lemma ev_succ (n a) (h : a < 2 ^ n) : ev x (n+1) a = ev x n a := by
  induction n generalizing a with
  | zero => obtain rfl : a = 0 := by simpa using h
            simp [ev]
  | succ n ih => rw [ev, ih _ (by omega), ev]
lemma xt_lt : ∀ a < 256, xt a < 256 := by decide +kernel
lemma gm_lt (n a b) (h : a < 2 ^ 8) : gm n a b < 2 ^ 8 := by
  induction n generalizing a b with
  | zero => simp [gm]
  | succ n ih => exact Nat.xor_lt_two_pow (by split_ifs <;> omega) (ih _ _ (xt_lt a h))
variable (hx : x^8 + x^4 + x^3 + x + 1 = 0)
include hx
lemma ev_xt (a) (h : a < 256) : ev x 8 (xt a) = x * ev x 8 a := by
  rw [← ev_succ x 8 _ (xt_lt a h)]
  have e : ev x 9 (2 * a) = x * ev x 8 a := by rw [ev]; simp
  have e2 : ev x 9 283 = 0 := by simp [ev]; linear_combination hx
  unfold xt; split_ifs
  · exact e
  · rw [ev_xor, e, e2, add_zero]
lemma ev_gm (n a b) (h : a < 256) : ev x 8 (gm n a b) = ev x 8 a * ev x n b := by
  induction n generalizing a b with
  | zero => simp [gm, ev_zero, ev.eq_1]
  | succ n ih =>
    rw [gm, ev_xor, ih _ _ (xt_lt a h), ev_xt x hx a h, ev.eq_2 x b]
    split_ifs
    · ring
    · rw [ev_zero]; ring
lemma ev_gfr (j a) (h : a < 256) : ev x 8 (gfr j a) = ev x 8 a ^ 2 ^ j ∧ gfr j a < 256 := by
  induction j generalizing a with
  | zero => simp [gfr, h]
  | succ j ih =>
    have := ih _ (gm_lt 8 a a h)
    exact ⟨by rw [gfr, this.1, ev_gm x hx _ _ _ h]; ring, this.2⟩
lemma ev_gtr (j a) (h : a < 256) : ev x 8 (gtr j a) = ∑ i ∈ range j, ev x 8 a ^ 2 ^ i := by
  induction j generalizing a with
  | zero => simp [gtr, ev_zero]
  | succ j ih =>
    rw [gtr, ev_xor, ih _ (gm_lt 8 a a h), ev_gm x hx _ _ _ h, sum_range_succ', add_comm]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · simp

def ok (v th : Fin 4 → ℕ) : Prop := (∀ i, v i < 256 ∧ th i < 256) ∧ v 0 ^^^ v 1 ^^^ v 2 ^^^ v 3 = 1 ∧
  ∀ i a b, gtr 8 (gm 8 (th i) (gm 8 (v a) (v b))) = if a = i ∧ b = i then 1 else 0
instance (v th) : Decidable (ok v th) := by unfold ok; infer_instance

/-- sum v_i = 1 and Tr(th_i phi(a) phi(b)) = a_i b_i for bit vectors a, b. -/
def RMFE (v th : Fin 4 → K) : Prop := ∑ i, v i = 1 ∧ ∀ (i : Fin 4) (a b : Fin 4 → K),
  (∀ i, a i = 0 ∨ a i = 1) → (∀ i, b i = 0 ∨ b i = 1) →
  ∑ j ∈ range 8, (th i * (∑ l, a l * v l) * (∑ l, b l * v l)) ^ 2 ^ j = a i * b i

theorem of_ok {v th} (h : ok v th) : RMFE (fun i => ev x 8 (v i)) (fun i => ev x 8 (th i)) := by
  have e1 : ev x 8 1 = 1 := by simp [ev]
  refine ⟨by rw [Fin.sum_univ_four, ← ev_xor, ← ev_xor, ← ev_xor, h.2.1, e1], fun i a b ha hb => ?_⟩
  have pa : ∀ l j, a l ^ 2 ^ j = a l := fun l j => by rcases ha l with e | e <;> simp [e]
  have pb : ∀ l j, b l ^ 2 ^ j = b l := fun l j => by rcases hb l with e | e <;> simp [e]
  have key : ∀ l m, ∑ j ∈ range 8, (ev x 8 (th i) * (ev x 8 (v l) * ev x 8 (v m))) ^ 2 ^ j
      = if l = i ∧ m = i then 1 else 0 := fun l m => by
    rw [← ev_gm x hx _ _ _ (h.1 l).1, ← ev_gm x hx _ _ _ (h.1 i).2,
      ← ev_gtr x hx _ _ (gm_lt _ _ _ (h.1 i).2), h.2.2]
    split_ifs; exacts [e1, ev_zero x _]
  have : ∀ j, (ev x 8 (th i) * (∑ l, a l * ev x 8 (v l)) * (∑ l, b l * ev x 8 (v l))) ^ 2 ^ j
      = ∑ l, ∑ m, a l * b m * (ev x 8 (th i) * (ev x 8 (v l) * ev x 8 (v m))) ^ 2 ^ j := fun j => by
    rw [mul_assoc, sum_mul_sum]
    simp only [mul_sum, sum_pow_char_pow, mul_pow, pa, pb]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [this]
  rw [sum_comm]
  simp only [sum_comm (s := range 8), ← mul_sum, key, ite_and]
  simp

theorem rmfe_eval_points : RMFE (fun i => ev x 8 (![2,16,77,94] i)) (fun i => ev x 8 (![147,138,218,126] i)) :=
  of_ok x hx (by decide +kernel)

omit hx in
/-- Tr(th_i (phi(a) + (1+phi(b)) phi(c))) = a_i + (1+b_i) c_i for bit vectors a, b, c: the chi bit (uses phi(1) = 1). -/
theorem chi_bit {v th : Fin 4 → K} (h : RMFE v th) (i : Fin 4) (a b c : Fin 4 → K)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1) (hc : ∀ i, c i = 0 ∨ c i = 1) :
    ∑ j ∈ range 8, (th i * ((∑ l, a l * v l) + (1 + ∑ l, b l * v l) * ∑ l, c l * v l)) ^ 2 ^ j
      = a i + (1 + b i) * c i := by
  have h1 := h.2 i a (fun _ => 1) ha (by simp)
  have h2 := h.2 i c (fun _ => 1) hc (by simp)
  have h3 := h.2 i b c hb hc
  simp only [one_mul, h.1, mul_one] at h1 h2
  simp only [mul_add, add_mul, one_mul, add_pow_char_pow, sum_add_distrib, ← mul_assoc, h1, h2, h3]

omit hx in
open Polynomial in
/-- Every field with 256 elements has such an x, so the constants give an embedding in the byte field. -/
theorem byte_field (G : Type*) [Field G] [Fintype G] [CharP G 2] (hG : Fintype.card G = 256) :
    ∃ x : G, x^8 + x^4 + x^3 + x + 1 = 0 ∧
      RMFE (fun i => ev x 8 (![2,16,77,94] i)) (fun i => ev x 8 (![147,138,218,126] i)) := by
  set f : G[X] := X^8 + X^4 + X^3 + X + 1 with hf
  have hd : f.degree = 8 := by rw [hf]; compute_degree!
  haveI : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial _ (by rw [hd]; decide)
  haveI : CharP (AdjoinRoot f) 2 := charP_of_injective_algebraMap (algebraMap G (AdjoinRoot f)).injective 2
  have hr : (AdjoinRoot.root f)^8 + (AdjoinRoot.root f)^4 + (AdjoinRoot.root f)^3 + AdjoinRoot.root f + 1 = 0 := by
    have := AdjoinRoot.mk_self (f := f)
    rw [← AdjoinRoot.aeval_eq] at this
    simpa [hf] using this
  have h2 := (ev_gfr _ hr 8 2 (by norm_num)).1
  rw [show gfr 8 2 = 2 by decide +kernel, show ev (AdjoinRoot.root f) 8 2 = AdjoinRoot.root f by simp [ev]] at h2
  have hdv : f ∣ X ^ Fintype.card G - X := by
    rw [← AdjoinRoot.mk_eq_zero, hG, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]; exact h2.symm
  have hne := FiniteField.X_pow_card_sub_X_ne_zero G (Fintype.one_lt_card (α := G))
  have hs : (X ^ Fintype.card G - X : G[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq G Fintype.one_lt_card]; rfl
  obtain ⟨x, hx⟩ := (hs.of_dvd hne hdv).exists_eval_eq_zero (by rw [hd]; decide)
  have hx' : x^8 + x^4 + x^3 + x + 1 = 0 := by simpa [hf] using hx
  exact ⟨x, hx', rmfe_eval_points x hx'⟩

#print axioms byte_field
#print axioms rmfe_eval_points
#print axioms chi_bit
end ByteFieldEmbed
