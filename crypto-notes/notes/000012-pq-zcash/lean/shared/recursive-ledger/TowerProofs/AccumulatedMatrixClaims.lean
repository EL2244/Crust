import TowerProofs.BatchRingSwitch
/-! ACC (matrix claims over the extension field E), with the deferred matrix value. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
section Gen
variable {K : Type} [Field K] [Fintype K]
/-- value of an eq-weighted sum after the coins rs, with n coins to go -/
def eqv {ι : Type} (c : List K) (Q : (ι → K) → K) (t : ι → ℕ → K) (n : ℕ) (rs : List K) : K :=
  ∑ j ∈ range (2 ^ n), eqT (c.drop rs.length) j * Q fun m => folds rs (t m) j
theorem eq_step {ι : Type} {c : List K} {Q : (ι → K) → K} {t : ι → ℕ → K} {d n rs v} {h : K → K}
    (hQ : ∀ f : ι → K → K, (∀ m, Deg 1 (f m)) → Deg d fun x => Q fun m => f m x) (l : rs.length < c.length) (hd : Deg d h)
    (e : (1 - c.getD rs.length 0) * h 0 + c.getD rs.length 0 * h 1 = v) (ne : v ≠ eqv c Q t (n + 1) rs) :
    (pr fun x => h x = eqv c Q t n (rs ++ [x])) ≤ d / Fintype.card K := by
  simp only [eqv, folds_snoc, List.length_append, List.length_singleton]
  refine hd.pr (Deg.sum _ fun j _ => Deg.cmul _ (hQ _ fun m => fold_deg _ j)) fun y => ne ?_
  rw [← e, y, eqv, Lv.drop_cons l, sum_pow]
  simp only [fold_zero, fold_one, mul_sum, ← sum_add_distrib, eqT]
  refine sum_congr rfl fun j _ => ?_
  have a : (2 * j + 1) / 2 = j := by omega
  simp [a]; ring
theorem eqv_end {ι : Type} {c rs : List K} (Q : (ι → K) → K) (t : ι → ℕ → K) (l : rs.length = c.length) : eqv c Q t 0 rs = Q fun m => mle rs (t m) := by
  simp [eqv, l, eqT, mle]
theorem eq_nz' {n} {f : ℕ → K} (h : ∃ i < 2 ^ n, f i ≠ 0) :
    (pr fun c : Fin n → K => ∑ i ∈ range (2 ^ n), eqT (List.ofFn c) i * f i = 0) ≤ n / Fintype.card K := by
  refine (pr_mono fun c e => ?_).trans (folds_nz n 1 (by simpa using h))
  simpa [folds_eq] using e
def hf (p q : K) (f : ℕ → K) : ℕ → K := fun i => p * f (2 * i) + q * f (2 * i + 1)
def ha (xs : List K) (f : ℕ → K) : ℕ → K := xs.foldl (fun f x => hf 1 x f) f
def hb (xs : List K) (f : ℕ → K) : ℕ → K := xs.foldl (fun f x => hf x 1 f) f
theorem h_sum {ι : Type} (p q : K → K) (s : Finset ι) (c : ι → K) : ∀ (xs : List K) (f : ι → ℕ → K) (j),
    xs.foldl (fun f x => hf (p x) (q x) f) (fun i => ∑ k ∈ s, f k i * c k) j = ∑ k ∈ s, xs.foldl (fun f x => hf (p x) (q x) f) (f k) j * c k
  | [], _, _ => rfl
  | x :: xs, f, j => by
    simp only [List.foldl_cons, ← h_sum p q s c xs]
    refine congrArg (fun g => xs.foldl (fun f x => hf (p x) (q x) f) g j) (funext fun i => ?_)
    simp only [hf, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
end Gen
variable {K E Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] [Field E] [Fintype E] [CharP E 2] (dK : Msg → ℕ → K) (dE : Msg → ℕ → E)
/-- the matrix claims of a program: np products of the factors m < nf (grp m = its product), factor = sh * one + sum cf * export;
export vi p is the claimed value of product p against the matrix -/
structure Acc (E : Type) where
  (nr nx nf np dg : ℕ)
  (sh cst : List E → ℕ → E)
  cf : List E → ℕ → ℕ → E
  (grp vi : ℕ → ℕ)
structure ESrc (E Cell : Type) where
  c1 : Cell → Option E
  cv : (n : ℕ) → Cell → Option (E × (Fin n → E))
structure AccOut (E : Type) where
  (a rp : List E)
  (T FB : E)
  CO : ℕ → E
namespace Acc
variable (A : Acc E) (se : ESrc E Cell)
def fc (a : List E) (η : E) (m i : ℕ) : E := if m < A.nf then A.cf a m i else ∑ p ∈ range A.np, if i = A.vi p then η ^ p else 0
def fs (a : List E) (m : ℕ) : E := if m < A.nf then A.sh a m else 0
def Q (a : List E) (η T κ : E) (g : ℕ → E) : E := T * (∑ p ∈ range A.np, η ^ p * (A.cst a p * ∏ m ∈ range A.nf with A.grp m = p, g m)) + κ * g A.nf
noncomputable def run (ln : ℕ) (one : ℕ → E) : IP Msg Cell (AccOut E) :=
  chal (se.cv ln) fun c => send 24 fun vv => (qrounds dE se.c1 A.nr (dE vv 0)).bind fun a => send 24 fun T => chal se.c1 fun κ =>
  (rounds se.c1 (24 * A.dg) (fun rs v m x => v + (List.ofFn c.2).getD rs.length 0 * ∑ j ∈ range A.dg, dE m j + ∑ j ∈ range A.dg, dE m j * x ^ (j + 1)) ln []
    (a.2 + κ * dE vv 0)).bind fun r => send (24 * (A.nf + 1)) fun tb => chal se.c1 fun be => check (r.2 = A.Q a.1 c.1 (dE T 0) κ (dE tb)) <|
  .ret ⟨a.1, r.1, dE T 0, ∑ m ∈ range (A.nf + 1), be ^ m * (dE tb m + A.fs a.1 m * mle r.1 one), fun i => ∑ m ∈ range (A.nf + 1), be ^ m * A.fc a.1 c.1 m i⟩
/-- u p is the table whose extension is product p -/
def Tens (one : E) (X : ℕ → E) (u : ℕ → ℕ → E) : Prop := ∀ p < A.np, ∀ a : List E, a.length = A.nr →
  mle a (u p) = A.cst a p * ∏ m ∈ range A.nf with A.grp m = p, (A.sh a m * one + ∑ i ∈ range A.nx, A.cf a m i * X i)
def OK : Prop := A.nf ≤ 63 ∧ A.dg ≤ 64 ∧ A.np ≤ 33 ∧ ∀ p < A.np, A.vi p < A.nx
variable [Fintype Cell] {ε : ℝ} {se A}
theorem run_len (he : 0 ≤ ε) {ln one} : Safe ε (fun o => o.rp.length = ln) (A.run dE se ln one) :=
  safe_chal0 he fun _ _ => (safe_true he _ fun _ => trivial).bind fun _ _ _ => safe_chal0 he fun _ => (safe_rounds0 he _ _ _).bind fun r x _ =>
    safe_chal0 he fun _ => safe_check fun _ => by simpa [Safe] using x
/-- soundness of ACC up to the bridge -/
theorem run_safe (he : 0 ≤ ε) (hA : A.OK) (h1 : Draw ε (64 / Fintype.card E) se.c1) {ln} (hl : ln ≤ 32) (hv : Draw ε (64 / Fintype.card E) (se.cv ln))
    {one : ℕ → E} {X : ℕ → ℕ → E} {u : ℕ → ℕ → ℕ → E} {M : ℕ → E} (hT : ∀ c < 2 ^ ln, A.Tens (one c) (X c) (u c))
    (h : ∃ c < 2 ^ ln, ∃ p < A.np, X c (A.vi p) ≠ ip A.nr M (u c p)) :
    Safe ε (fun o => o.T = mle o.a M → o.rp.length = ln ∧ o.FB ≠ mle o.rp fun c => ∑ i ∈ range A.nx, o.CO i * X c i) (A.run dE se ln one) := by
  obtain ⟨c0, hc, h⟩ := h
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have d : ∀ a : ℝ, a ≤ 64 → Draw ε (a / Fintype.card E) se.c1 := fun a l => h1.le (by gcongr)
  refine safe_chal hv (fun c => ∑ j ∈ range (2 ^ ln), eqT (List.ofFn c.2) j *
    (∑ p ∈ range A.np, c.1 ^ p * X j (A.vi p) - ∑ p ∈ range A.np, c.1 ^ p * ip A.nr M (u j p)) = 0) ?_ fun c x vv => ?_
  · refine (pr_prod2 (δ := ln / Fintype.card E) (by positivity) fun η n => ?_).trans
      ((add_le_add (pow_ne h (m := 32) (by exact_mod_cast hA.2.2.1)) le_rfl).trans ?_)
    · exact eq_nz' (f := fun j => ∑ p ∈ range A.np, η ^ p * X j (A.vi p) - ∑ p ∈ range A.np, η ^ p * ip A.nr M (u j p)) ⟨c0, hc, sub_ne_zero.mpr n⟩
    rw [← add_div]; gcongr
    have : (ln : ℝ) ≤ 32 := by exact_mod_cast hl
    linarith
  let U := fun y => ∑ j ∈ range (2 ^ ln), eqT (List.ofFn c.2) j * ∑ p ∈ range A.np, c.1 ^ p * u j p y
  let V := ∑ j ∈ range (2 ^ ln), eqT (List.ofFn c.2) j * ∑ p ∈ range A.np, c.1 ^ p * X j (A.vi p)
  refine Safe.bind (φ := fun a => a.1.length = A.nr ∧ ∃ i < 2, [a.2, dE vv 0].getD i 0 ≠ [mle a.1 M * mle a.1 U, V].getD i 0) ?_ fun a y T => ?_
  · by_cases e : dE vv 0 = V
    · refine (qrounds_safe dE (d 2 (by norm_num)) (fun n rs => ip n (folds rs M) (folds rs U)) (fun n rs => by simpa using ip_deg _ _ _)
        (fun n rs => by simpa using ip_succ _ _ _) fun z => x ?_).mono fun a y => ⟨y.2, 0, by norm_num, by simpa [ip, mle] using y.1⟩
      simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
      refine e.symm.trans (z.trans ?_)
      simp only [folds_nil, ip, U, mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · exact (safe_rounds0 he _ _ _).mono fun a y => ⟨by simpa using y, 1, by norm_num, e⟩
  by_cases eT : dE T 0 = mle a.1 M
  swap
  · exact safe_chal0 he fun _ => (safe_true he _ fun _ => trivial).bind fun _ _ _ => safe_chal0 he fun _ => safe_check fun _ z => absurd z eT
  refine safe_chal (d 1 (by norm_num)) _ (pow_ne y.2 (m := 1) (by norm_num)) fun κ z => ?_
  let t := fun m j => A.fs a.1 m * one j + ∑ i ∈ range A.nx, A.fc a.1 c.1 m i * X j i
  refine (safe_rounds (d (64 : ℕ) (by norm_num)) (fun n rs v => n + rs.length = ln ∧ v ≠ eqv (List.ofFn c.2) (A.Q a.1 c.1 (dE T 0) κ) t n rs)
    (fun n rs v m i => ?_) ln [] _ ⟨rfl, fun e => z ?_⟩).bind fun r w tb => ?_
  · refine le_trans (pr_mono fun x e => ?_) (eq_step (d := 64) (h := fun x => v + (List.ofFn c.2).getD rs.length 0 * ∑ j ∈ range A.dg, dE m j +
      ∑ j ∈ range A.dg, dE m j * x ^ (j + 1)) (fun f hf => ?_) (by simp; omega) ?_ ?_ i.2)
    · by_contra n; exact e ⟨by simp; omega, n⟩
    · exact (Deg.cmul _ (Deg.sum _ fun p _ => Deg.cmul _ (Deg.cmul _ ((Deg.prod _ fun m _ => hf m).le
        ((card_filter_le _ _).trans (by rw [card_range]; have := hA.1; omega)))))).add (Deg.cmul _ ((hf _).le (by norm_num)))
    · exact (Deg.const _).add (Deg.sum _ fun j hj => Deg.cmul _ ((Deg.pow _).le (by have := mem_range.mp hj; have := hA.2.1; omega)))
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, one_pow, mul_one]
      linear_combination ((List.ofFn c.2).getD rs.length 0 * ∑ j ∈ range A.dg, dE m j) * two
  · simp only [sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, pow_zero, pow_one, one_mul, zero_add]
    rw [e, ← eT]
    simp only [eqv, List.length_nil, List.drop_zero, folds_nil, Q, U, V, mle, folds_sum, mul_sum (range (2 ^ ln)), ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have e1 : t A.nf j = ∑ p ∈ range A.np, c.1 ^ p * X j (A.vi p) := by
      simp only [t, fs, fc, lt_irrefl, if_false, zero_mul, zero_add, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun p hp => by simp [hA.2.2.2 p (mem_range.mp hp)]
    rw [e1, sum_congr rfl (g := fun p => c.1 ^ p * folds a.1 (u j p) 0) fun p hp => by
      rw [← mle, hT j (mem_range.mp hj) p (mem_range.mp hp) _ y.1]; congr 2
      exact prod_congr rfl fun m hm => by simp only [t, fs, fc, if_pos (mem_range.mp (mem_filter.mp hm).1)]]
    ring
  by_cases c1 : r.2 = A.Q a.1 c.1 (dE T 0) κ (dE tb)
  swap
  · exact safe_chal0 he fun _ => safe_check fun z => absurd z c1
  have : ∃ m < A.nf + 1, dE tb m ≠ mle r.1 (t m) := by
    by_contra n; push Not at n
    refine w.1.2 ?_
    rw [eqv_end _ _ (by simpa using w.2), c1, Q, Q, n _ (by omega)]; congr 2
    exact sum_congr rfl fun p _ => by rw [prod_congr rfl fun m hm => n m (by have := mem_range.mp (mem_filter.mp hm).1; omega)]
  refine safe_chal (d 63 (by norm_num)) _ (pow_ne this (m := 63) (by exact_mod_cast Nat.succ_le_succ hA.1)) fun be n => safe_check fun _ _ =>
    ⟨by simpa using w.2, fun e => n ?_⟩
  have e2 : ∀ m, mle r.1 (t m) = A.fs a.1 m * mle r.1 one + ∑ i ∈ range A.nx, A.fc a.1 c.1 m i * mle r.1 fun j => X j i := fun m => by
    have := mle_lin r.1 one (fun j => ∑ i ∈ range A.nx, A.fc a.1 c.1 m i * X j i) (A.fs a.1 m) 1
    simpa only [one_mul, mle, folds_sum] using this
  simp only [mle, folds_sum] at e e2
  simp only [sum_mul, mul_add, sum_add_distrib, mul_assoc] at e
  simp only [mle, e2, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (s := range (A.nf + 1))]
  linear_combination e - (∑ m ∈ range (A.nf + 1), be ^ m * (A.fs a.1 m * folds r.1 one 0)) * two
end Acc
#print axioms Acc.run_safe
end TowerProofs
