import Reproof.ProtocolDefinitions
/-! Facts on eq, multilinear extensions and sumcheck rounds. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs.Protocol
variable {F : Type} [Field F]

theorem sum_split {M : Type} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ v ∈ range (a * b), f v = ∑ u ∈ range b, ∑ j ∈ range a, f (j + a * u) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp only [add_comm]

theorem eqn_split (a b : ℕ) (r : ℕ → F) {j : ℕ} (u : ℕ) (hj : j < 2 ^ a) :
    eqn (a + b) r (j + 2 ^ a * u) = eqn a r j * eqn b (sh a r) u := by
  unfold eqn sh
  rw [prod_range_add, add_comm j]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [Nat.testBit_two_pow_mul_add _ hj, if_pos (mem_range.mp hi)]
  · refine prod_congr rfl fun i _ => ?_
    rw [Nat.testBit_two_pow_mul_add _ hj, if_neg (show ¬ a + i < a by omega), Nat.add_sub_cancel_left]

theorem ext_zero (y A : ℕ → F) (p : ℕ) : ext 0 y A p = A p := by simp [ext, eqn]

theorem ext_add (a b : ℕ) (y A : ℕ → F) (p : ℕ) : ext (a + b) y A p = ext b (sh a y) (ext a y A) p := by
  unfold ext
  rw [pow_add, sum_split]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [eqn_split a b y u (mem_range.mp hj)]
  have : j + 2 ^ a * u + 2 ^ a * 2 ^ b * p = j + 2 ^ a * (u + 2 ^ b * p) := by ring
  rw [this]; ring

variable [CharP F 2]
theorem two0 : (2 : F) = 0 := CharTwo.two_eq_zero

theorem eqn_one (r : ℕ → F) : eqn 1 r 0 = 1 + r 0 ∧ eqn 1 r 1 = r 0 := by
  constructor
  · simp [eqn]
  · simp only [eqn, prod_range_one, show Nat.testBit 1 0 = true from rfl, if_true]
    linear_combination two0 (F := F)

theorem ext_succ (e : ℕ) (y A : ℕ → F) (p : ℕ) :
    ext (e + 1) y A p = (1 + y e) * ext e y A (2 * p) + y e * ext e y A (2 * p + 1) := by
  rw [ext_add, ext, pow_one, sum_range_succ, sum_range_one, (eqn_one _).1, (eqn_one _).2]
  simp only [sh, add_zero, zero_add, add_comm 1 (2 * p)]

omit [CharP F 2] in
theorem lin_eval (e : ℕ) (y A : ℕ → F) (p : ℕ) (t : F) :
    (lin e y A p).eval t = (1 + t) * ext e y A (2 * p) + t * ext e y A (2 * p + 1) := by
  simp only [lin, eval_add, eval_mul, eval_C, eval_X, eval_one]

theorem lin_y (e : ℕ) (y A : ℕ → F) (p : ℕ) : (lin e y A p).eval (y e) = ext (e + 1) y A p := by
  rw [lin_eval, ext_succ]
omit [CharP F 2] in
theorem lin_0 (e : ℕ) (y A : ℕ → F) (p : ℕ) : (lin e y A p).eval 0 = ext e y A (2 * p) := by
  rw [lin_eval]; ring
theorem lin_1 (e : ℕ) (y A : ℕ → F) (p : ℕ) : (lin e y A p).eval 1 = ext e y A (2 * p + 1) := by
  rw [lin_eval]; linear_combination (ext e y A (2 * p)) * two0 (F := F)
omit [CharP F 2] in
theorem lin_deg (e : ℕ) (y A : ℕ → F) (p : ℕ) : (lin e y A p).natDegree ≤ 1 := by
  unfold lin; compute_degree

omit [CharP F 2] in
theorem quad {h : F[X]} (d : h.natDegree ≤ 2) (t : F) :
    h.eval t = h.coeff 0 + h.coeff 1 * t + h.coeff 2 * t ^ 2 := by
  rw [eval_eq_sum_range' (n := 3) (by omega)]; simp [sum_range_succ]

omit [CharP F 2] in
theorem hS_deg (n m : ℕ) (A B : ℕ → ℕ → F) (y : ℕ → F) (e : ℕ) : (hS n m A B y e).natDegree ≤ 2 := by
  unfold hS
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  exact natDegree_mul_le.trans (add_le_add (lin_deg ..) (lin_deg ..))

/-- the claim before sum round e -/
def St (n m : ℕ) (A B : ℕ → ℕ → F) (y : ℕ → F) (e : ℕ) : F :=
  ∑ p ∈ range (2 ^ (n - e)), ∑ l ∈ range m, ext e y (A l) p * ext e y (B l) p

theorem hS_y (n m : ℕ) (A B : ℕ → ℕ → F) (y : ℕ → F) (e : ℕ) :
    (hS n m A B y e).eval (y e) = St n m A B y (e + 1) := by
  simp only [hS, St, eval_finset_sum, eval_mul, lin_y, Nat.sub_sub]

theorem hS_01 (n m : ℕ) (A B : ℕ → ℕ → F) (y : ℕ → F) {e : ℕ} (he : e < n) :
    (hS n m A B y e).eval 0 + (hS n m A B y e).eval 1 = St n m A B y e := by
  simp only [hS, St, eval_finset_sum, eval_mul, lin_0, lin_1]
  rw [show n - e = (n - e - 1) + 1 by omega, pow_succ', sum_split, ← sum_add_distrib]
  simp only [sum_range_succ, sum_range_zero, zero_add, add_comm 1, Nat.add_sub_cancel]

theorem rounds_eq (n k : ℕ) (A B : ℕ → ℕ → F) (y g g' : ℕ → F)
    (h : ∀ e < n, g e = (hS n k A B y e).coeff 0) (h' : ∀ e < n, g' e = (hS n k A B y e).coeff 2)
    (e : ℕ) (he : e ≤ n) : rounds y g g' (St n k A B y 0) e = St n k A B y e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have a := hS_y n k A B y e
    have b := hS_01 n k A B y (show e < n by omega)
    rw [quad (hS_deg ..)] at a
    rw [quad (hS_deg ..) 0, quad (hS_deg ..) 1] at b
    rw [rounds, ih (by omega), h e (by omega), h' e (by omega), ← a, ← b, smul_eq_mul, smul_eq_mul]
    linear_combination (y e * ((hS n k A B y e).coeff 0 + (hS n k A B y e).coeff 2)) * two0 (F := F)

omit [CharP F 2] in
theorem map_rounds {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (f : M →ₗ[F] N) (y : ℕ → F) (g g' : ℕ → M) (Γ : M) (e : ℕ) :
    f (rounds y g g' Γ e) = rounds y (fun i => f (g i)) (fun i => f (g' i)) (f Γ) e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [rounds, map_add, map_smul, ih]

omit [CharP F 2] in
theorem rounds_congr {M : Type} [AddCommGroup M] [Module F M] {y y' : ℕ → F} {g g' h h' : ℕ → M} (Γ : M) (e : ℕ)
    (a : ∀ i < e, y i = y' i) (b : ∀ i < e, g i = h i) (d : ∀ i < e, g' i = h' i) :
    rounds y g g' Γ e = rounds y' h h' Γ e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [rounds]
    rw [ih (fun i l => a i (by omega)) (fun i l => b i (by omega)) (fun i l => d i (by omega)),
      a e (by omega), b e (by omega), d e (by omega)]

omit [CharP F 2] in
theorem rounds_mem {M : Type} [AddCommGroup M] [Module F M] (U : Submodule F M) (y : ℕ → F) {g g' : ℕ → M} {Γ : M}
    (a : ∀ i, g i ∈ U) (b : ∀ i, g' i ∈ U) (d : Γ ∈ U) (e : ℕ) : rounds y g g' Γ e ∈ U := by
  induction e with
  | zero => exact d
  | succ e ih =>
    exact add_mem (add_mem (a e) (U.smul_mem _ (add_mem ih (b e)))) (U.smul_mem _ (b e))

omit [CharP F 2] in
theorem St_zero (n m : ℕ) (A B : ℕ → ℕ → F) (y : ℕ → F) :
    St n m A B y 0 = ∑ p ∈ range (2 ^ n), ∑ l ∈ range m, A l p * B l p := by
  simp only [St, ext_zero, Nat.sub_zero]
omit [CharP F 2] in
theorem St_end (n m : ℕ) (A B : ℕ → ℕ → F) (y : ℕ → F) :
    St n m A B y n = ∑ l ∈ range m, ext n y (A l) 0 * ext n y (B l) 0 := by
  simp only [St, Nat.sub_self, pow_zero, sum_range_one]

/-- eq rounds on Σ_l w_l (a_l b_l + c_l) -/
def hE (n m : ℕ) (r w : ℕ → F) (a b c : ℕ → ℕ → F) (y : ℕ → F) (e : ℕ) : F[X] :=
  ∑ p ∈ range (2 ^ (n - e)), C (eqn (n - e) (sh (e + 1) r) p) *
    ∑ l ∈ range m, C (w l) * (lin e y (a l) p * lin e y (b l) p + lin e y (c l) p)
def Se (n m : ℕ) (r w : ℕ → F) (a b c : ℕ → ℕ → F) (y : ℕ → F) (e : ℕ) : F :=
  ∑ p ∈ range (2 ^ (n + 1 - e)), eqn (n + 1 - e) (sh e r) p *
    ∑ l ∈ range m, w l * (ext e y (a l) p * ext e y (b l) p + ext e y (c l) p)

variable (n m : ℕ) (r w : ℕ → F) (a b c : ℕ → ℕ → F) (y : ℕ → F)
omit [CharP F 2] in
theorem hE_deg (e : ℕ) : (hE n m r w a b c y e).natDegree ≤ 2 := by
  unfold hE
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans
    (natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans ?_)
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (add_le_add (lin_deg ..) (lin_deg ..)))
    ((lin_deg ..).trans one_le_two))

theorem hE_y (e : ℕ) : (hE n m r w a b c y e).eval (y e) = Se n m r w a b c y (e + 1) := by
  simp only [hE, Se, eval_finset_sum, eval_mul, eval_add, eval_C, lin_y, Nat.add_sub_add_right]

theorem hE_01 {e : ℕ} (he : e ≤ n) : (1 + r e) * (hE n m r w a b c y e).eval 0
    + r e * (hE n m r w a b c y e).eval 1 = Se n m r w a b c y e := by
  simp only [hE, Se, eval_finset_sum, eval_mul, eval_add, eval_C, lin_0, lin_1]
  rw [show n + 1 - e = 1 + (n - e) by omega, pow_add, sum_split, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have s : sh 1 (sh e r) = sh (e + 1) r := funext fun i => by simp only [sh, add_assoc]
  rw [show range (2 ^ 1) = range 2 from rfl, sum_range_succ, sum_range_one,
    eqn_split 1 _ _ p (by norm_num), eqn_split 1 _ _ p (by norm_num), (eqn_one _).1, (eqn_one _).2, s]
  simp only [sh, add_zero, zero_add, pow_one, add_comm 1 (2 * p)]
  ring

theorem eq_run (e : ℕ) (he : e ≤ n + 1) : Se n m r w a b c y 0 + ∑ i ∈ range e,
    ((r i + y i) * (hE n m r w a b c y i).coeff 1 + (r i + y i ^ 2) * (hE n m r w a b c y i).coeff 2)
      = Se n m r w a b c y e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have p := hE_y n m r w a b c y e
    have q := hE_01 n m r w a b c y (show e ≤ n by omega)
    rw [quad (hE_deg ..)] at p
    rw [quad (hE_deg ..) 0, quad (hE_deg ..) 1] at q
    rw [sum_range_succ, ← add_assoc, ih (by omega), ← p, ← q]
    linear_combination (r e * ((hE n m r w a b c y e).coeff 0 + (hE n m r w a b c y e).coeff 1
      + (hE n m r w a b c y e).coeff 2)) * two0 (F := F)


omit [CharP F 2] in
theorem ext_top (n : ℕ) (y A : ℕ → F) : ext n y A 0 = ∑ j ∈ range (2 ^ n), eqn n y j * A j := by
  simp only [ext, mul_zero, add_zero]

theorem ext_const (n : ℕ) (y : ℕ → F) (a : F) (p : ℕ) : ext n y (fun _ => a) p = a := by
  induction n generalizing p with
  | zero => exact ext_zero ..
  | succ n ih => rw [ext_succ, ih, ih]; linear_combination (y n * a) * two0 (F := F)

/-- a table that ignores the first s variables -/
theorem ext_skip (s n : ℕ) (y A : ℕ → F) : ext (s + n) y (fun v => A (v / 2 ^ s)) 0 = ext n (sh s y) A 0 := by
  rw [ext_add]
  refine congrArg (fun B => ext n (sh s y) B 0) (funext fun p => ?_)
  rw [← ext_const s y (A p) p]
  refine sum_congr rfl fun j hj => ?_
  beta_reduce
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (mem_range.mp hj), zero_add]

omit [CharP F 2]
theorem ext_nil (e : ℕ) (y : ℕ → F) (p : ℕ) : ext e y (fun _ => 0) p = 0 := by
  simp only [ext, mul_zero, sum_const_zero]
theorem ext_plus (e : ℕ) (y A B : ℕ → F) (p : ℕ) :
    ext e y (fun v => A v + B v) p = ext e y A p + ext e y B p := by
  simp only [ext, mul_add, sum_add_distrib]
theorem eqn_congr {n : ℕ} {y y' : ℕ → F} (h : ∀ i < n, y i = y' i) : eqn n y = eqn n y' :=
  funext fun _ => prod_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem ext_congr {n : ℕ} {y y' : ℕ → F} (h : ∀ i < n, y i = y' i) : ext n y = ext n y' := by
  funext A p; simp only [ext, eqn_congr h]
theorem lin_congr {n : ℕ} {y y' : ℕ → F} (h : ∀ i < n, y i = y' i) : lin n y = lin n y' := by
  funext A p; simp only [lin, ext_congr h]

theorem nat_add {α : Type} [AddZeroClass α] {n : ℕ} (f g : Fin n → α) (i : ℕ) :
    nat (f + g) i = nat f i + nat g i := by unfold nat; split_ifs <;> simp
theorem nat_fin {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) (i : Fin n) : nat f i = f i := by
  simp [nat]
theorem nat_lt {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) : nat f i = f ⟨i, h⟩ :=
  dif_pos h
theorem nat_fun {α : Type} [Zero α] {n : ℕ} (f : ℕ → α) (i : ℕ) :
    nat (fun p : Fin n => f p) i = if i < n then f i else 0 := by unfold nat; split_ifs <;> rfl
theorem nat_ge {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : n ≤ i) : nat f i = 0 :=
  dif_neg (by omega)
theorem nat_zero {α : Type} [Zero α] {n : ℕ} (i : ℕ) : nat (0 : Fin n → α) i = 0 := by
  unfold nat; split_ifs <;> rfl
theorem sum_nat {R : Type} [Semiring R] {n N : ℕ} (l : n ≤ N) (a : Fin n → R) (h : ℕ → R) :
    ∑ p ∈ range N, nat a p * h p = ∑ p : Fin n, a p * h p := by
  rw [← sum_subset (range_mono l) fun p _ hp => by
    rw [show nat a p = 0 from dif_neg fun q => hp (mem_range.mpr q), zero_mul], sum_range]
  simp only [nat_fin]

/-! s_i and χ_p -/
theorem sp_monic (i : ℕ) : (sp F i).Monic ∧ (sp F i).natDegree = 2 ^ i := by
  induction i with
  | zero => exact ⟨monic_X, natDegree_X⟩
  | succ i ih =>
    have a : (sp F i ^ 2).natDegree = 2 ^ (i + 1) := by rw [natDegree_pow, ih.2, pow_succ']
    have b : (sp F i).natDegree < (sp F i ^ 2).natDegree := by
      rw [a, ih.2]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
    exact ⟨(ih.1.pow 2).add_of_left (degree_lt_degree b), (natDegree_add_eq_left_of_natDegree_lt b).trans a⟩
theorem χ_deg (p : ℕ) : (χ F p).degree = p := by
  rw [χ, degree_eq_natDegree (monic_prod_of_monic _ _ fun i _ => (sp_monic i).1).ne_zero,
    natDegree_prod_of_monic _ _ fun i _ => (sp_monic i).1]
  simp only [(sp_monic _).2, Finset.twoPowSum_toFinset_bitIndices]
theorem χ_zero : χ F 0 = 1 := by simp [χ]
theorem sp_map {K : Type} [Field K] (f : K →+* F) (i : ℕ) : (sp K i).map f = sp F i := by
  induction i with
  | zero => exact map_X f
  | succ i ih => simp only [sp, Polynomial.map_add, Polynomial.map_pow, ih]
end Reproofs.Protocol
