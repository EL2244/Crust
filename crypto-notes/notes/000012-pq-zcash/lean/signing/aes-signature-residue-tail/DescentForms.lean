import StateRestoration
/-! The weight recursions of the byte format are the descent on explicit forms, and these
forms evaluate to the gates. A byte is (cell, j). -/
open Finset Polynomial
namespace AesProofSig
open AesBytes

section gen
variable {L U G : Type} [Field L] [Fintype L] [Fintype U] [Fintype G] (du : Fin 8 → L)
/-- From coefficients n(byte, i), i < 2^k, on psi^i(byte) to coefficients on psi^J(word). -/
def Ex (ψ : L ≃+* L) (k : ℕ) : (U × Fin 8 → ℕ → L) →ₗ[L] (U → ℕ → L) where
  toFun n W J := ∑ j, n (W, j) (J % 2 ^ k) * (ψ ^ J) (du j)
  map_add' a b := by funext W J; simp [add_mul, sum_add_distrib]
  map_smul' c a := by funext W J; simp [mul_sum, mul_assoc]
lemma Ex_apply (ψ : L ≃+* L) (k) (n : U × Fin 8 → ℕ → L) (W J) :
    Ex du ψ k n W J = ∑ j, n (W, j) (J % 2 ^ k) * (ψ ^ J) (du j) := rfl
lemma symm_pow (ψ : L ≃+* L) (i) (c x : L) : ψ.symm (c * (ψ ^ (2 * i + 1)) x) = ψ.symm c * ((ψ ^ 2) ^ i) x := by
  rw [map_mul, pow_succ', RingAut.mul_apply, RingEquiv.symm_apply_apply, pow_mul]
lemma Ex_evn (ψ : L ≃+* L) (k) (n : U × Fin 8 → ℕ → L) : evn (Ex du ψ (k + 1) n) = Ex du (ψ ^ 2) k (evn n) := by
  funext W J; simp only [evn, Ex_apply, pow_succ' 2 k, Nat.mul_mod_mul_left, pow_mul]
lemma Ex_odd (ψ : L ≃+* L) (k) (n : U × Fin 8 → ℕ → L) : odd ψ (Ex du ψ (k + 1) n) = Ex du (ψ ^ 2) k (odd ψ n) := by
  funext W J
  have : (2 * J + 1) % 2 ^ (k + 1) = 2 * (J % 2 ^ k) + 1 := by
    rw [pow_succ', Nat.mod_mul, show (2 * J + 1) / 2 = J by omega]; omega
  simp only [odd, Ex_apply, this, map_sum, symm_pow]
def Tr (ψ : L ≃+* L) (r : ℕ) (y : L) : L := ∑ i ∈ range (2 ^ r), (ψ ^ i) y
lemma lin_Ex (v : U → L) (r) : ∀ (k : ℕ) (ψ : L ≃+* L) (n : U × Fin 8 → ℕ → L),
    lin v ψ (r + k) (Ex du ψ k n) = lin (fun b => Tr (ψ ^ 2 ^ k) r (du b.2 * v b.1)) ψ k n
  | 0, ψ, n => by
    simp only [lin, Ex_apply, Tr, Fintype.sum_prod_type, pow_zero, Nat.mod_one, pow_one, add_zero, range_one,
      sum_singleton, RingAut.one_apply, sum_mul, mul_sum, map_mul, mul_assoc]
    exact sum_congr rfl fun _ _ => sum_comm
  | k + 1, ψ, n => by
    rw [← add_assoc, lin_split, lin_split, Ex_evn, Ex_odd, lin_Ex v r k, lin_Ex v r k, ← pow_mul, ← pow_succ']
/-- The descent may be run on bytes. -/
lemma Ex_desc (v : U → L) (r) : ∀ (k : ℕ) (ψ : L ≃+* L) δ (n : U × Fin 8 → ℕ → L),
    dC k ψ δ (Ex du ψ k n) = Ex du (ψ ^ 2 ^ k) 0 (dC k ψ δ n) ∧
    dM v r k ψ δ (Ex du ψ k n) = dM (fun b => Tr (ψ ^ 2 ^ k) r (du b.2 * v b.1)) 0 k ψ δ n
  | 0, _, _, _ => by simp [dC, dM]
  | k + 1, ψ, δ, n => by
    obtain ⟨a, b⟩ := Ex_desc v r k (ψ ^ 2) (Fin.tail δ) (evn n + δ 0 • odd ψ n)
    simp only [dC, dM, Ex_evn, Ex_odd, ← map_smul, ← map_add, a, b, lin_Ex, ← pow_mul, ← pow_succ', zero_add, and_self]
/-- The gamma update: ga += de rt(ga), o = sum rt(ga) Tr_(s+1)(du t). -/
def gaC : (n : ℕ) → (L ≃+* L) → (Fin n → L) → (U × Fin 8 → L) → U × Fin 8 → L
  | 0, _, _, ga => ga
  | n + 1, ψ, δ, ga => gaC n (ψ ^ 2) (Fin.tail δ) fun b => ga b + δ 0 * ψ.symm (ga b)
def gaM (v : U → L) : (n : ℕ) → (L ≃+* L) → (Fin n → L) → (U × Fin 8 → L) → Fin n → L
  | 0, _, _, _ => default
  | n + 1, ψ, δ, ga => Fin.cons (∑ b, ψ.symm (ga b) * Tr (ψ ^ 2) n (du b.2 * v b.1))
      (gaM v n (ψ ^ 2) (Fin.tail δ) fun b => ga b + δ 0 * ψ.symm (ga b))
lemma Ex0_desc (v : U → L) : ∀ (k : ℕ) (ψ : L ≃+* L) δ (n : U × Fin 8 → ℕ → L),
    (∀ W, dC k ψ δ (Ex du ψ 0 n) W 0 = ∑ j, gaC k ψ δ (fun b => n b 0) (W, j) * du j) ∧
    dM v 0 k ψ δ (Ex du ψ 0 n) = gaM du v k ψ δ fun b => n b 0
  | 0, _, _, _ => by simp [dC, dM, gaC, gaM, Ex_apply]
  | k + 1, ψ, δ, n => by
    have e : evn (Ex du ψ 0 n) = Ex du (ψ ^ 2) 0 n := by
      funext W J; simp only [evn, Ex_apply, pow_zero, Nat.mod_one, pow_mul]
    have o : odd ψ (Ex du ψ 0 n) = Ex du (ψ ^ 2) 0 fun b i => ψ.symm (n b i) := by
      funext W J; simp only [odd, Ex_apply, pow_zero, Nat.mod_one, map_sum, symm_pow]
    obtain ⟨a, b⟩ := Ex0_desc v k (ψ ^ 2) (Fin.tail δ) (n + δ 0 • fun b i => ψ.symm (n b i))
    have l := lin_Ex du v k 0 (ψ ^ 2) fun b i => ψ.symm (n b i)
    simp only [dC, dM, gaC, gaM, e, o, ← map_smul, ← map_add, a, b, zero_add]
    refine ⟨fun _ => rfl, ?_⟩
    rw [add_zero] at l; rw [l]; simp [lin]

/-- Byte coefficients from gate coefficients: n on the gate's wire byte, mx on psi^(2^k - 1)(x_u). -/
noncomputable def arr [DecidableEq U] (wb : G → U × Fin 8) (xc : G → U × Fin 8 → L) (ψ : L ≃+* L) (k : ℕ)
    (n : G → ℕ → L) (mx : G → L) : U × Fin 8 → ℕ → L := fun b i =>
  ∑ u, ((if wb u = b then n u i else 0) + if i = 2 ^ k - 1 then mx u * (ψ ^ i) (xc u b) else 0)
variable [DecidableEq U] (wb : G → U × Fin 8) (xc : G → U × Fin 8 → L)
lemma arr_odd (ψ : L ≃+* L) (k n mx) : odd ψ (arr wb xc ψ (k + 1) n mx) =
    arr wb xc (ψ ^ 2) k (odd ψ n) fun u => ψ.symm (mx u) := by
  funext b i
  have : (2 * i + 1 = 2 ^ (k + 1) - 1) ↔ i = 2 ^ k - 1 := by have := Nat.one_le_two_pow (n := k); omega
  simp only [odd, arr, map_sum, map_add, apply_ite ψ.symm, map_zero, symm_pow, this]
lemma arr_step (ψ : L ≃+* L) (k n mx) (δ : L) : evn (arr wb xc ψ (k + 1) n mx) + δ • odd ψ (arr wb xc ψ (k + 1) n mx) =
    arr wb xc (ψ ^ 2) k (evn n + δ • odd ψ n) fun u => δ * ψ.symm (mx u) := by
  rw [arr_odd]
  funext b i
  have : ¬ 2 * i = 2 ^ (k + 1) - 1 := by have := Nat.one_le_two_pow (n := k); omega
  simp only [evn, arr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this, if_false, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  split_ifs <;> ring
lemma lin_arr (y : U × Fin 8 → L) (ψ : L ≃+* L) (k n mx) : lin y ψ k (arr wb xc ψ k n mx) =
    ∑ u, (∑ i ∈ range (2 ^ k), n u i * (ψ ^ i) (y (wb u)) + mx u * (ψ ^ (2 ^ k - 1)) (∑ b, xc u b * y b)) := by
  have h : 2 ^ k - 1 ∈ range (2 ^ k) := mem_range.2 (by have := Nat.one_le_two_pow (n := k); omega)
  simp only [lin, arr, sum_mul]
  rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', h, if_true, map_sum, map_mul, mul_sum, mul_assoc]
  rw [sum_comm]; simp only [sum_ite_eq, mem_univ, if_true]

/-- The update at b = 2^s: of n and mx, and o_s without its pad. -/
def nUp (φ : L ≃+* L) (b : ℕ) (δ : L) (n : G → ℕ → L) (u : G) (i : ℕ) : L :=
  n u i + if (i + b) % (2 * b) = b then δ * (φ ^ b).symm (n u (i + b)) else 0
def mUp (φ : L ≃+* L) (b : ℕ) (δ : L) (mx : G → L) (u : G) : L := δ * (φ ^ b).symm (mx u)
def oOf (φ : L ≃+* L) (b : ℕ) (v x : G → L) (n : G → ℕ → L) (mx : G → L) : L :=
  ∑ u, (∑ i ∈ (range 8).filter (· % (2 * b) = b), (φ ^ b).symm (n u i) * (φ ^ (i - b)) (v u) +
    (φ ^ b).symm (mx u) * (φ ^ (8 - 2 * b)) (x u))
theorem stepDescentWeights (φ : L ≃+* L) (δ : Fin 3 → L) (y : U × Fin 8 → L) (n : G → ℕ → L) (mx : G → L) :
    (∀ b, dC 3 φ δ (arr wb xc φ 3 n mx) b 0 =
      ∑ u, ((if wb u = b then nUp φ 4 (δ 2) (nUp φ 2 (δ 1) (nUp φ 1 (δ 0) n)) u 0 else 0) +
        mUp φ 4 (δ 2) (mUp φ 2 (δ 1) (mUp φ 1 (δ 0) mx)) u * xc u b)) ∧
    dM y 0 3 φ δ (arr wb xc φ 3 n mx) =
      ![oOf φ 1 (fun u => y (wb u)) (fun u => ∑ b, xc u b * y b) n mx,
        oOf φ 2 (fun u => y (wb u)) (fun u => ∑ b, xc u b * y b) (nUp φ 1 (δ 0) n) (mUp φ 1 (δ 0) mx),
        oOf φ 4 (fun u => y (wb u)) (fun u => ∑ b, xc u b * y b) (nUp φ 2 (δ 1) (nUp φ 1 (δ 0) n))
          (mUp φ 2 (δ 1) (mUp φ 1 (δ 0) mx))] := by
  constructor
  · intro b
    simp only [dC, arr_step]
    simp only [arr, nUp, mUp, evn, odd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← pow_mul, pow_one, pow_zero,
      RingAut.one_apply, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub, if_true]
    rfl
  · simp only [dM, arr_step]
    simp only [arr_odd, zero_add, lin_arr]
    have f1 : ∀ f : ℕ → L, ∑ i ∈ (range 8).filter (· % (2 * 1) = 1), f i = f 1 + f 3 + f 5 + f 7 := fun f => by
      simp [sum_filter, sum_range_succ]
    have f2 : ∀ f : ℕ → L, ∑ i ∈ (range 8).filter (· % (2 * 2) = 2), f i = f 2 + f 6 := fun f => by
      simp [sum_filter, sum_range_succ]
    have f4 : ∀ f : ℕ → L, ∑ i ∈ (range 8).filter (· % (2 * 4) = 4), f i = f 4 := fun f => by
      simp [sum_filter, sum_range_succ]
    simp only [oOf, f1, f2, f4]
    simp +decide only [nUp, mUp, evn, odd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← pow_mul, pow_one, pow_zero,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub, Nat.reducePow, if_true, sum_range_succ, range_zero, range_one, mul_zero,
      sum_empty, zero_add, sum_insert, sum_singleton, add_assoc, not_false_eq_true]
    funext i; fin_cases i <;> rfl
end gen
end AesProofSig
#print axioms AesProofSig.stepDescentWeights
#print axioms AesProofSig.Ex0_desc
