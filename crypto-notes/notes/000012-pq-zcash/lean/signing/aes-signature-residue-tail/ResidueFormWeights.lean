import ResidueFormRuns
/-! The weights of the second form's byte format (the verifier's later steps, dv_i, 16 bytes an element). -/
open Finset Polynomial
namespace AesProofSig.WideWeights
open AesBytes
section gen
variable {L U G : Type} [Field L] [Fintype L] [Fintype U] [Fintype G] (du : Fin 16 → L)
/-- From coefficients n(byte, i), i < 2^k, on psi^i(byte) to coefficients on psi^J(word). -/
def Ex (ψ : L ≃+* L) (k : ℕ) : (U × Fin 16 → ℕ → L) →ₗ[L] (U → ℕ → L) where
  toFun n W J := ∑ j, n (W, j) (J % 2 ^ k) * (ψ ^ J) (du j)
  map_add' a b := by funext W J; simp [add_mul, sum_add_distrib]
  map_smul' c a := by funext W J; simp [mul_sum, mul_assoc]
lemma Ex_apply (ψ : L ≃+* L) (k) (n : U × Fin 16 → ℕ → L) (W J) :
    Ex du ψ k n W J = ∑ j, n (W, j) (J % 2 ^ k) * (ψ ^ J) (du j) := rfl
lemma symm_pow (ψ : L ≃+* L) (i) (c x : L) : ψ.symm (c * (ψ ^ (2 * i + 1)) x) = ψ.symm c * ((ψ ^ 2) ^ i) x := by
  rw [map_mul, pow_succ', RingAut.mul_apply, RingEquiv.symm_apply_apply, pow_mul]
lemma Ex_evn (ψ : L ≃+* L) (k) (n : U × Fin 16 → ℕ → L) : evn (Ex du ψ (k + 1) n) = Ex du (ψ ^ 2) k (evn n) := by
  funext W J; simp only [evn, Ex_apply, pow_succ' 2 k, Nat.mul_mod_mul_left, pow_mul]
lemma Ex_odd (ψ : L ≃+* L) (k) (n : U × Fin 16 → ℕ → L) : odd ψ (Ex du ψ (k + 1) n) = Ex du (ψ ^ 2) k (odd ψ n) := by
  funext W J
  have : (2 * J + 1) % 2 ^ (k + 1) = 2 * (J % 2 ^ k) + 1 := by
    rw [pow_succ', Nat.mod_mul, show (2 * J + 1) / 2 = J by omega]; omega
  simp only [odd, Ex_apply, this, map_sum, symm_pow]
def Tr (ψ : L ≃+* L) (r : ℕ) (y : L) : L := ∑ i ∈ range (2 ^ r), (ψ ^ i) y
lemma lin_Ex (v : U → L) (r) : ∀ (k : ℕ) (ψ : L ≃+* L) (n : U × Fin 16 → ℕ → L),
    lin v ψ (r + k) (Ex du ψ k n) = lin (fun b => Tr (ψ ^ 2 ^ k) r (du b.2 * v b.1)) ψ k n
  | 0, ψ, n => by
    simp only [lin, Ex_apply, Tr, Fintype.sum_prod_type, pow_zero, Nat.mod_one, pow_one, add_zero, range_one,
      sum_singleton, RingAut.one_apply, sum_mul, mul_sum, map_mul, mul_assoc]
    exact sum_congr rfl fun _ _ => sum_comm
  | k + 1, ψ, n => by
    rw [← add_assoc, lin_split, lin_split, Ex_evn, Ex_odd, lin_Ex v r k, lin_Ex v r k, ← pow_mul, ← pow_succ']
/-- The descent may be run on bytes. -/
lemma Ex_desc (v : U → L) (r) : ∀ (k : ℕ) (ψ : L ≃+* L) δ (n : U × Fin 16 → ℕ → L),
    dC k ψ δ (Ex du ψ k n) = Ex du (ψ ^ 2 ^ k) 0 (dC k ψ δ n) ∧
    dM v r k ψ δ (Ex du ψ k n) = dM (fun b => Tr (ψ ^ 2 ^ k) r (du b.2 * v b.1)) 0 k ψ δ n
  | 0, _, _, _ => by simp [dC, dM]
  | k + 1, ψ, δ, n => by
    obtain ⟨a, b⟩ := Ex_desc v r k (ψ ^ 2) (Fin.tail δ) (evn n + δ 0 • odd ψ n)
    simp only [dC, dM, Ex_evn, Ex_odd, ← map_smul, ← map_add, a, b, lin_Ex, ← pow_mul, ← pow_succ', zero_add, and_self]
/-- The gamma update: ga += de rt(ga), o = sum rt(ga) Tr_(s+1)(du t). -/
def gaC : (n : ℕ) → (L ≃+* L) → (Fin n → L) → (U × Fin 16 → L) → U × Fin 16 → L
  | 0, _, _, ga => ga
  | n + 1, ψ, δ, ga => gaC n (ψ ^ 2) (Fin.tail δ) fun b => ga b + δ 0 * ψ.symm (ga b)
def gaM (v : U → L) : (n : ℕ) → (L ≃+* L) → (Fin n → L) → (U × Fin 16 → L) → Fin n → L
  | 0, _, _, _ => default
  | n + 1, ψ, δ, ga => Fin.cons (∑ b, ψ.symm (ga b) * Tr (ψ ^ 2) n (du b.2 * v b.1))
      (gaM v n (ψ ^ 2) (Fin.tail δ) fun b => ga b + δ 0 * ψ.symm (ga b))
lemma Ex0_desc (v : U → L) : ∀ (k : ℕ) (ψ : L ≃+* L) δ (n : U × Fin 16 → ℕ → L),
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
noncomputable def arr [DecidableEq U] (wb : G → U × Fin 16) (xc : G → U × Fin 16 → L) (ψ : L ≃+* L) (k : ℕ)
    (n : G → ℕ → L) (mx : G → L) : U × Fin 16 → ℕ → L := fun b i =>
  ∑ u, ((if wb u = b then n u i else 0) + if i = 2 ^ k - 1 then mx u * (ψ ^ i) (xc u b) else 0)
variable [DecidableEq U] (wb : G → U × Fin 16) (xc : G → U × Fin 16 → L)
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
lemma lin_arr (y : U × Fin 16 → L) (ψ : L ≃+* L) (k n mx) : lin y ψ k (arr wb xc ψ k n mx) =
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
theorem stepDescentWeights (φ : L ≃+* L) (δ : Fin 3 → L) (y : U × Fin 16 → L) (n : G → ℕ → L) (mx : G → L) :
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

attribute [local irreducible] eL linInv wL frob unpack wd
noncomputable def dvL (j : Fin 16) : LL := if h : j.1 < 8 then duL ⟨j, h⟩ * (1 + AdjoinRoot.root fL) else duL ⟨j - 8, by omega⟩
lemma un_pk (b) : un16 (pk16 b) = b := by unfold un16; exact (LinearEquiv.ofBijective _ pk16_bij).symm_apply_apply b
attribute [local irreducible] un16
lemma Tr_byte (t : LL) (j) : Tr (frob ^ 2 ^ 3) 4 (dvL j * t) = eL (un16 t j) := by
  obtain ⟨b, rfl⟩ := pk16_bij.2 t
  have k : ∀ a : K, algebraMap K LL a ^ 2 ^ 64 = algebraMap K LL a := fun a => by rw [← map_pow, ← card_K, FiniteField.pow_card]
  have s : ∀ y, Tr (frob ^ 2 ^ 3) 4 y = AesProofSig.Tr (frob ^ 2 ^ 3) 3 (y + y ^ 2 ^ 64) := fun y => by
    rw [Tr, AesProofSig.Tr, show 2 ^ 4 = 2 ^ 3 + 2 ^ 3 from rfl, sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_add, add_comm (2 ^ 3) i, pow_add, RingAut.mul_apply, ← pow_mul frob _ (2 ^ 3), frob_pow (2 ^ 3 * 2 ^ 3)]; rfl
  have t2 : (2 : LL) = 0 := CharTwo.two_eq_zero
  rw [s, un_pk, show pk16 b = pack16 (ext b) from rfl, pack16, dvL]
  generalize hA : (pack fun j => ext b j) = A
  generalize hB : (pack fun j => ext b (8 + j)) = B'
  split_ifs with h
  · rw [show b j = unpack A ⟨j, h⟩ by rw [← hA, up]; simp [ext], ← AesProofSig.Tr_byte]; refine congrArg (AesProofSig.Tr _ _) ?_
    simp only [mul_pow, add_pow_char_pow, duL, k, Z64, one_pow]
    generalize AdjoinRoot.root fL = Z
    linear_combination (algebraMap K LL (wd (duN ⟨j, h⟩)) * (algebraMap K LL A * (1 + Z) + algebraMap K LL B' * (1 + Z) ^ 2 )) * t2
  · rw [show b j = unpack B' ⟨j - 8, by omega⟩ by rw [← hB, up]; simp [ext, show 8 + (j.1 - 8) = j by omega], ← AesProofSig.Tr_byte]; refine congrArg (AesProofSig.Tr _ _) ?_
    simp only [mul_pow, add_pow_char_pow, duL, k, Z64]
    generalize AdjoinRoot.root fL = Z
    linear_combination (algebraMap K LL (wd (duN ⟨j - 8, by omega⟩)) * (algebraMap K LL A + algebraMap K LL B' * Z)) * t2
section forms
variable {U : Type} [Fintype U] [DecidableEq U]
/-- A form that is linear in the bytes, with coefficients c. -/
noncomputable def fL' (c : U × Fin 16 → LL) : Form LL U := (Ex dvL (frob ^ 2 ^ 3) 0 fun b _ => c b, 0)
noncomputable def fB (w : U × Fin 16) : Form LL U := (Ex dvL frob 3 fun b i => if w = b then nB i else 0, 0)
noncomputable def fC (w : U × Fin 16) (x : U × Fin 16 → B) : Form LL U :=
  (Ex dvL frob 3 fun b i => (if w = b then nC i else 0) + if i = 7 then (frob ^ i) (eL (x b)) else 0, 0)
variable (t : U → LL)
theorem ev_fL (c) : evF t (frob ^ 2 ^ 3) 4 (fL' c) = ∑ b, c b * eL (un16 (t b.1) b.2) := by
  have := lin_Ex dvL t 4 0 (frob ^ 2 ^ 3) fun b _ => c b
  refine (add_zero _).trans (this.trans ?_)
  simp only [pow_zero, pow_one, Tr_byte, lin, range_one, sum_singleton, RingAut.one_apply]
lemma ev_arr (w : U × Fin 16) (x : U × Fin 16 → B) (n : ℕ → LL) (mx : LL) : lin t frob 7
    (Ex dvL frob 3 (arr (fun _ : Unit => w) (fun _ b => eL (x b)) frob 3 (fun _ => n) fun _ => mx)) =
    ∑ i : Fin 8, n i * eL (un16 (t w.1) w.2) ^ 2 ^ i.1 + mx * eL ((∑ b, x b * un16 (t b.1) b.2) ^ 128) := by
  rw [lin_Ex dvL _ 4 3, lin_arr, Fintype.sum_unique, Finset.sum_range]
  simp only [Tr_byte, frob_pow, map_pow eL, map_sum eL, map_mul eL, show 2 ^ (2 ^ 3 - 1) = 128 from rfl]
  rfl
theorem ev_fB (w) : evF t frob 7 (fB w) =
    eL (linInv (un16 (t w.1) w.2) ^ 128) + wL * eL (linInv (un16 (t w.1) w.2) ^ 2) := by
  have h := ev_arr t w 0 nB 0
  have f := fmt_n 1 0 (un16 (t w.1) w.2)
  simp only [one_mul, zero_mul, add_zero] at f h
  rw [f]
  have e : arr (fun _ : Unit => w) (fun _ b => eL ((0 : U × Fin 16 → B) b)) frob 3 (fun _ => nB) (fun _ => 0) =
      fun b i => if w = b then nB i else 0 := by funext b i; simp [arr]
  rw [e] at h
  refine (add_zero _).trans (h.trans ?_)
  simp only [nB, Fin.ofNat_val_eq_self]
theorem ev_fC (w x) : evF t frob 7 (fC w x) =
    eL ((∑ b, x b * un16 (t b.1) b.2) ^ 128) + wL * eL (linInv (un16 (t w.1) w.2)) := by
  have h := ev_arr t w x nC 1
  have f := fmt_n 0 1 (un16 (t w.1) w.2)
  simp only [one_mul, zero_mul, zero_add] at f h
  rw [f, add_comm]
  have e : arr (fun _ : Unit => w) (fun _ b => eL (x b)) frob 3 (fun _ => nC) (fun _ => 1) =
      fun b i => (if w = b then nC i else 0) + if i = 7 then (frob ^ i) (eL (x b)) else 0 := by
    funext b i; simp only [arr, Fintype.sum_unique, one_mul, show 2 ^ 3 - 1 = 7 from rfl]
  rw [e] at h
  refine (add_zero _).trans (h.trans ?_)
  simp only [nC, Fin.ofNat_val_eq_self]
lemma Ex_supp {Wc : Set U} (ψ k) (n : U × Fin 16 → ℕ → LL) (h : ∀ b, b.1 ∉ Wc → ∀ i, n b i = 0) : Ex dvL ψ k n ∈ supp Wc :=
  fun u hu => _root_.funext fun J => (Ex_apply dvL ψ k n u J).trans <| sum_eq_zero fun j _ => by rw [h (u, j) hu, zero_mul]
end forms

variable {S P ι X Y Rw Ks α G : Type} [Field S] [Fintype S] [Algebra S LL] [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Rw] [DecidableEq Rw] [Fintype Ks] [DecidableEq Ks] [Fintype α] [DecidableEq α] {a m q l : ℕ}
/-- The forms of the byte format on any public data. -/
noncomputable def fm (p : PubR S LL P ι X Y Rw Ks α a m q) (lv : Cube a × Cube m × ι → LL) (wb : Cube a × Cube m × ι → (Rw × α ⊕ Y) × Fin 16)
    (xc : Cube a × Cube m × ι → (Rw × α ⊕ Y) × Fin 16 → B) (cc : X → (Rw × α ⊕ Y) × Fin 16 → LL) : PubR S LL P ι X Y Rw Ks α a m q :=
  {p with
    φ := frob, n1 := 2, n2 := 4, A := fun t b h => lv (t, b, h) • fL' fun β => eL (xc (t, b, h) β)
    B := fun t b h => lv (t, b, h) • fB (wb (t, b, h)), C := fun t b h => lv (t, b, h) • fC (wb (t, b, h)) (xc (t, b, h))
    Lin := fun x => fL' (cc x)}
open PubR in
/-- The byte format's weights give the o_s and weights of the hiding theorem for the second form. -/
theorem weightsShown (p : PubR S LL P ι X Y Rw Ks α a m q) (lv wb xc cc) (k : CoinsR LL P X G a m 2 4 l) (kp) (ka : Cube a → _) (k1 : Fin 3 → _) (k2 : Fin 4 → _)
    (hkp : pad0 kp = ((fm p lv wb xc cc).pw k).1) (hka : ∀ i, pad0 (ka i) = (p.pa i).1)
    (hPi : p.Pi.1 = ∑ s, padAt frob s.1 (k1 s) + ∑ s, padAt frob (s.1 + 3) (k2 s)) (ε : Cube a → LL) (v : Rw × α ⊕ Y → LL) :
    let pb := fm p lv wb xc cc
    let ce := fun t => k.χ * eqv k.τ.2 t
    let lam := fun u : Cube a × Cube m × ι => lv u * ((Lagrange.basis univ p.hp u.2.2).eval k.r * eqv k.c u.2.1)
    let n0 := fun u i => lam u * (ε u.1 * nB i + ce u.1 * nC i)
    let m0 := fun u => lam u * ce u.1
    let n1 := nUp frob 1 (k.δ1 0) n0
    let m1 := mUp frob 1 (k.δ1 0) m0
    let n2 := nUp frob 2 (k.δ1 1) n1
    let m2 := mUp frob 2 (k.δ1 1) m1
    let ga := fun β => ∑ u, ((if wb u = β then nUp frob 4 (k.δ1 2) n2 u 0 else 0) +
      (k.θ (.inl u.1) * ce u.1 * lam u + mUp frob 4 (k.δ1 2) m2 u) * eL (xc u β)) + ∑ x, k.θ (.inr x) * cc x β
    let vb := fun u => eL (un16 (v (wb u).1) (wb u).2)
    let xb := fun u => eL (∑ β, xc u β * un16 (v β.1) β.2)
    (pb.f0 k ε).2 = k.χ * (pb.pw k).2 + p.Pi.2 ∧ (∀ t, (pb.Gf k t).2 = (p.pa t).2) ∧
    dM v 4 3 frob k.δ1 (pb.f0 k ε).1 = ![oOf frob 1 vb xb n0 m0, oOf frob 2 vb xb n1 m1, oOf frob 4 vb xb n2 m2] +
      (fun s => ∑ u, k1 s u * v u) ∧
    dM v 0 4 (frob ^ 2 ^ 3) k.δ2 (pb.f1 k ε) = gaM dvL v 4 (frob ^ 2 ^ 3) k.δ2 ga + (fun s => ∑ u, k2 s u * v u) ∧
    ∀ u, pb.wt k ε u = ∑ i, gaC 4 (frob ^ 2 ^ 3) k.δ2 ga (u, i) * dvL i +
      (k.χ • kp + ∑ s, k.δ1 s • k1 s + ∑ t, k.θ (.inl t) • ka t + ∑ s, k.δ2 s • k2 s) u := by
  intro pb ce lam n0 m0 n1 m1 n2 m2 ga vb xb
  have w0 : ∑ i, ε i • (pb.fd k (pb.B i)).1 - k.χ • ∑ i, eqv k.τ.2 i • (pb.fd k (pb.C i)).1 =
      Ex dvL frob 3 (arr wb (fun u β => eL (xc u β)) frob 3 n0 m0) := by
    simp only [pb, fm, fd, atr, fB, fC, Prod.fst_sum, Prod.smul_fst, ← map_smul, ← map_sum, ← map_sub]
    congr 1
    funext β i
    simp only [arr, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, mul_sum,
      ← sum_sub_distrib, n0, m0, lam, ce, show 2 ^ 3 - 1 = 7 from rfl, CharTwo.sub_eq_add, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring
  have e0 : (pb.f0 k ε).1 = Ex dvL frob 3 (arr wb (fun u β => eL (xc u β)) frob 3 n0 m0) + pad0 (k.χ • kp) + ∑ s, padAt frob s.1 (k1 s) +
      ∑ s, padAt frob (s.1 + 3) (k2 s) := by
    rw [← w0, map_smul, hkp, add_assoc, ← hPi]
    simp only [f0, Prod.fst_add, Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, smul_sub]
    rw [show pb.Pi = p.Pi from rfl]; abel
  have y : (fun b : (Rw × α ⊕ Y) × Fin 16 => Tr (frob ^ 2 ^ 3) 4 (dvL b.2 * v b.1)) = fun b => eL (un16 (v b.1) b.2) := funext fun b => Tr_byte _ _
  obtain ⟨s1, s2⟩ := stepDescentWeights wb (fun u β => eL (xc u β)) frob k.δ1 (fun b => eL (un16 (v b.1) b.2)) n0 m0
  obtain ⟨N, w1, hN⟩ : ∃ N, dC 3 frob k.δ1 (Ex dvL frob 3 (arr wb (fun u β => eL (xc u β)) frob 3 n0 m0)) +
      (∑ i, k.θ (.inl i) • (k.χ * eqv k.τ.2 i) • (pb.fd k (pb.A i)).1 + ∑ x, k.θ (.inr x) • (pb.Lin x).1) = Ex dvL (frob ^ 2 ^ 3) 0 N ∧ (fun b => N b 0) = ga := by
    refine ⟨?_, ?_, ?_⟩
    swap
    · simp only [(Ex_desc dvL v 4 3 frob k.δ1 _).1, pb, fm, fd, atr, fL', Prod.fst_sum, Prod.smul_fst, ← map_smul, ← map_sum, ← map_add]
      rfl
    · funext β
      simp only [Pi.add_apply, s1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ga, ← add_assoc]
      congr 1
      simp only [Fintype.sum_prod_type, mul_sum, ← sum_add_distrib, lam, ce]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e1 : pb.f1 k ε = Ex dvL (frob ^ 2 ^ 3) 0 N + pad0 (k.χ • kp + ∑ s, k.δ1 s • k1 s + ∑ i, k.θ (.inl i) • ka i) +
      ∑ s, padAt (frob ^ 2 ^ 3) s.1 (k2 s) + ∑ s : Fin 0, padAt (frob ^ 2 ^ 3) (s.1 + 4) 0 := by
    show dC 3 frob k.δ1 (pb.f0 k ε).1 + _ = _
    rw [← w1, e0, (desc_pads 0 0 _ _ _ _ _ _ _ _).2]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Gf, Prod.fst_add, Prod.smul_fst, map_add, map_smul, map_sum,
      hka, smul_add, sum_add_distrib, Finset.univ_eq_empty, sum_empty, show pb.pa = p.pa from rfl]
    abel
  refine ⟨?_, fun t => ?_, ?_, ?_, fun u => ?_⟩
  · simp [f0, fd, atr, pb, fm, fB, fC, Prod.snd_sum]
  · simp [Gf, fd, atr, pb, fm, fL', Prod.snd_sum]
  · rw [e0, (desc_pads _ _ _ _ _ _ _ _ _ _).1, (Ex_desc dvL v 4 3 frob k.δ1 _).2, y, s2]
    simp only [xb, map_sum, map_mul]; rfl
  · rw [e1, (desc_pads _ _ _ (fun _ => 0) _ _ _ _ _ _).1, (Ex0_desc dvL v 4 _ _ _).2, hN]
  · show dC 4 ((frob ^ 2 ^ 2) ^ 2) k.δ2 (pb.f1 k ε) u 0 = _
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from rfl, e1, (desc_pads v 0 _ (fun _ => 0) _ _ _ _ _ _).2]
    simp only [Pi.add_apply, (Ex0_desc dvL v 4 _ _ _).1, hN, Finset.univ_eq_empty, sum_empty, Pi.zero_apply, add_zero]
    congr 1

variable (cell : ℕ → Rw × α)
def wbShown (u : ℕ) : (Rw × α ⊕ Fin 3) × Fin 16 := (.inl (cell (u / 16)), ⟨u % 16, by omega⟩)
def WcShown : Set (Rw × α ⊕ Fin 3) := {u | ∀ c, u = .inl c → c ∈ Set.range cell}
noncomputable def q2 (pv : Fin 3 → LL) (i : ℕ) : B := un16 (pv ⟨i / 16 % 2, by omega⟩) ⟨i % 16, by omega⟩
def Evs (c : (Rw × α ⊕ Fin 3) × Fin 16 → B) (f : (ℕ → B) → (ℕ → B) → B) : Prop := (∀ b, b.1 ∉ WcShown cell → c b = 0) ∧
  ∀ t (pv : Fin 3 → LL), pv 2 = 1 → ∑ b, c b * un16 (Sum.elim t pv b.1) b.2 = f (q2 pv) (wire16 cell t)
def LinBytes (f : (ℕ → B) → (ℕ → B) → B) : Prop := ∃ c, Evs cell c f
variable {cell}
lemma LinBytes.add {f g} (hf : LinBytes cell f) (hg : LinBytes cell g) : LinBytes cell fun q v => f q v + g q v :=
  let ⟨a, sa, ha⟩ := hf; let ⟨b, sb, hb⟩ := hg
  ⟨a + b, fun x h => by simp [sa x h, sb x h], fun t p h => by simp only [Pi.add_apply, add_mul, sum_add_distrib, ha t p h, hb t p h]⟩
lemma LinBytes.mul (c) {f} (hf : LinBytes cell f) : LinBytes cell fun q v => c * f q v :=
  let ⟨a, sa, ha⟩ := hf
  ⟨fun b => c * a b, fun x h => by simp [sa x h], fun t p h => by simp only [mul_assoc, ← mul_sum, ha t p h]⟩
lemma LinBytes.one (b0 : (Rw × α ⊕ Fin 3) × Fin 16) (h0 : b0.1 ∈ WcShown cell) (c : B) {f : (ℕ → B) → (ℕ → B) → B}
    (h : ∀ t (pv : Fin 3 → LL), pv 2 = 1 → c * un16 (Sum.elim t pv b0.1) b0.2 = f (q2 pv) (wire16 cell t)) :
    LinBytes cell f := ⟨fun b => if b = b0 then c else 0, fun x hx => if_neg fun e : x = b0 => hx (e ▸ h0), fun t p ht => by
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, h t p ht]⟩
lemma wb_ok (u) : (wbShown cell u).1 ∈ WcShown cell := fun _ h => ⟨_, Sum.inl.inj h⟩
lemma LinBytes.wire (u) : LinBytes cell fun _ v => v u := .one (wbShown cell u) (wb_ok u) 1 fun _ _ _ => one_mul _
lemma LinBytes.pub (i) : LinBytes cell fun q _ => q i := .one (.inr ⟨i / 16 % 2, by omega⟩, ⟨i % 16, by omega⟩) (fun _ h => nomatch h) 1 fun _ _ _ => one_mul _
lemma LinBytes.const (c) : LinBytes cell fun _ _ => c := .one (.inr 2, 0) (fun _ h => nomatch h) c fun t p ht => by
  have : pk16 (Pi.single 0 1) = 1 := by
    rw [show pk16 _ = pack16 (ext _) from rfl, pack16_eq]; simp [ext, Fin.sum_univ_succ, Pi.single_apply]
  rw [Sum.elim_inr, ht, ← this, un_pk]; simp
lemma LinBytes.ite (p : Prop) [Decidable p] {f g} (hf : LinBytes cell f) (hg : LinBytes cell g) : LinBytes cell fun q v => if p then f q v else g q v := by
  split_ifs <;> assumption
lemma l_so (u) : LinBytes cell fun _ v => so v u := (LinBytes.wire u).add (.const _)
lemma l_Tk (r j) : LinBytes cell fun _ v => Tk v r j := (l_so _).add (.const _)
lemma l_rkO : ∀ k i, LinBytes cell fun _ v => rkO v k i
  | 0, _ => .wire _
  | k + 1, _ => ((((l_Tk _ _).add (l_rkO k _)).add (.ite _ (l_rkO k _) (.const _))).add
      (.ite _ (l_rkO k _) (.const _))).add (.ite _ (l_rkO k _) (.const _))
lemma l_rkE : ∀ k i, LinBytes cell fun q v => rkE q v k i
  | 0, _ => (LinBytes.pub _).add (l_so _)
  | k + 1, _ => (l_rkE k _).add (.ite _ (l_Tk _ _) (l_rkE k _))
lemma l_rk (r i) : LinBytes cell fun q v => rk q v r i := by
  unfold rk; split_ifs; exacts [l_rkE _ _, l_rkO _ _]
lemma l_xs (b r i) : LinBytes cell fun q v => xs q v b r i :=
  .ite _ ((LinBytes.const _).add (l_rk _ _)) ((((((l_so _).mul _).add ((l_so _).mul _)).add (l_so _)).add
    (l_so _)).add (l_rk _ _))
lemma l_xin (u) : LinBytes cell fun q v => xin q v u :=
  .ite _ (l_xs _ _ _) (.ite _ (l_xs _ _ _) (.ite _ (l_rk _ _) (.ite _ (l_xs _ _ _) (.ite _ (l_xs _ _ _) (.const _)))))
lemma l_fcl (i) : LinBytes cell fun q v => fcl q v i := (((LinBytes.wire _).add (.wire _)).add (.pub _)).add (.pub _)

attribute [local irreducible] evF xin fcl in
/-- For ALL input coefficients that evaluate to the circuit's forms (they exist: l_xin, l_fcl; fixed before the key), the byte format's forms meet CompR and read wire and public cells only. -/
theorem compAllInputs (xc fc : ℕ → _) (hx : ∀ u, Evs cell (xc u) fun q v => xin q v u) (hf : ∀ i, Evs cell (fc i) fun q v => fcl q v i)
    (p : PubR S LL P (Fin 4) Unit (Fin 3) Rw Ks α 2 5 3) (h1 : p.pubv 2 = 1) :
    let pb := fm p lvS (fun u => wbShown cell (ixS u)) (fun u => xc (ixS u)) fun _ β => pack16 fun i => fc i β
    CompR pb cell (fun t b h => ixS (t, b, h)) (q2 p.pubv) ∧ ∀ i b h, (pb.A i b h).1 ∈ supp (WcShown cell) ∧ (pb.B i b h).1 ∈ supp (WcShown cell) ∧
      (pb.C i b h).1 ∈ supp (WcShown cell) ∧ (pb.Lin ()).1 ∈ supp (WcShown cell) := by
  intro pb
  have nw : ∀ u (b : (Rw × α ⊕ Fin 3) × Fin 16), b.1 ∉ WcShown cell → ¬ wbShown cell u = b := fun u b h e => h (e ▸ wb_ok _)
  have ew : ∀ t, pb.ew t = evF (Sum.elim t p.pubv) (frob ^ 2 ^ 3) 4 := fun t => by
    rw [show frob ^ 2 ^ 3 = (frob ^ 2 ^ 2) ^ 2 by rw [← pow_mul]; rfl]; rfl
  have ev : ∀ t, pb.ev t = evF (Sum.elim t p.pubv) frob 7 := fun t => rfl
  refine ⟨⟨fun u hu => ⟨fun i => (u / 128).testBit i, fun i => (u / 4).testBit i, ⟨u % 4, by omega⟩, ix_onto u hu⟩,
    fun i b h t => ?_, fun i b h t => ?_, fun i b h t => ?_, fun t => ?_⟩, fun i b h =>
    ⟨Submodule.smul_mem _ _ (Ex_supp _ _ _ fun β hβ _ => by simp only [(hx _).1 β hβ, map_zero]),
    Submodule.smul_mem _ _ (Ex_supp _ _ _ fun β hβ _ => if_neg (nw _ β hβ)),
    Submodule.smul_mem _ _ (Ex_supp _ _ _ fun β hβ _ => by simp only [if_neg (nw _ β hβ), (hx _).1 β hβ, map_zero, ite_self, add_zero]),
    Ex_supp _ _ _ fun β hβ _ => (pack16_zero _).2 fun i _ => (hf i).1 β hβ⟩⟩
  · rw [ew]; simp only [pb, fm, map_smul, ev_fL, ← map_mul eL, ← map_sum eL, (hx _).2 t _ h1]; simp only [lvS, ite_smul, one_smul, zero_smul]
  · rw [ev]; simp only [pb, fm, map_smul, ev_fB]; simp only [lvS, ite_smul, one_smul, zero_smul]; rfl
  · rw [ev]; simp only [pb, fm, map_smul, ev_fC, (hx _).2 t _ h1]; simp only [lvS, ite_smul, one_smul, zero_smul]; rfl
  · rw [ew]; simp only [pb, fm, ev_fL, pack16_eq, ← fun i => (hf i).2 t _ h1, map_sum eL, map_mul eL, add_mul, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
    exact congrArg₂ _ sum_comm sum_comm
end AesProofSig.WideWeights
#print axioms AesProofSig.WideWeights.weightsShown
#print axioms AesProofSig.WideWeights.compAllInputs
#print axioms AesProofSig.WideWeights.l_xin
