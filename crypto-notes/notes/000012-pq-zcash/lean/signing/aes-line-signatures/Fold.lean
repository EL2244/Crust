import AesEmInstance
/-! The folded verifier: Lemma 4, and rounds 4 and 5 of Lemma 5. -/
open Finset Polynomial
namespace AesLineSignature
open Line Line.Par
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [Algebra B E] [CharP E 2] [Finite E] (be : Fin 16 → E)
local notation "ι" => algebraMap B E

/-- the inverse of the 2^i-th power -/
noncomputable def rt (i : ℕ) : E → E := Function.invFun (· ^ 2 ^ i)
lemma rt_pow (i) (a : E) : rt i a ^ 2 ^ i = a :=
  Function.rightInverse_invFun (Finite.injective_iff_surjective.1 (frob_inj i)) a

section forms
variable {M : Type} [AddCommGroup M] [Module E M]
/-- the forms I_i, J_i and L_i, on vectors of field elements or of polynomials -/
noncomputable def fI (i : Fin 5) (y : Fin 16 → M) : M := ∑ j, rt i (be j * ι (Nc i)) • y j
noncomputable def fJ (i : Fin 5) (y : Fin 16 → M) : M := fI be i fun p => ∑ d, ι (IM d) • y (rot p d)
noncomputable def fL (i : Fin 5) (y : Fin 16 → M) : M := ∑ j, rt i (be j * ι (Mc i)) • y (SR j)
end forms

variable (kap : Fin 10 → E) (ψ Δ : E) (q : I → E) (u : Fin 4 → E)
def sR (r : Fin 10) (j : Fin 16) : E := q (false, r, j)
def tR (r : Fin 10) (j : Fin 16) : E := q (true, r, j)
def ψi (i : Fin 5) : E := ψ ^ 2 ^ (4 - i.1)
local notation "α" => ψ ^ 2 ^ 4
noncomputable def O (i : Fin 5) : E :=
  ∑ r with r ≠ 0, ψi ψ i ^ r.1 * fJ be i (sR q r) + ψi ψ i ^ 10 * fI be i (sR q 0) +
    ∑ r, ψi ψ i ^ (r.1 + 1) * fL be i (tR q r)
noncomputable def O' : E :=
  ∑ r : Fin 10, α ^ (10 + r.1) * ∑ j, be j * (sR q r j * tR q r j) + Δ / α * O be ψ q 0
/-- Z' from claimed values o' and o = (o_1, .., o_4) -/
def Z' (o' : E) (o : Fin 4 → E) : E :=
  Δ ^ 16 * ∑ r : Fin 10, α ^ r.1 * (kap r + α ^ 10 * ∑ j, be j) + Δ ^ 14 * o' +
    ∑ i : Fin 4, Δ ^ (16 - 2 ^ (i.1 + 1)) * (o i ^ 2 ^ (i.1 + 1) / α) +
    ∑ m : Fin 4, u m ^ 2 ^ m.1 * Δ ^ (16 - 2 ^ (m.1 + 1))

lemma O_pow (i : Fin 5) : O be ψ q i ^ 2 ^ i.1 = α * ∑ r : Fin 10, α ^ r.1 *
    ∑ p, be p * (ι (Nc i) * qa r p q ^ 2 ^ i.1 + ι (Mc i) * q (true, r, SR p) ^ 2 ^ i.1) := by
  have e : O be ψ q i = ∑ r : Fin 10, ψi ψ i ^ (r.1 + 1) * (fI be i (fun p => qa r p q) + fL be i (tR q r)) := by
    have a : ∀ r : Fin 10, fI be i (fun p => qa r p q) =
        if r = 9 then fI be i (sR q 0) else fJ be i (sR q (r + 1)) := fun r => by
      split_ifs with h <;> simp [qa, h, fJ, sR, Algebra.smul_def]; rfl
    simp only [O, a, mul_add, sum_add_distrib, add_left_inj, sum_filter]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    ring
  have p : ψi ψ i ^ 2 ^ i.1 = α := by rw [ψi, ← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [e, sum_pow_char_pow, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_pow, pow_right_comm, p, add_pow_char_pow, fI, fL, sum_pow_char_pow, sum_pow_char_pow, ← sum_add_distrib,
    pow_succ', mul_assoc]
  simp only [smul_eq_mul, mul_pow, rt_pow, tR, mul_add, mul_assoc]

variable {L : Type} [AddCommGroup L] (hbe : LinearIndependent B be)
  (G' : L → (E × E →+ L)) (hG' : ∀ w ≠ 0, ∀ γ γ', G' γ w = 0 → G' γ' w = 0 → γ = γ')
/-- **Lemma 4(a)** -/
theorem Z_fold (hψ : ψ ≠ 0) :
    Z (rel be hbe G' hG' kap) α q u Δ = Z' be kap ψ Δ u (O' be ψ Δ q) fun i => O be ψ q i.succ := by
  have hα : α ≠ 0 := pow_ne_zero _ hψ
  have h : ∀ i : Fin 5, O be ψ q i ^ 2 ^ i.1 / α = _ := fun i => by
    rw [O_pow, mul_div_cancel_left₀ _ hα]
  have h0 : Δ / α * O be ψ q 0 = Δ * (O be ψ q 0 ^ 2 ^ (0 : Fin 5).1 / α) := by simp; ring
  have hs : ∀ i : Fin 4, O be ψ q i.succ ^ 2 ^ (i.1 + 1) / α = _ := fun i => h i.succ
  simp only [Z', O', h0, h, hs]
  have m : ∀ m : Fin 4, 2 ^ m.1 + 2 ^ m.1 = 2 ^ (m.1 + 1) := by decide
  simp only [Z, rel, par, Fintype.sum_prod_type, Fintype.sum_bool, zz, if_true, Bool.false_eq_true, if_false, m,
    add_left_inj, sR, tR]
  simp only [Fin.sum_univ_succ (n := 4), Fin.sum_univ_four, mul_add (Δ ^ 14), mul_sum (univ : Finset (Fin 10)),
    ← sum_add_distrib (s := (univ : Finset (Fin 10)))]
  refine sum_congr rfl fun r _ => ?_
  have : ∑ j, be j * (q (false, r, j) * q (true, r, j) + Δ ^ 2) =
      ∑ j, be j * (q (false, r, j) * q (true, r, j)) + (∑ j, be j) * Δ ^ 2 := by
    simp only [mul_add, sum_add_distrib, sum_mul]
  rw [this]
  simp only [Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl]
  ring

/-- the byte k as a point of E -/
def nd (k : ℕ) : E := ι (β k)
lemma nd_inj {n : ℕ} (h : n ≤ 256) : Set.InjOn (nd (E := E)) (range n) := fun a ha b hb e => by
  have := congrArg Fin.val ((ι).injective e)
  simp only [β, coe_range, Set.mem_Iio] at *
  omega
/-- the Lagrange basis on the bytes 0, .., 9 -/
noncomputable def lam (r : Fin 10) : E[X] := Lagrange.basis (range 10) nd r.1
lemma lam_eval (r k : Fin 10) : (lam r : E[X]).eval (nd k) = if r = k then 1 else 0 := by
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self (nd_inj (by omega)) (mem_range.2 r.2)
  · exact Lagrange.eval_basis_of_ne (fun e => h (Fin.ext e)) (mem_range.2 k.2)
lemma lam_deg (r : Fin 10) : (lam r : E[X]).natDegree ≤ 9 :=
  (Lagrange.natDegree_basis (nd_inj (by omega)) (mem_range.2 r.2)).le
noncomputable def itp (y : Fin 10 → E) : E[X] := ∑ r, y r • lam r
lemma itp_eval (y : Fin 10 → E) (k : Fin 10) : (itp y).eval (nd k) = y k := by
  simp [itp, eval_finset_sum, lam_eval]
lemma comb_deg {J : Type} [Fintype J] (c : J → E) (p : J → E[X]) (h : ∀ j, (p j).natDegree ≤ 9) :
    (∑ j, c j • p j).natDegree ≤ 9 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans (h j)
lemma itp_deg (y : Fin 10 → E) : (itp y).natDegree ≤ 9 := comb_deg _ _ lam_deg

noncomputable def bS (j : Fin 16) : E[X] := itp fun r => sR q r j
noncomputable def bT (j : Fin 16) : E[X] := itp fun r => tR q r j
noncomputable def bΛ (i : Fin 5) : E[X] := itp fun r => (ψi ψ i / α) ^ r.1
noncomputable def Hi (i : Fin 5) : E[X] :=
  (bΛ ψ i + lam 0) * fJ be i (bS q) + ψi ψ i ^ 10 • (lam 0 * fI be i (bS q)) + ψi ψ i • (bΛ ψ i * fL be i (bT q))
/-- the polynomial H*_χ -/
noncomputable def Hs (χ : E) : E[X] :=
  α ^ 10 • ∑ j, be j • (bS q j * bT q j) + (Δ / α) • Hi be ψ q 0 + ∑ i : Fin 4, χ ^ (i.1 + 1) • Hi be ψ q i.succ

/-- **Lemma 4(b)**, the degree -/
theorem Hs_deg (χ : E) : (Hs be ψ Δ q χ).natDegree ≤ 18 := by
  have mu : ∀ {a b : E[X]}, a.natDegree ≤ 9 → b.natDegree ≤ 9 → (a * b).natDegree ≤ 18 :=
    fun h h' => natDegree_mul_le.trans (by omega)
  have sm : ∀ (c : E) {a : E[X]}, a.natDegree ≤ 18 → (c • a).natDegree ≤ 18 :=
    fun c _ h => (natDegree_smul_le _ _).trans h
  have ad : ∀ {n} {a b : E[X]}, a.natDegree ≤ n → b.natDegree ≤ n → (a + b).natDegree ≤ n :=
    fun h h' => natDegree_add_le_of_degree_le h h'
  have s : ∀ j, (bS q j).natDegree ≤ 9 := fun _ => itp_deg _
  have t : ∀ j, (bT q j).natDegree ≤ 9 := fun _ => itp_deg _
  have l : ∀ i, (bΛ ψ i).natDegree ≤ 9 := fun _ => itp_deg _
  have a : ∀ i, (fI be i (bS q)).natDegree ≤ 9 := fun _ => by unfold fI; exact comb_deg _ _ s
  have b : ∀ i, (fJ be i (bS q)).natDegree ≤ 9 := fun _ => by
    unfold fJ fI; exact comb_deg _ _ fun _ => comb_deg _ _ fun _ => s _
  have c : ∀ i, (fL be i (bT q)).natDegree ≤ 9 := fun _ => by unfold fL; exact comb_deg _ _ fun _ => t _
  have hi : ∀ i, (Hi be ψ q i).natDegree ≤ 18 := fun i => by
    unfold Hi
    exact ad (ad (mu (ad (l i) (lam_deg 0)) (b i)) (sm _ (mu (lam_deg 0) (a i)))) (sm _ (mu (l i) (c i)))
  unfold Hs
  refine ad (ad (sm _ ?_) (sm _ (hi 0))) ?_
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ => sm _ (mu (s j) (t j))
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ => sm _ (hi j.succ)

lemma Hi_sum (hψ : ψ ≠ 0) (i) : ∑ r : Fin 10, α ^ r.1 * (Hi be ψ q i).eval (nd r) = O be ψ q i := by
  have hα : α ≠ 0 := pow_ne_zero _ hψ
  have a : ∀ r : Fin 10, (fI be i (bS q)).eval (nd r) = fI be i (sR q r) := by
    simp [fI, eval_finset_sum, bS, itp_eval]
  have b : ∀ r : Fin 10, (fJ be i (bS q)).eval (nd r) = fJ be i (sR q r) := by
    simp [fJ, fI, eval_finset_sum, bS, itp_eval, -algebraMap_smul]
  have c : ∀ r : Fin 10, (fL be i (bT q)).eval (nd r) = fL be i (tR q r) := by
    simp [fL, eval_finset_sum, bT, itp_eval]
  have d : ∀ r : Fin 10, α ^ r.1 * (Hi be ψ q i).eval (nd r) =
      (if r ≠ 0 then ψi ψ i ^ r.1 * fJ be i (sR q r) else 0) +
      (if r = 0 then ψi ψ i ^ 10 * fI be i (sR q r) else 0) + ψi ψ i ^ (r.1 + 1) * fL be i (tR q r) := fun r => by
    simp only [Hi, eval_add, eval_mul, eval_smul, a, b, c, bΛ, itp_eval, lam_eval, smul_eq_mul, div_pow]
    by_cases h : r = 0
    · subst h; simp [CharTwo.add_self_eq_zero]
    · simp only [h, Ne.symm h, if_false, ne_eq, not_false_eq_true, if_true]; field_simp; ring
  simp only [d, sum_add_distrib, O, sum_filter]; simp

/-- **Lemma 4(b)**, the weighted sum -/
theorem Hs_sum (hψ : ψ ≠ 0) (χ : E) : ∑ r : Fin 10, α ^ r.1 * (Hs be ψ Δ q χ).eval (nd r) =
    O' be ψ Δ q + ∑ i : Fin 4, χ ^ (i.1 + 1) * O be ψ q i.succ := by
  simp only [Hs, O', ← Hi_sum be ψ q hψ, eval_add, eval_smul, eval_finset_sum, eval_mul, bS, bT, itp_eval,
    smul_eq_mul, mul_add, sum_add_distrib, mul_sum (univ : Finset (Fin 10)), mul_sum (univ : Finset (Fin 4))]
  rw [sum_comm (s := (univ : Finset (Fin 4)))]
  congr 1; congr 1
  all_goals refine sum_congr rfl fun r _ => ?_
  · ring
  · ring
  · exact sum_congr rfl fun _ _ => by ring

/-- the polynomial H through the claimed values y_1, .., y_18 and the value y_0 that the claims force -/
noncomputable def Hc (χ o' : E) (o : Fin 4 → E) (y : ℕ → E) : E[X] :=
  Lagrange.interpolate (range 19) nd fun k =>
    if k = 0 then o' + ∑ i : Fin 4, χ ^ (i.1 + 1) * o i + ∑ r : Fin 9, α ^ (r.1 + 1) * y (r.1 + 1) else y k
lemma Hc_deg (χ o' o y) : (Hc ψ χ o' o y).natDegree ≤ 18 :=
  natDegree_le_iff_degree_le.2 ((Lagrange.degree_interpolate_le _ (nd_inj (n := 19) (by omega))).trans
    (by rw [card_range]))
lemma Hc_sum (χ o' o y) : ∑ r : Fin 10, α ^ r.1 * (Hc ψ χ o' o y).eval (nd r) =
    o' + ∑ i : Fin 4, χ ^ (i.1 + 1) * o i := by
  have : ∀ r : Fin 10, (Hc ψ χ o' o y).eval (nd r) = _ := fun r =>
    Lagrange.eval_interpolate_at_node _ (nd_inj (by omega)) (mem_range.2 (by omega))
  simp only [this]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, if_true, Nat.add_one_ne_zero, if_false, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- **Lemma 4(c)**, the equations: the honest hints give H = H*_χ -/
theorem Hc_honest (hψ : ψ ≠ 0) (χ : E) :
    Hc ψ χ (O' be ψ Δ q) (fun i => O be ψ q i.succ) (fun k => (Hs be ψ Δ q χ).eval (nd k)) = Hs be ψ Δ q χ := by
  refine (Lagrange.eq_interpolate_of_eval_eq _ (nd_inj (by omega))
    ((degree_le_of_natDegree_le (Hs_deg ..)).trans_lt (by rw [card_range]; norm_cast)) fun k _ => ?_).symm
  split_ifs with h
  · subst h
    rw [← Hs_sum be ψ Δ q hψ, Fin.sum_univ_succ]
    simp [add_assoc, CharTwo.add_self_eq_zero]
  · rfl

variable (t : E) (o : Fin 4 → E)
/-- B_4 for one opening: o' solves Z'(o', o) = t, and δ(χ) = 0 -/
def Fold4 (χ : E) : Prop := ∃ o', Z' be kap ψ Δ u o' o = t ∧
  o' + ∑ i : Fin 4, χ ^ (i.1 + 1) * o i = O' be ψ Δ q + ∑ i : Fin 4, χ ^ (i.1 + 1) * O be ψ q i.succ
/-- B_5 for one opening, which is what V' checks in place of Z = t -/
def Fold5 (χ : E) (y : ℕ → E) (ω : E) : Prop := ∃ o', Z' be kap ψ Δ u o' o = t ∧
  (Hc ψ χ o' o y).eval ω = (Hs be ψ Δ q χ).eval ω

lemma Z'_inj (hΔ : Δ ≠ 0) {a b : E} (h : Z' be kap ψ Δ u a o = Z' be kap ψ Δ u b o) : a = b := by
  simpa [Z', hΔ] using h
/-- **Round 4**: if Z differs from t, at most 4 values of χ pass -/
theorem round4 (hψ : ψ ≠ 0) (hΔ : Δ ≠ 0) (h : Z (rel be hbe G' hG' kap) α q u Δ ≠ t) :
    {χ | Fold4 be kap ψ Δ q u t o χ}.ncard ≤ 4 := by
  by_cases x : ∃ c, Z' be kap ψ Δ u c o = t
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {χ | Fold4 be kap ψ Δ q u t o χ}) fun χ ⟨c, h, _⟩ => x ⟨c, h⟩]; simp
  obtain ⟨c, hc⟩ := x
  have hn : (Fin.cons (c - O' be ψ Δ q) (o - fun i => O be ψ q i.succ) : Fin 5 → E) ≠ 0 := fun e => h <| by
    rw [Z_fold be kap ψ Δ q u hbe G' hG' hψ, ← hc, ← sub_eq_zero.1 (congrFun e 0)]
    exact congrArg _ (funext fun i => (sub_eq_zero.1 (congrFun e i.succ)).symm)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hn
  obtain ⟨T, t1, t2⟩ := sparse (fun k : Fin 5 => k.1) _ k hk (fun _ e => Fin.ext e) 4 fun k => Nat.le_of_lt_succ k.2
  refine (Set.ncard_le_ncard (t := T) ?_).trans (by simpa using t1)
  rintro χ ⟨c0, h1, h2⟩
  obtain rfl := Z'_inj be kap ψ Δ u o hΔ (h1.trans hc.symm)
  refine t2 χ ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Pi.sub_apply, mul_sub, sum_sub_distrib]
  linear_combination h2
/-- **Round 5**: if χ did not pass, at most 18 values of ω do -/
theorem round5 (hψ : ψ ≠ 0) (hΔ : Δ ≠ 0) (χ y) (h : ¬ Fold4 be kap ψ Δ q u t o χ) :
    {ω | Fold5 be kap ψ Δ q u t o χ y ω}.ncard ≤ 18 := by
  by_cases x : ∃ c, Z' be kap ψ Δ u c o = t
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {ω | Fold5 be kap ψ Δ q u t o χ y ω}) fun χ ⟨c, h, _⟩ => x ⟨c, h⟩]; simp
  obtain ⟨c, hc⟩ := x
  obtain ⟨T, t1, t2⟩ := nc_roots (p := Hc ψ χ c o y - Hs be ψ Δ q χ) (sub_ne_zero.2 fun e => h
    ⟨c, hc, by rw [← Hc_sum ψ χ c o y, e, Hs_sum be ψ Δ q hψ]⟩)
    ((natDegree_sub_le _ _).trans (max_le (Hc_deg ..) (Hs_deg ..)))
  refine (Set.ncard_le_ncard (t := T) ?_).trans (by simpa using t1)
  rintro ω ⟨c0, h1, h2⟩
  obtain rfl := Z'_inj be kap ψ Δ u o hΔ (h1.trans hc.symm)
  exact t2 _ (by rw [eval_sub, h2, sub_self])
#print axioms Z_fold
#print axioms Hs_deg
#print axioms Hs_sum
#print axioms round4
#print axioms round5
#print axioms Hc_honest
end AesLineSignature
