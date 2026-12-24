import Mathlib
open Finset Polynomial
namespace RingViewUnique
variable {F : Type*} [Field F]

/-- row (t,v), column i ≤ k': P_(vk'+i), minus mu_(v-1) in column 0, mu_v in column k'
(mu (v+1) = mu_v, mu 0 = 0). -/
def row (a mu : ℕ → F) (k' v i : ℕ) : F :=
  if i = k' then mu (v+1) else a (v*k'+i) - if i = 0 then mu v else 0

/-- Pieces telescope (completeness of the reading P(x), at any point x, so also at om x). -/
theorem pieces (P : F[X]) (mu : ℕ → F) (k' V : ℕ) (hk : 0 < k') (hd : P.natDegree ≤ V * k')
    (h0 : mu 0 = 0) (hV : mu V = P.coeff (V * k')) (x : F) :
    ∑ v ∈ range V, x^(v*k') * ∑ i ∈ range (k'+1), row P.coeff mu k' v i * x^i = P.eval x := by
  have key : ∀ n, ∑ v ∈ range n, x^(v*k') * ∑ i ∈ range (k'+1), row P.coeff mu k' v i * x^i =
      ∑ j ∈ range (n*k'), P.coeff j * x^j + mu n * x^(n*k') := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have e : ∑ i ∈ range (k'+1), row P.coeff mu k' n i * x^i =
          ∑ i ∈ range k', P.coeff (n*k'+i) * x^i - mu n + mu (n+1) * x^k' := by
        rw [sum_range_succ]
        congr 1
        · rw [sum_congr rfl (g := fun i => P.coeff (n*k'+i) * x^i - if i = 0 then mu n else 0)
            fun i hi => by
              have := mem_range.1 hi
              unfold row; rw [if_neg (by omega)]; split_ifs with h <;> simp [h]]
          simp [sum_sub_distrib, hk]
        · simp [row]
      rw [sum_range_succ, ih, e, add_mul, one_mul, sum_range_add, mul_add, mul_sub, mul_sum]
      simp only [pow_add]
      rw [sum_congr rfl (s₁ := range k') (f := fun i => x^(n*k') * (P.coeff (n*k'+i) * x^i))
        (g := fun i => P.coeff (n*k'+i) * (x^(n*k') * x^i)) fun i _ => by ring]
      ring
  rw [key, hV, eval_eq_sum_range' (n := V*k'+1) (by omega), sum_range_succ]

/-- Honest readings: z''_v = y_v + Σ_i row (p^i/Z) gives Z Σ p^(vk') z''_v = P(p) + Z Σ p^(vk') y_v  (p = x, y = 0: P(x); p = om x: the shifted reading). -/
theorem honest_read (P : F[X]) (mu y : ℕ → F) (k' V : ℕ) (hk : 0 < k') (hd : P.natDegree ≤ V * k')
    (h0 : mu 0 = 0) (hV : mu V = P.coeff (V * k')) (p Z : F) (hZ : Z ≠ 0) :
    Z * ∑ v ∈ range V, p^(v*k') * (y v + ∑ i ∈ range (k'+1), row P.coeff mu k' v i * (p^i / Z)) =
      P.eval p + Z * ∑ v ∈ range V, p^(v*k') * y v := by
  rw [← pieces P mu k' V hk hd h0 hV p]
  simp only [mul_sum, mul_add, sum_add_distrib]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by field_simp

/-- Honest quotients exist. -/
theorem quotient {L : Type*} [Fintype L] (al : L → F) (inj : Function.Injective al) (P : F[X])
    (h : ∀ j, P.eval (al j) = 0) : (∏ j, (X - C (al j))) ∣ P :=
  Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj) fun j => dvd_iff_isRoot.2 (h j)

/-- polynomial read from a view at the point c·X -/
noncomputable def rd (Z : F[X]) (c : F) (k' V : ℕ) (u : ℕ → ℕ → F) (y : ℕ → F) : F[X] :=
  ∑ v ∈ range V, (C c * X)^(v*k') * (Z * C (y v) + ∑ i ∈ range (k'+1), C (u v i) * (C c * X)^i)

lemma rd_deg (Z : F[X]) (c : F) (k' V : ℕ) (u y) :
    (rd Z c k' (V+1) u y).natDegree ≤ V*k' + max Z.natDegree k' := by
  have p : ∀ n, ((C c * X : F[X])^n).natDegree ≤ n := fun n =>
    le_trans natDegree_pow_le (by
      have : (C c * X : F[X]).natDegree ≤ 1 := le_trans (natDegree_C_mul_le _ _) natDegree_X_le
      nlinarith)
  refine natDegree_sum_le_of_forall_le _ _ fun v hv => le_trans natDegree_mul_le (add_le_add ?_ ?_)
  · exact le_trans (p _) (Nat.mul_le_mul_right _ (by have := mem_range.1 hv; omega))
  · refine le_trans (natDegree_add_le _ _) (max_le_max (natDegree_mul_C_le _ _) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      le_trans (natDegree_C_mul_le _ _) (le_trans (p _) (by have := mem_range.1 hi; omega))

lemma rd_eval (Z : F[X]) (c : F) (k' V : ℕ) (u y) (x : F) (hZ : Z.eval x ≠ 0) (z : ℕ → F)
    (hz : ∀ v, z v = y v + ∑ i ∈ range (k'+1), u v i * ((c*x)^i / Z.eval x)) :
    (rd Z c k' V u y).eval x = Z.eval x * ∑ v ∈ range V, (c*x)^(v*k') * z v := by
  simp only [rd, eval_finset_sum, eval_mul, eval_add, eval_pow, eval_C, eval_X, hz, mul_sum, mul_add]
  refine sum_congr rfl fun _ _ => ?_
  congr 1
  · ring
  · exact sum_congr rfl fun _ _ => by field_simp

lemma roots_le (P : F[X]) (hP : P ≠ 0) (S : Finset F) (h : ∀ x ∈ S, P.eval x = 0) : S.card ≤ P.natDegree :=
  card_le_degree_of_subset_roots fun x hx => (mem_roots hP).2 (h x hx)

/-- **Theorem B6(a), the count of roots.** The polynomials w and the readings (uJ, yJ, yJ2 for each family f; uQ, yQ) are fixed, and
the weighted defect is nonzero on some lane. Then at most max(D+1, 4) k points x pass the equations (P). -/
theorem algebraic_assembly {L W TG Fam : Type*} {TJ : Fam → Type*} [Fintype L] [Fintype TG] [Fintype Fam] [∀ f, Fintype (TJ f)]
    (al : L → F) (om : F) (Z : F[X]) (hZ : Z = ∏ j, (X - C (al j))) (k k' D VJ VQ : ℕ) (hk : k = Fintype.card L)
    (hk' : k' < k) (hJ : VJ * k' < k) (hQ : VQ * k' < max (D - 1) 2 * k)
    (w : W → F[X]) (hw : ∀ g, (w g).natDegree ≤ k)
    (Gh : TG → MvPolynomial W F) (hG : ∀ t, (Gh t).totalDegree ≤ D)
    (In Out : ∀ f, TJ f → F[X]) (hI : ∀ f t, (In f t).natDegree ≤ k) (hO : ∀ f t, (Out f t).natDegree ≤ 2 * k)
    (sel : Fam → F[X]) (hs : ∀ f, (sel f).natDegree ≤ k - 1)
    (hsel : ∀ f j, (sel f).eval (al j) = 0 ∨ ∃ j', al j' = om * al j)
    (ρG : TG → F) (ρJ : ∀ f, TJ f → F) (uJ : Fam → ℕ → ℕ → F) (uQ : ℕ → ℕ → F) (yJ yJ2 : Fam → ℕ → F) (yQ : ℕ → F)
    (hFalse : ∃ j, ∑ t, ρG t * MvPolynomial.eval (fun g => (w g).eval (al j)) (Gh t) +
      ∑ f, ∑ t, ρJ f t * ((sel f).eval (al j) * ((In f t).eval (om * al j) - (Out f t).eval (al j))) ≠ 0)
    (S : Finset F) (hS : ∀ x ∈ S, Z.eval x ≠ 0 ∧
      ∃ (zG : TG → ℕ → F) (zq zJ zJ2 : ∀ f, TJ f → ℕ → F),
      (∀ t, MvPolynomial.eval (fun g => (w g).eval x) (Gh t) =
        Z.eval x * (Z.eval x * ∑ v ∈ range (VQ+1), x^(v*k') * zG t v)) ∧
      (∀ f t, Z.eval x * ∑ v ∈ range (VJ+1), x^(v*k') * zJ f t v = (In f t).eval x) ∧
      (∀ f t, (sel f).eval x * (Z.eval x * ∑ v ∈ range (VJ+1), (om*x)^(v*k') * zJ2 f t v - (Out f t).eval x) =
        Z.eval x * (Z.eval x * ∑ v ∈ range (VQ+1), x^(v*k') * zq f t v)) ∧
      (∀ f v, ∑ t, ρJ f t * zJ f t v = yJ f v + ∑ i ∈ range (k'+1), uJ f v i * (x^i / Z.eval x)) ∧
      (∀ f v, ∑ t, ρJ f t * zJ2 f t v = yJ2 f v + ∑ i ∈ range (k'+1), uJ f v i * ((om*x)^i / Z.eval x)) ∧
      (∀ v, ∑ t, ρG t * zG t v + ∑ f, ∑ t, ρJ f t * zq f t v =
        yQ v + ∑ i ∈ range (k'+1), uQ v i * (x^i / Z.eval x))) :
    S.card ≤ max (D + 1) 4 * k := by
  have dZ : Z.natDegree = k := by rw [hZ, hk]; simp
  have Z0 : ∀ j, Z.eval (al j) = 0 := fun j => by
    rw [hZ, eval_prod]; exact prod_eq_zero (mem_univ j) (by simp)
  have ev : ∀ x t, (MvPolynomial.aeval w (Gh t)).eval x = MvPolynomial.eval (fun g => (w g).eval x) (Gh t) := by
    intro x t
    induction Gh t using MvPolynomial.induction_on <;> simp_all
  have ds : ∀ f (p : TJ f → F[X]) (n : ℕ), (∀ t, (p t).natDegree ≤ n) → (∑ t, C (ρJ f t) * p t).natDegree ≤ n := fun f p n h =>
    natDegree_sum_le_of_forall_le _ _ fun t _ => le_trans (natDegree_C_mul_le _ _) (h t)
  have dG : (∑ t, C (ρG t) * MvPolynomial.aeval w (Gh t)).natDegree ≤ D * k :=
    natDegree_sum_le_of_forall_le _ _ fun t _ => le_trans (natDegree_C_mul_le _ _)
      (MvPolynomial.aeval_natDegree_le _ (hG t) _ hw)
  have m4 : 4 * k ≤ max (D + 1) 4 * k := Nat.mul_le_mul_right _ (le_max_right _ _)
  have mD : D * k ≤ max (D + 1) 4 * k := Nat.mul_le_mul_right _ (by omega)
  have mQ : max (D - 1) 2 * k + 2 * k ≤ max (D + 1) 4 * k := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have r1 := fun f => rd_deg Z 1 k' VJ (uJ f) (yJ f)
  have r2 := fun f => rd_deg Z om k' VJ (uJ f) (yJ2 f)
  have r3 := rd_deg Z 1 k' VQ uQ yQ
  rw [dZ] at r1 r2 r3
  by_cases h1 : ∀ f, rd Z 1 k' (VJ+1) (uJ f) (yJ f) - ∑ t, C (ρJ f t) * In f t = 0
  swap
  · obtain ⟨f, h1⟩ := not_forall.1 h1
    refine le_trans (roots_le _ h1 S fun x hx => ?_) (le_trans (natDegree_sub_le _ _) ?_)
    · obtain ⟨hz, zG, zq, zJ, zJ2, -, c2, -, v1, -, -⟩ := hS x hx
      rw [eval_sub, rd_eval Z 1 k' _ (uJ f) (yJ f) x hz _ (by simpa only [one_mul] using v1 f)]
      simp only [eval_finset_sum, eval_mul, eval_C, ← c2, one_mul, mul_sum]
      rw [sum_comm, sub_eq_zero]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · have := ds f (In f) k (hI f)
      have := r1 f
      omega
  refine le_trans (roots_le (∑ t, C (ρG t) * MvPolynomial.aeval w (Gh t) +
    ∑ f, sel f * (rd Z om k' (VJ+1) (uJ f) (yJ2 f) - ∑ t, C (ρJ f t) * Out f t) - Z * rd Z 1 k' (VQ+1) uQ yQ) ?_ S fun x hx => ?_) ?_
  · intro h2
    obtain ⟨j, hj⟩ := hFalse
    apply hj
    have e := congrArg (eval (al j)) h2
    simp only [eval_sub, eval_add, eval_mul, Z0, zero_mul, sub_zero, eval_zero, eval_finset_sum, eval_C, ev] at e
    rw [← e]
    congr 1
    refine sum_congr rfl fun f _ => ?_
    rcases hsel f j with h | ⟨j', h⟩
    · simp [h]
    · have e1 := congrArg (eval (al j')) (sub_eq_zero.1 (h1 f))
      have e2 : (rd Z om k' (VJ+1) (uJ f) (yJ2 f)).eval (al j) = (rd Z 1 k' (VJ+1) (uJ f) (yJ f)).eval (al j') := by
        simp only [rd, eval_finset_sum, eval_mul, eval_add, eval_pow, eval_C, eval_X, Z0, zero_mul, one_mul, ← h]
      rw [e2, e1, h]
      simp only [eval_finset_sum, eval_mul, eval_C, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  · obtain ⟨hz, zG, zq, zJ, zJ2, c1, -, c3, -, v2, v3⟩ := hS x hx
    have a : ∀ f, (sel f * (rd Z om k' (VJ+1) (uJ f) (yJ2 f) - ∑ t, C (ρJ f t) * Out f t)).eval x =
        Z.eval x * (Z.eval x * ∑ v ∈ range (VQ+1), x^(v*k') * ∑ t, ρJ f t * zq f t v) := fun f => by
      have sw : ∀ (z : TJ f → ℕ → F) (p : ℕ → F) (n : ℕ),
          ∑ v ∈ range n, p v * ∑ t, ρJ f t * z t v = ∑ t, ρJ f t * ∑ v ∈ range n, p v * z t v := fun z p n => by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [eval_mul, eval_sub, rd_eval Z om k' _ (uJ f) (yJ2 f) x hz _ (v2 f), sw, sw]
      simp only [eval_finset_sum, eval_mul, eval_C]
      rw [mul_sum univ, ← sum_sub_distrib, mul_sum univ, mul_sum univ, mul_sum univ]
      exact sum_congr rfl fun t _ => by linear_combination ρJ f t * c3 f t
    rw [eval_sub, eval_add, eval_finset_sum univ (fun f => sel f * _), sum_congr rfl fun f _ => a f, eval_mul,
      rd_eval Z 1 k' _ uQ yQ x hz _ (by simpa only [one_mul] using v3), ← mul_sum, ← mul_sum, sum_comm (s := univ)]
    simp only [eval_finset_sum, eval_mul, eval_C, ev, c1, one_mul, mul_add (x^_), sum_add_distrib, ← mul_sum univ _ (x^_)]
    have b : ∑ t, ρG t * (Z.eval x * (Z.eval x * ∑ v ∈ range (VQ+1), x^(v*k') * zG t v)) =
        Z.eval x * (Z.eval x * ∑ v ∈ range (VQ+1), x^(v*k') * ∑ t, ρG t * zG t v) := by
      simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [b]; ring
  · refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (dG.trans mD)
      (natDegree_sum_le_of_forall_le _ _ fun f _ => natDegree_mul_le.trans ?_))) (natDegree_mul_le.trans ?_))
    · have := natDegree_sub_le (rd Z om k' (VJ+1) (uJ f) (yJ2 f)) (∑ t, C (ρJ f t) * Out f t)
      have := ds f (Out f) _ (hO f); have := r2 f; have := hs f
      omega
    · omega
end RingViewUnique
#print axioms RingViewUnique.pieces
#print axioms RingViewUnique.honest_read
#print axioms RingViewUnique.quotient
#print axioms RingViewUnique.algebraic_assembly
