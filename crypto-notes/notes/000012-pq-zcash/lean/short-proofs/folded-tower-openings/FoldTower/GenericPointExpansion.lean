import FoldTower.McaTaylorStep
/-! Expansion at the generic point: values of a polynomial root are rational in (z, P(t)). -/
open Polynomial Finset
namespace CorrAgreeCount
variable {F : Type} [CommRing F]

/-- p(t) ↦ p(t + ξ) -/
noncomputable def τ : F[X] →+* F[X][X] := eval₂RingHom (C.comp C) (C X + X)
theorem τ_C (z : F) : τ (C z) = C (C z) := by simp [τ]
theorem τ_X : τ (X : F[X]) = C X + X := by simp [τ]
theorem τ_zero (p : F[X]) : (τ p).coeff 0 = p := by
  have : (evalRingHom 0).comp (τ (F := F)) = RingHom.id _ := by
    apply Polynomial.ringHom_ext <;> simp [τ_C, τ_X]
  rw [coeff_zero_eq_eval_zero]; exact RingHom.congr_fun this p
theorem τ_eval (a : F) (p : F[X]) : (τ p).eval (C a - X) = C (p.eval a) := by
  have : (evalRingHom (C a - X)).comp (τ (F := F)) = C.comp (evalRingHom a) := by
    apply Polynomial.ringHom_ext <;> simp [τ_C, τ_X]
  exact RingHom.congr_fun this p
theorem τ_deg (p : F[X]) : (τ p).natDegree ≤ p.natDegree := by
  have : τ p = (p.map C).comp (C X + X) := by simp [τ, comp, eval₂_map]
  rw [this]
  refine natDegree_comp_le.trans ?_
  have h1 : (C X + X : F[X][X]).natDegree ≤ 1 := by compute_degree
  simpa using Nat.mul_le_mul natDegree_map_le h1

theorem evalEval_sum {R : Type} [CommRing R] (w u : R) (G : R[X][X]) {n} (hn : G.natDegree < n) :
    evalEval w u G = ∑ j ∈ range n, (G.coeff j).eval w * u ^ j := by
  simp [evalEval, eval_eq_sum_range' hn, eval_finsetSum]

theorem value_rep {Pt : Type} (z : Pt → F) (P : Pt → F[X]) (G : F[X][X][X]) {h β K : ℕ} (hb : G.natDegree ≤ β + 1)
    (hh : dW G ≤ h) (hK : ∀ p, (P p).natDegree ≤ K) (root : ∀ p, evalEval (C (z p)) (P p) G = 0) (a : F) :
    Rep (fun p => C (z p)) P (fun p => evalEval (C (z p)) (P p) (derivative G)) h β ∧
    RepS (fun p => C (z p)) P (fun p => evalEval (C (z p)) (P p) (derivative G)) h β (fun p => C ((P p).eval a)) (2 * K) 1 := by
  set σ := fun p => evalEval (C (z p)) (P p) (derivative G) with hσd
  let g : ℕ → Pt → F[X][X] := fun k p =>
    ∑ j ∈ range (β + 2), τ ((G.coeff j).eval (C (z p))) * C (P p ^ (j - k) * (j.choose k : F[X]))
  have hw : Rep (fun p => C (z p)) P (fun p => C (z p)) 1 0 :=
    (Rep.poly X natDegree_X_le).of le_rfl le_rfl (by simp)
  have hq : ∀ j a, Rep (fun p => C (z p)) P (fun p => (τ ((G.coeff j).eval (C (z p)))).coeff a) h 0 := by
    intro j a
    refine (Rep.sum (range (h + 1)) (x := fun l p => (τ ((G.coeff j).coeff l)).coeff a * C (z p) ^ l) ?_).of le_rfl le_rfl ?_
    · intro l hl
      exact ((hw.pow l).cmul _).of (by have := mem_range.1 hl; omega) (by simp) fun _ => rfl
    · intro p
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (dW_le_iff.1 hh j)), map_sum, finsetSum_coeff]
      exact sum_congr rfl fun l _ => by rw [map_mul, map_pow, τ_C, ← map_pow C (C (z p)), coeff_mul_C]
  have hg : ∀ k ≤ β + 1, ∀ a, Rep (fun p => C (z p)) P (fun p => (g k p).coeff a) h (β + 1 - k) := by
    intro k _ a
    refine (Rep.sum (range (β + 2)) (x := fun j p => (j.choose k : F[X]) *
      ((τ ((G.coeff j).eval (C (z p)))).coeff a * P p ^ (j - k))) ?_).of le_rfl le_rfl ?_
    · intro j hj
      exact (((hq j a).mul (Rep.u.pow (j - k))).cmul _).of (by simp) (by have := mem_range.1 hj; omega) fun _ => rfl
    · intro p
      simp only [g, finsetSum_coeff, coeff_mul_C]
      exact sum_congr rfl fun j _ => by ring
  have h1 : ∀ p, (g 1 p).coeff 0 = σ p := by
    intro p
    have : (derivative G).natDegree < β + 1 := by have := natDegree_derivative_le G; omega
    simp only [g, hσd, finsetSum_coeff, coeff_mul_C, τ_zero]
    rw [evalEval_sum _ _ _ this, sum_range_succ']
    simp only [coeff_derivative, Nat.choose_one_right]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact sum_congr rfl fun j _ => by simp; ring
  have hP : ∀ p, τ (P p) = X * divX (τ (P p)) + C (P p) := fun p => by
    nth_rewrite 1 [← divX_mul_X_add (τ (P p))]; rw [τ_zero, mul_comm]
  have eqn : ∀ p, ∑ k ∈ range (β + 2), g k p * (X * divX (τ (P p))) ^ k = 0 := by
    intro p
    have := congrArg τ (root p)
    rw [evalEval_sum _ _ _ (show G.natDegree < β + 2 by omega), map_sum, map_zero] at this
    rw [← this]
    simp only [g, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [map_mul, map_pow]
    nth_rewrite 2 [hP p]
    rw [add_pow, mul_sum]
    symm
    refine (sum_subset (range_subset_range.2 (mem_range.1 hj)) ?_).trans (sum_congr rfl fun k _ => ?_)
    · intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp
    · simp only [map_mul, map_pow, map_natCast]; ring
  have hσ : Rep (fun p => C (z p)) P σ h β := (hg 1 (by omega) 0).of le_rfl (by omega) h1
  refine ⟨hσ, ?_⟩
  have t0 : RepS (fun p => C (z p)) P σ h β P (2 * K) 1 :=
    RepS.up hσ (e := 0) (Rep.u.of (by simp) (by simp) (by simp)) (Nat.zero_le _)
  have t1 := Rep.sum (range K) fun r hr => Rep.cmul ((recur hg h1 eqn r).up hσ (e' := 2 * K)
    (by have := mem_range.1 hr; omega)) ((C a - X) ^ (r + 1))
  refine (Rep.add t0 t1).of le_rfl le_rfl fun p => ?_
  beta_reduce
  rw [← τ_eval, eval_eq_sum_range' (Nat.lt_succ_of_le ((τ_deg _).trans (hK p))), sum_range_succ', τ_zero, mul_add, mul_sum, add_comm]
  simp only [coeff_divX, pow_zero, mul_one]
  congr 1
  exact sum_congr rfl fun r _ => by ring
end CorrAgreeCount
