import BivariateDegrees
/-! Taylor recurrence step of the mutual correlated agreement proof, with bidegree bounds, without division. -/
open Polynomial Finset
namespace CorrAgreeCount
variable {R : Type} [CommRing R] {Pt : Type} {wf uf : Pt → R}

/-- x is the restriction to the points (wf p, uf p) of a polynomial of bidegree ≤ (a,b) -/
def Rep (wf uf : Pt → R) (x : Pt → R) (a b : ℕ) : Prop :=
  ∃ A : R[X][X], dW A ≤ a ∧ A.natDegree ≤ b ∧ ∀ p, evalEval (wf p) (uf p) A = x p

theorem Rep.of {x y : Pt → R} {a b a' b'} (h : Rep wf uf x a b) (ha : a ≤ a') (hb : b ≤ b') (e : ∀ p, x p = y p) :
    Rep wf uf y a' b' := by
  obtain ⟨A, h1, h2, h3⟩ := h; exact ⟨A, h1.trans ha, h2.trans hb, fun p => (h3 p).trans (e p)⟩
theorem Rep.poly (q : R[X]) {a} (h : q.natDegree ≤ a) : Rep wf uf (fun p => q.eval (wf p)) a 0 :=
  ⟨C q, (dW_C _).trans h, by simp, fun p => by simp [evalEval_C]⟩
theorem Rep.const (c : R) (a b) : Rep wf uf (fun _ => c) a b :=
  (Rep.poly (C c) (a := a) (by simp)).of le_rfl (Nat.zero_le _) (by simp)
theorem Rep.u : Rep wf uf uf 0 1 := ⟨X, dW_X, natDegree_X_le, fun p => by simp⟩
theorem Rep.add {x y : Pt → R} {a b} (h : Rep wf uf x a b) (k : Rep wf uf y a b) : Rep wf uf (fun p => x p + y p) a b := by
  obtain ⟨A, h1, h2, h3⟩ := h; obtain ⟨B, k1, k2, k3⟩ := k
  exact ⟨A + B, dW_add_le h1 k1, (natDegree_add_le _ _).trans (max_le h2 k2), fun p => by rw [evalEval_add, h3, k3]⟩
theorem Rep.mul {x y : Pt → R} {a b a' b'} (h : Rep wf uf x a b) (k : Rep wf uf y a' b') :
    Rep wf uf (fun p => x p * y p) (a + a') (b + b') := by
  obtain ⟨A, h1, h2, h3⟩ := h; obtain ⟨B, k1, k2, k3⟩ := k
  exact ⟨A * B, (dW_mul_le _ _).trans (add_le_add h1 k1), natDegree_mul_le.trans (add_le_add h2 k2),
    fun p => by rw [evalEval_mul, h3, k3]⟩
theorem Rep.cmul {x : Pt → R} {a b} (h : Rep wf uf x a b) (c : R) : Rep wf uf (fun p => c * x p) a b :=
  ((Rep.const c 0 0).mul h).of (by simp) (by simp) fun _ => rfl
theorem Rep.pow {x : Pt → R} {a b} (h : Rep wf uf x a b) : ∀ n, Rep wf uf (fun p => x p ^ n) (n * a) (n * b)
  | 0 => (Rep.const 1 _ _).of le_rfl le_rfl (by simp)
  | n + 1 => ((h.pow n).mul h).of (by simp [add_mul]) (by simp [add_mul]) fun p => (pow_succ _ _).symm
theorem Rep.sum {ι : Type} (s : Finset ι) {x : ι → Pt → R} {a b} (h : ∀ i ∈ s, Rep wf uf (x i) a b) :
    Rep wf uf (fun p => ∑ i ∈ s, x i p) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Rep.const 0 _ _).of le_rfl le_rfl (by simp)
  | insert i s hi ih =>
    exact ((h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))).of le_rfl le_rfl
      fun p => by rw [sum_insert hi]

variable {σ : Pt → R} {h β : ℕ} {V : Pt → R[X]}
def RepS (wf uf σ : Pt → R) (h β : ℕ) (x : Pt → R) (e k : ℕ) : Prop :=
  Rep wf uf (fun p => σ p ^ e * x p) (e * h) (e * β + k)

theorem RepS.up (hσ : Rep wf uf σ h β) {x e k e'} (H : RepS wf uf σ h β x e k) (he : e ≤ e') : RepS wf uf σ h β x e' k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  exact ((hσ.pow d).mul H).of (by ring_nf; rfl) (by ring_nf; rfl) fun p => by ring

theorem pow_rep (hσ : Rep wf uf σ h β) {r} (H : ∀ i < r, RepS wf uf σ h β (fun p => (V p).coeff i) (2 * i + 1) 1) :
    ∀ k, ∀ j < r, RepS wf uf σ h β (fun p => (V p ^ k).coeff j) (2 * j + k) k
  | 0, j, _ => RepS.up hσ (e := 0) ((Rep.const ((1 : R[X]).coeff j) _ _).of le_rfl le_rfl (by simp)) (Nat.zero_le _)
  | k + 1, j, hj => by
    refine (Rep.sum (antidiagonal j) (x := fun c p => (σ p ^ (2 * c.1 + k) * (V p ^ k).coeff c.1) *
      (σ p ^ (2 * c.2 + 1) * (V p).coeff c.2)) ?_).of le_rfl le_rfl ?_
    · intro c hc
      have := mem_antidiagonal.1 hc
      refine ((pow_rep hσ H k c.1 (by omega)).mul (H c.2 (by omega))).of ?_ ?_ fun _ => rfl <;>
        (rw [← this]; apply le_of_eq; ring)
    · intro p
      simp only [pow_succ (V p), coeff_mul, mul_sum]
      refine sum_congr rfl fun c hc => ?_
      rw [← mem_antidiagonal.1 hc]; ring

theorem term_rep (hσ : Rep wf uf σ h β) {r} (H : ∀ i < r, RepS wf uf σ h β (fun p => (V p).coeff i) (2 * i + 1) 1)
    {γ : Pt → R[X]} {k n : ℕ} (hk : k ≤ β + 1) (hγ : ∀ a, Rep wf uf (fun p => (γ p).coeff a) h (β + 1 - k))
    (n2 : 2 ≤ n) (nk : k + 2 ≤ 2 * n) :
    Rep wf uf (fun p => σ p ^ (2 * r) * (X ^ n * (γ p * V p ^ k)).coeff (r + 1)) ((2 * r + 1) * h) ((2 * r + 1) * β + 1) := by
  by_cases hn : n ≤ r + 1
  · refine (Rep.sum (antidiagonal (r + 1 - n)) (x := fun c p => (γ p).coeff c.1 *
      (σ p ^ (2 * r) * (V p ^ k).coeff c.2)) ?_).of le_rfl le_rfl ?_
    · intro c hc
      have := mem_antidiagonal.1 hc
      refine ((hγ c.1).mul ((pow_rep hσ H k c.2 (by omega)).up hσ (e' := 2 * r) (by omega))).of ?_ ?_ fun _ => rfl
      · apply le_of_eq; ring
      · rw [add_mul]; omega
    · intro p
      rw [coeff_X_pow_mul', if_pos hn, coeff_mul, mul_sum]
      exact sum_congr rfl fun c _ => by ring
  · exact (Rep.const 0 _ _).of le_rfl le_rfl fun p => by rw [coeff_X_pow_mul', if_neg hn, mul_zero]

theorem recur {g : ℕ → Pt → R[X]} (hg : ∀ k ≤ β + 1, ∀ a, Rep wf uf (fun p => (g k p).coeff a) h (β + 1 - k))
    (h1 : ∀ p, (g 1 p).coeff 0 = σ p) (eqn : ∀ p, ∑ k ∈ range (β + 2), g k p * (X * V p) ^ k = 0) (r : ℕ) :
    RepS wf uf σ h β (fun p => (V p).coeff r) (2 * r + 1) 1 := by
  have hσ : Rep wf uf σ h β := (hg 1 (by omega) 0).of le_rfl (by omega) h1
  induction r using Nat.strong_induction_on with
  | _ r H =>
  have t0 : Rep wf uf (fun p => σ p ^ (2 * r) * (g 0 p).coeff (r + 1)) ((2 * r + 1) * h) ((2 * r + 1) * β + 1) :=
    ((hσ.pow (2 * r)).mul (hg 0 (by omega) (r + 1))).of (by rw [add_mul]; omega) (by rw [add_mul]; omega) fun _ => rfl
  have t1 := term_rep hσ H (γ := fun p => divX (g 1 p)) (k := 1) (n := 2) (by omega)
    (fun a => (hg 1 (by omega) (a + 1)).of le_rfl le_rfl fun p => by rw [coeff_divX]) le_rfl (by omega)
  have t2 := Rep.sum (range β) fun k hk => term_rep hσ H (γ := g (k + 2)) (k := k + 2) (n := k + 2)
    (by have := mem_range.1 hk; omega) (hg _ (by have := mem_range.1 hk; omega)) (by omega) (by omega)
  refine (((t0.add t1).add t2).cmul (-1)).of le_rfl le_rfl fun p => ?_
  have e := eqn p
  rw [sum_range_succ', sum_range_succ'] at e
  have e1 : g (0 + 1) p * (X * V p) ^ (0 + 1) = X ^ 2 * (divX (g 1 p) * V p ^ 1) + C (σ p) * (X * V p) := by
    rw [zero_add, ← h1 p]; nth_rewrite 1 [← divX_mul_X_add (g 1 p)]; ring
  have e2 : ∀ k, g (k + 1 + 1) p * (X * V p) ^ (k + 1 + 1) = X ^ (k + 2) * (g (k + 2) p * V p ^ (k + 2)) := fun k => by
    rw [mul_pow]; ring
  rw [e1] at e
  simp only [e2] at e
  have := congrArg (fun q => q.coeff (r + 1)) e
  simp only [coeff_add, finset_sum_coeff, coeff_C_mul, coeff_X_mul, pow_zero, mul_one, coeff_zero] at this
  simp only [← mul_sum]
  linear_combination (-σ p ^ (2 * r)) * this
end CorrAgreeCount
