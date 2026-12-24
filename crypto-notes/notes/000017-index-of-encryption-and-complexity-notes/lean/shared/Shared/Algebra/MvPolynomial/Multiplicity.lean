import Shared.Algebra.MvPolynomial.Lines
import Shared.Algebra.Polynomial.Roots

/-!
# Orders of vanishing

The Schwartz–Zippel lemma with multiplicities, of Dvir, Kopparty, Saraf and Sudan: on a grid with side `S`, a nonzero
polynomial of degree `d` vanishes to order at most `d / |S|` on average.
-/

noncomputable section

open Finset
open Fintype (piFinset mem_piFinset)

namespace MvPolynomial

variable {σ ι R : Type*} [CommRing R] {p q : MvPolynomial σ R} {a : σ → R} {m n : ℕ}

/-- `taylor a p` is `p (x + a)`. Its coefficients are the Hasse derivatives of `p` at `a`. -/
def taylor (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := bind₁ fun i => X i + C (a i)

/-- The expansion of `p` around `a` has no term of degree below `m`. -/
def VanishesToOrder (p : MvPolynomial σ R) (a : σ → R) (m : ℕ) : Prop :=
  ∀ s ∈ (taylor a p).support, m ≤ s.sum fun _ e => e

@[simp] theorem taylor_X (a : σ → R) (i : σ) : taylor a (X i) = X i + C (a i) := bind₁_X_right ..
@[simp] theorem taylor_C (a : σ → R) (c : R) : taylor a (C c) = C c := bind₁_C_right ..

@[simp] theorem eval_taylor (x a : σ → R) (p : MvPolynomial σ R) : eval x (taylor a p) = eval (x + a) p := by
  induction p using induction_on <;> simp [*]

@[simp] theorem taylor_zero (p : MvPolynomial σ R) : taylor 0 p = p := by induction p using induction_on <;> simp [*]

theorem taylor_taylor (a b : σ → R) (p : MvPolynomial σ R) : taylor a (taylor b p) = taylor (a + b) p := by
  induction p using induction_on <;> simp [add_assoc, *]

@[simp] theorem totalDegree_taylor (a : σ → R) (p : MvPolynomial σ R) : (taylor a p).totalDegree = p.totalDegree := by
  have le (a : σ → R) (p) : (taylor a p).totalDegree ≤ p.totalDegree :=
    (totalDegree_bind₁_le (fun i => totalDegree_add_le (totalDegree_X_le i) (by simp)) p).trans_eq (mul_one _)
  exact (le a p).antisymm (by simpa [taylor_taylor] using le (-a) (taylor a p))

theorem vanishesToOrder_zero (p : MvPolynomial σ R) (a : σ → R) : p.VanishesToOrder a 0 := fun _ _ => Nat.zero_le _

theorem vanishesToOrder_one_iff : p.VanishesToOrder a 1 ↔ eval a p = 0 := by
  rw [← zero_add a, ← eval_taylor, zero_add, eval_zero_eq_coeff_zero, ← notMem_support_iff]
  refine ⟨fun h h0 => by simpa using h 0 h0, fun h s hs => ?_⟩
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (ne_of_mem_of_not_mem hs h)
  exact (Nat.pos_of_ne_zero hi).trans_le (s.le_sum_id i)

namespace VanishesToOrder

theorem mono (hp : p.VanishesToOrder a n) (h : m ≤ n) : p.VanishesToOrder a m := fun s hs => h.trans (hp s hs)

theorem add (hp : p.VanishesToOrder a m) (hq : q.VanishesToOrder a m) : VanishesToOrder (p + q) a m := fun s hs => by
  classical exact (mem_union.1 (support_add (map_add (taylor a) p q ▸ hs))).elim (hp s) (hq s)

theorem mul (hp : p.VanishesToOrder a m) (hq : q.VanishesToOrder a n) : VanishesToOrder (p * q) a (m + n) := fun s hs => by
  obtain ⟨t, ht, u, hu, rfl⟩ := exists_add_of_mem_support_mul (map_mul (taylor a) p q ▸ hs)
  exact (Nat.add_le_add (hp t ht) (hq u hu)).trans_eq (t.sum_id_add u).symm

theorem mul_left (hp : p.VanishesToOrder a m) (q : MvPolynomial σ R) : VanishesToOrder (q * p) a m :=
  zero_add m ▸ (vanishesToOrder_zero q a).mul hp

theorem sum {I : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ j ∈ I, (p j).VanishesToOrder a m) :
    VanishesToOrder (∑ j ∈ I, p j) a m :=
  sum_induction p (VanishesToOrder · a m) (fun _ _ => add) (by simp [VanishesToOrder]) h

theorem prod {I : Finset ι} {p : ι → MvPolynomial σ R} {m : ι → ℕ} (h : ∀ j ∈ I, (p j).VanishesToOrder a (m j)) :
    VanishesToOrder (∏ j ∈ I, p j) a (∑ j ∈ I, m j) := by
  induction I using Finset.cons_induction with
  | empty => exact vanishesToOrder_zero _ a
  | cons j I hj ih => simpa using (h j (mem_cons_self ..)).mul (ih fun k hk => h k (mem_cons.2 (.inr hk)))

end VanishesToOrder

/-- The coefficients of a product of polynomials in different variables. -/
theorem coeff_prod_polynomial_aeval_X [Fintype σ] (g : σ → Polynomial R) (u : σ →₀ ℕ) :
    (∏ i, Polynomial.aeval (X i) (g i)).coeff u = ∏ i, (g i).coeff (u i) := by
  classical
  have expand (i) : Polynomial.aeval (X i) (g i) = ∑ k ∈ (g i).support, monomial (Finsupp.single i k) ((g i).coeff k) := by
    conv_lhs => rw [(g i).as_sum_support]
    simp only [map_sum, Polynomial.aeval_monomial, algebraMap_eq, C_mul_X_pow_eq_monomial]
  have eq_iff (k : σ → ℕ) : ∑ i, Finsupp.single i (k i) = u ↔ k = u := by
    rw [← DFunLike.coe_fn_eq, Finsupp.coe_univ_sum_single]
  simp only [expand, prod_univ_sum, ← monomial_sum_prod, coeff_sum, coeff_monomial, eq_iff, sum_ite_eq']
  refine ite_eq_left_iff.2 fun h => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mem_piFinset.not.1 h)
  exact (prod_eq_zero (mem_univ i) (by simpa using hi)).symm

theorem coeff_taylor [Fintype σ] (a : σ → R) (p : MvPolynomial σ R) (u : σ →₀ ℕ) : (taylor a p).coeff u =
    ∑ s ∈ p.support, p.coeff s * ∏ i, ((Polynomial.X + Polynomial.C (a i)) ^ s i).coeff (u i) := by
  simp only [← coeff_prod_polynomial_aeval_X, taylor, bind₁, aeval_def, eval₂_eq', coeff_sum]
  simp

variable [IsDomain R]

private theorem coeff_comp_rootMultiplicity_ne_zero {g : Polynomial R} (hg : g ≠ 0) (a : R) :
    (g.comp (Polynomial.X + Polynomial.C a)).coeff (g.rootMultiplicity a) ≠ 0 := by
  obtain ⟨h, e, hd⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg a
  generalize g.rootMultiplicity a = k at e
  rw [Polynomial.dvd_iff_isRoot] at hd
  simpa [e, Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero_eq_eval_zero] using hd

/-- At each point we find a Hasse derivative `u` that is nonzero, one coordinate at a time. -/
private theorem exists_derivatives {n : ℕ} (S : Finset R) (I : Finset ι) (hI : I.Nonempty) (c : ι → R)
    (hc : ∀ j ∈ I, c j ≠ 0) (e : ι → Fin n → ℕ) (he : ∀ j ∈ I, ∀ k ∈ I, e j = e k → j = k) :
    ∃ j ∈ I, ∃ u : (Fin n → S) → Fin n → ℕ, (∑ x, ∑ i, u x i) * #S ≤ (∑ i, e j i) * #S ^ n ∧
      ∀ x : Fin n → S, ∑ j ∈ I, c j * ∏ i, ((Polynomial.X + Polynomial.C (x i).1) ^ e j i).coeff (u x i) ≠ 0 := by
  induction n generalizing I with
  | zero =>
    obtain ⟨j, hj⟩ := hI
    obtain rfl : I = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun k hk => he k hk j hj (_root_.funext fun i => i.elim0)⟩
    exact ⟨j, hj, 0, by simp [hc j hj]⟩
  | succ n ih =>
    obtain ⟨m, hm, hmax⟩ := exists_max_image I (e · 0) hI
    obtain ⟨j, hj, u, hu, h⟩ := ih {j ∈ I | e j 0 = e m 0} ⟨m, by simp [hm]⟩
      (fun j hj => hc j (mem_filter.1 hj).1) (fun j i => e j i.succ) fun j hj k hk h =>
        he j (mem_filter.1 hj).1 k (mem_filter.1 hk).1 <|
          _root_.funext (Fin.cases ((mem_filter.1 hj).2.trans (mem_filter.1 hk).2.symm) (congrFun h))
    let P (y : Fin n → S) : Polynomial R := ∑ j ∈ I, Polynomial.C
      (c j * ∏ i, ((Polynomial.X + Polynomial.C (y i).1) ^ e j i.succ).coeff (u y i)) * Polynomial.X ^ e j 0
    have hdeg (y) : (P y).natDegree ≤ e m 0 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hmax j hj)
    have hP (y) : P y ≠ 0 := fun h0 => h y <| by
      simpa only [P, Polynomial.finsetSum_coeff, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
        sum_filter, Polynomial.coeff_zero] using congrArg (Polynomial.coeff · (e m 0)) h0
    refine ⟨j, (mem_filter.1 hj).1, fun x => Fin.cons ((P (Fin.tail x)).rootMultiplicity (x 0).1) (u (Fin.tail x)), ?_,
      fun x h0 => coeff_comp_rootMultiplicity_ne_zero (hP (Fin.tail x)) (x 0) (Eq.trans ?_ h0)⟩
    · have first := sum_le_sum fun y (_ : y ∈ univ) => (Polynomial.sum_rootMultiplicity_le_natDegree (P y) S).trans (hdeg y)
      have : ∑ x : Fin (n + 1) → S, ((P (Fin.tail x)).rootMultiplicity (x 0).1 + ∑ i, u (Fin.tail x) i) =
          ∑ y, ∑ a ∈ S, (P y).rootMultiplicity a + (∑ y, ∑ i, u y i) * #S := by
        rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, sum_comm, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by simp [Fin.consEquiv, sum_add_distrib, ← sum_coe_sort S, mul_comm]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, this, (mem_filter.1 hj).2]
      exact (Nat.mul_le_mul_right _ (Nat.add_le_add first hu)).trans_eq (by simp; ring)
    · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      generalize (P (Fin.tail x)).rootMultiplicity (x 0).1 = k
      simp only [P, Polynomial.sum_comp, Polynomial.finsetSum_coeff, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, Fin.tail]
      exact sum_congr rfl fun _ _ => by ring

/-- **Schwartz–Zippel with multiplicities.** -/
theorem sum_order_mul_card_le [Fintype σ] [DecidableEq σ] (hp : p ≠ 0) (S : Finset R) (m : (σ → R) → ℕ)
    (hm : ∀ a : σ → R, (∀ i, a i ∈ S) → p.VanishesToOrder a (m a)) :
    (∑ a ∈ piFinset fun _ => S, m a) * #S ≤ p.totalDegree * #S ^ Fintype.card σ := by
  have π := (Fintype.equivFin σ).symm
  obtain ⟨s, hs, u, hu, h⟩ := exists_derivatives S p.support (support_nonempty.2 hp) (p.coeff ·)
    (fun _ => mem_support_iff.1) (fun s i => s (π i)) fun s _ t _ h => Finsupp.ext (π.surjective.forall.2 (congrFun h))
  refine le_trans (Nat.mul_le_mul_right _ ?_)
    (hu.trans (Nat.mul_le_mul_right _ ((π.sum_comp s).trans_le (sum_le_totalDegree hs))))
  have : ∑ x : Fin (Fintype.card σ) → S, m (fun i => x (π.symm i)) = ∑ a ∈ piFinset fun _ => S, m a :=
    sum_nbij (fun x i => x (π.symm i)) (by simp) (fun x _ y _ h => _root_.funext fun i => by simpa using congrFun h (π i))
      (fun a ha => ⟨fun i => ⟨a (π i), mem_piFinset.1 ha _⟩, by simp⟩) fun _ _ => rfl
  refine this.ge.trans (sum_le_sum fun x _ => ?_)
  refine (hm _ (fun i => (x _).2) (Finsupp.equivFunOnFinite.symm fun i => u x (π.symm i)) ?_).trans_eq
    ((Finsupp.sum_id_eq_sum _).trans (π.symm.sum_comp (u x)))
  simpa only [mem_support_iff, coeff_taylor, ← π.prod_comp, Finsupp.coe_equivFunOnFinite_symm, π.symm_apply_apply] using h x

end MvPolynomial
