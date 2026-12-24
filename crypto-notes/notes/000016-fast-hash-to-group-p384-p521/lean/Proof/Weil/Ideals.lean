import Proof.Weil.Defs
import Mathlib.RingTheory.Ideal.Operations

/-! # Ideals of points in the coordinate ring of a short Weierstrass curve -/
namespace HashToGroup.Proof.Weil.Div
open NistP Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate nonZeroDivisors

variable {K : Type*} [Field K] {a b : K}

abbrev CR (a b : K) := (short a b).CoordinateRing

noncomputable def cub (a b : K) : K[X] := X ^ 3 + C a * X + C b

noncomputable def eta (a b : K) : CR a b := mk (short a b) Y

noncomputable def fn (a b : K) (U V : K[X]) : CR a b :=
  algebraMap K[X] (CR a b) U + algebraMap K[X] (CR a b) V * eta a b

theorem alg_eq (U : K[X]) : algebraMap K[X] (CR a b) U = mk (short a b) (C U) := rfl

theorem poly_eq : (short a b).polynomial = Y ^ 2 - C (cub a b) := by
  simp [Affine.polynomial, short, cub]

theorem eta_sq : eta a b ^ 2 = algebraMap K[X] (CR a b) (cub a b) := by
  rw [alg_eq, eta, ← map_pow, ← sub_eq_zero, ← map_sub, ← poly_eq]
  exact AdjoinRoot.mk_self

theorem fn_smul (U V : K[X]) : fn a b U V = U • (1 : CR a b) + V • mk (short a b) Y := by
  simp [fn, eta, Algebra.smul_def]

theorem fn_eq_zero {U V : K[X]} (h : fn a b U V = 0) : U = 0 ∧ V = 0 :=
  smul_basis_eq_zero (fn_smul U V ▸ h)

theorem fn_inj {U V U' V' : K[X]} (h : fn a b U V = fn a b U' V') : U = U' ∧ V = V' := by
  have : fn a b (U - U') (V - V') = 0 := by
    simp only [fn, map_sub] at h ⊢; linear_combination h
  simpa [sub_eq_zero] using fn_eq_zero this

theorem exists_fn (f : CR a b) : ∃ U V, fn a b U V = f := by
  obtain ⟨U, V, h⟩ := exists_smul_basis_eq f
  exact ⟨U, V, (fn_smul U V).trans h⟩

theorem fn_mul_conj (U V : K[X]) :
    fn a b U V * fn a b U (-V) = algebraMap K[X] (CR a b) (U ^ 2 - cub a b * V ^ 2) := by
  simp only [fn, map_sub, map_mul, map_pow, map_neg, ← eta_sq]; ring

theorem fn_C_mul (l : K) (U V : K[X]) :
    fn a b (C l * U) (C l * V) = algebraMap K[X] (CR a b) (C l) * fn a b U V := by
  simp only [fn, map_mul]; ring

/-- Units are constants. -/
theorem unit_const {u : CR a b} (hu : IsUnit u) : ∃ l : K, l ≠ 0 ∧ u = algebraMap K[X] (CR a b) (C l) := by
  obtain ⟨U, V, rfl⟩ := exists_fn u
  have h1 : IsUnit (Algebra.norm K[X] (fn a b U V)) := hu.map _
  have h2 := degree_eq_zero_of_isUnit h1
  rw [fn_smul, degree_norm_smul_basis] at h2
  have hV : V = 0 := by
    by_contra hV
    have h3 : (2 • V.degree + 3 : WithBot ℕ) ≤ 0 := h2 ▸ le_max_right _ _
    rw [degree_eq_natDegree hV] at h3
    have : (2 * V.natDegree + 3 : ℕ) ≤ 0 := by
      have e : (2 • (V.natDegree : WithBot ℕ) + 3 : WithBot ℕ) = ((2 * V.natDegree + 3 : ℕ) : WithBot ℕ) := by
        push_cast; rw [two_nsmul, two_mul]
      rw [e] at h3; exact_mod_cast h3
    omega
  subst hV
  have hU0 : U ≠ 0 := by
    rintro rfl
    exact hu.ne_zero (by simp [fn])
  have hU : U.natDegree = 0 := by
    have h3 : (2 • U.degree : WithBot ℕ) ≤ 0 := h2 ▸ le_max_left _ _
    rw [degree_eq_natDegree hU0] at h3
    have e : (2 • (U.natDegree : WithBot ℕ) : WithBot ℕ) = ((2 * U.natDegree : ℕ) : WithBot ℕ) := by
      push_cast; rw [two_nsmul, two_mul]
    rw [e] at h3
    have : 2 * U.natDegree ≤ 0 := by exact_mod_cast h3
    omega
  refine ⟨U.coeff 0, ?_, ?_⟩
  · intro h; apply hU0; rw [eq_C_of_natDegree_eq_zero hU, h, C_0]
  · rw [← eq_C_of_natDegree_eq_zero hU]; simp [fn]

/-- A homomorphism out of the coordinate ring. -/
noncomputable def hom {S : Type*} [CommRing S] (i : K[X] →+* S) (r : S) (h : r ^ 2 = i (cub a b)) :
    CR a b →+* S :=
  AdjoinRoot.lift i r (by rw [poly_eq]; simp [eval₂_sub, eval₂_pow, h])

theorem hom_alg {S : Type*} [CommRing S] (i : K[X] →+* S) (r : S) (h : r ^ 2 = i (cub a b)) (U : K[X]) :
    hom i r h (algebraMap K[X] (CR a b) U) = i U := by
  rw [alg_eq, hom, AdjoinRoot.lift_mk, eval₂_C]

theorem hom_eta {S : Type*} [CommRing S] (i : K[X] →+* S) (r : S) (h : r ^ 2 = i (cub a b)) :
    hom i r h (eta a b) = r := by
  rw [eta, hom, AdjoinRoot.lift_mk, eval₂_X]

theorem hom_fn {S : Type*} [CommRing S] (i : K[X] →+* S) (r : S) (h : r ^ 2 = i (cub a b)) (U V : K[X]) :
    hom i r h (fn a b U V) = i U + i V * r := by
  rw [fn, map_add, map_mul, hom_alg, hom_alg, hom_eta]

/-- The ideal of a finite point, and the unit ideal at infinity. -/
noncomputable def pid : Pt a b → Ideal (CR a b)
  | .zero => ⊤
  | .some x y _ => XYIdeal (short a b) x (C y)

theorem xy_eq (x y : K) : XYIdeal (short a b) x (C y) =
    Ideal.span {algebraMap K[X] (CR a b) (X - C x), eta a b - algebraMap K[X] (CR a b) (C y)} := by
  rw [XYIdeal, YClass, map_sub]; rfl

theorem pid_aff {P : Pt a b} {x y : K} (h : IsAff P x y) : pid P =
    Ideal.span {algebraMap K[X] (CR a b) (X - C x), eta a b - algebraMap K[X] (CR a b) (C y)} := by
  obtain ⟨h, rfl⟩ := h
  exact xy_eq x y

theorem pid_maximal {P : Pt a b} (h : P ≠ 0) : (pid P).IsMaximal := by
  obtain ⟨x, y, hn, rfl⟩ := exists_isAff h
  have e : (((short a b).polynomial).eval (C y)).eval x = 0 := hn.1
  exact Ideal.Quotient.maximal_of_isField _
    ((quotientXYIdealEquiv e).toMulEquiv.isField (Field.toIsField K))

theorem ev_aux {P : Pt a b} {x y : K} (h : IsAff P x y) : y ^ 2 = evalRingHom x (cub a b) := by
  simp [cub, h.eqn]

theorem pid_eq_ker {P : Pt a b} {x y : K} (h : IsAff P x y) :
    pid P = RingHom.ker (hom (evalRingHom x) y (ev_aux h)) := by
  refine (pid_maximal h.ne_zero).eq_of_le (RingHom.ker_ne_top _) ?_
  rw [pid_aff h, Ideal.span_le]
  rintro z (rfl | rfl)
  · rw [SetLike.mem_coe, RingHom.mem_ker, hom_alg]; simp
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hom_alg, hom_eta]; simp

theorem fn_mem_pid {P : Pt a b} {x y : K} (h : IsAff P x y) (U V : K[X]) :
    fn a b U V ∈ pid P ↔ U.eval x + V.eval x * y = 0 := by
  rw [pid_eq_ker h, RingHom.mem_ker, hom_fn]; rfl

theorem eq_of_pid_le {P Q : Pt a b} (hP : P ≠ 0) (h : pid Q ≤ pid P) (hQ : Q ≠ 0) : Q = P := by
  obtain ⟨x, y, hP⟩ := exists_isAff hP
  obtain ⟨x', y', hQ⟩ := exists_isAff hQ
  have h1 := (fn_mem_pid hP (X - C x') 0).1 (h ((fn_mem_pid hQ _ _).2 (by simp)))
  have h2 := (fn_mem_pid hP (- C y') 1).1 (h ((fn_mem_pid hQ _ _).2 (by simp)))
  simp at h1 h2
  have hx : x' = x := by linear_combination -h1
  have hy : y' = y := by linear_combination -h2
  subst hx hy
  exact hQ.point_eq hP

theorem neg_mul_pid {P : Pt a b} {x y : K} (h : IsAff P x y) :
    pid (-P) * pid P = Ideal.span {algebraMap K[X] (CR a b) (X - C x)} := by
  obtain ⟨h, rfl⟩ := h
  exact XYIdeal_neg_mul h

theorem xcl_ne (x : K) : algebraMap K[X] (CR a b) (X - C x) ≠ 0 := XClass_ne_zero (W' := short a b) x

theorem pid_cancel {P : Pt a b} (hP : P ≠ 0) {I J : Ideal (CR a b)} (h : pid P * I = pid P * J) : I = J := by
  obtain ⟨x, y, hP⟩ := exists_isAff hP
  rw [← Ideal.span_singleton_mul_right_inj (xcl_ne x), ← neg_mul_pid hP, mul_assoc, mul_assoc, h]

theorem pid_dvd {P : Pt a b} (hP : P ≠ 0) {I : Ideal (CR a b)} (h : I ≤ pid P) : ∃ J, I = pid P * J := by
  obtain ⟨x, y, hA⟩ := exists_isAff hP
  set c := algebraMap K[X] (CR a b) (X - C x)
  have h1 : pid (-P) * I ≤ Ideal.span {c} := neg_mul_pid hA ▸ Ideal.mul_mono_right h
  have h2 : pid (-P) * I = Ideal.span {c} * (Submodule.comap (LinearMap.lsmul _ _ c) (pid (-P) * I)) := by
    rw [Ideal.eq_span_singleton_mul]
    refine ⟨fun z hz => ?_, fun z hz => hz⟩
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 (h1 hz)
    exact ⟨w, by simpa [mul_comm] using hz, mul_comm _ _⟩
  exact ⟨_, pid_cancel hA.neg.ne_zero (by rw [← mul_assoc, neg_mul_pid hA]; exact h2)⟩

theorem prod_le_pid {P : Pt a b} (hP : P ≠ 0) {D : Multiset (Pt a b)} (hD : 0 ∉ D) :
    (D.map pid).prod ≤ pid P ↔ P ∈ D := by
  rw [(pid_maximal hP).isPrime.multiset_prod_map_le]
  refine ⟨fun ⟨Q, hQ, h⟩ => ?_, fun h => ⟨P, h, le_rfl⟩⟩
  exact eq_of_pid_le hP h (fun e => hD (e ▸ hQ)) ▸ hQ

theorem prod_inj {D E : Multiset (Pt a b)} (hD : 0 ∉ D) (hE : 0 ∉ E)
    (h : (D.map pid).prod = (E.map pid).prod) : D = E := by
  classical
  induction D using Multiset.induction_on generalizing E with
  | empty =>
    by_contra hne
    obtain ⟨Q, hQ⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hne)
    have hQ0 : Q ≠ 0 := fun e => hE (e ▸ hQ)
    have := (prod_le_pid hQ0 hD).1 (h ▸ (prod_le_pid hQ0 hE).2 hQ)
    simp at this
  | cons P D ih =>
    have hP0 : P ≠ 0 := fun e => hD (e ▸ Multiset.mem_cons_self _ _)
    have hPE : P ∈ E := (prod_le_pid hP0 hE).1 (h ▸ (prod_le_pid hP0 hD).2 (Multiset.mem_cons_self _ _))
    obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem hPE
    simp only [Multiset.map_cons, Multiset.prod_cons] at h
    rw [ih (fun m => hD (Multiset.mem_cons_of_mem m)) (fun m => hE (Multiset.mem_cons_of_mem m))
      (pid_cancel hP0 h)]

theorem factor {E : Multiset (Pt a b)} (hE : 0 ∉ E) {I J : Ideal (CR a b)} (h : I * J = (E.map pid).prod) :
    ∃ D : Multiset (Pt a b), 0 ∉ D ∧ I = (D.map pid).prod := by
  induction E using Multiset.induction_on generalizing I J with
  | empty =>
    refine ⟨0, by simp, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Ideal.one_eq_top] at h ⊢
    exact top_le_iff.1 (h ▸ Ideal.mul_le_left)
  | cons P E ih =>
    have hP0 : P ≠ 0 := fun e => hE (e ▸ Multiset.mem_cons_self _ _)
    have hE' : (0 : Pt a b) ∉ E := fun m => hE (Multiset.mem_cons_of_mem m)
    simp only [Multiset.map_cons, Multiset.prod_cons] at h
    have hle : I * J ≤ pid P := h ▸ Ideal.mul_le_left
    rcases (pid_maximal hP0).isPrime.mul_le.1 hle with h1 | h1
    · obtain ⟨I', rfl⟩ := pid_dvd hP0 h1
      obtain ⟨D, hD, e⟩ := ih hE' (pid_cancel hP0 ((mul_assoc _ _ _).symm.trans h))
      refine ⟨P ::ₘ D, ?_, by simp [e]⟩
      simp only [Multiset.mem_cons, not_or]
      exact ⟨hP0.symm, hD⟩
    · obtain ⟨J', rfl⟩ := pid_dvd hP0 h1
      exact ih hE' (pid_cancel hP0 ((mul_left_comm _ _ _).trans h))

theorem pid_ne_bot (P : Pt a b) : pid P ≠ ⊥ := by
  by_cases h : P = 0
  · subst h; exact top_ne_bot
  · obtain ⟨x, y, hA⟩ := exists_isAff h
    intro e
    have : algebraMap K[X] (CR a b) (X - C x) ∈ pid P := pid_aff hA ▸ Ideal.subset_span (by simp)
    rw [e] at this
    exact xcl_ne x this

theorem prod_ne_bot (D : Multiset (Pt a b)) : (D.map pid).prod ≠ ⊥ := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons P D ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (pid_ne_bot P) ih

/-- The invertible fractional ideal of a point. -/
noncomputable def pun : Pt a b → (FractionalIdeal (CR a b)⁰ (short a b).FunctionField)ˣ
  | .zero => 1
  | .some _ _ h => XYIdeal' (W := short a b) h

theorem pun_coe (P : Pt a b) : (pun P : FractionalIdeal (CR a b)⁰ (short a b).FunctionField) = pid P := by
  cases P with
  | zero => simp [pun, pid]
  | some x y h => rfl

theorem prod_pun_coe (D : Multiset (Pt a b)) :
    (((D.map pun).prod : (FractionalIdeal (CR a b)⁰ (short a b).FunctionField)ˣ) :
      FractionalIdeal (CR a b)⁰ (short a b).FunctionField) = ((D.map pid).prod : Ideal (CR a b)) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons P D ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Units.val_mul, FractionalIdeal.coeIdeal_mul, ih, pun_coe]

variable [DecidableEq K]

theorem toClass_pun (P : Pt a b) :
    Point.toClass P = Additive.ofMul (ClassGroup.mk (short a b).FunctionField (pun P)) := by
  cases P with
  | zero => simp only [pun, map_one]; rfl
  | some x y h => rfl

theorem toClass_sum (D : Multiset (Pt a b)) :
    Point.toClass D.sum = Additive.ofMul (ClassGroup.mk (short a b).FunctionField (D.map pun).prod) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons P D ih =>
    simp only [Multiset.sum_cons, map_add, Multiset.map_cons, Multiset.prod_cons, map_mul, ofMul_mul, ih,
      toClass_pun]

theorem sum_eq_zero_iff (D : Multiset (Pt a b)) :
    D.sum = 0 ↔ ∃ f : CR a b, f ≠ 0 ∧ (D.map pid).prod = Ideal.span {f} := by
  rw [← Point.toClass_eq_zero, toClass_sum, ← ClassGroup.mk_eq_one_of_coe_ideal (prod_pun_coe D)]
  rfl

end HashToGroup.Proof.Weil.Div
