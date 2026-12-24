import Mathlib
/-! List recovery of multiplicity codes: root count, vanishing orders inverted, interpolation, lattice counts,
volume formula Phi, and kernel-checked certificates. The root count follows Kopparty, and the interpolation
extends that of Dao, Kominers and Thaler (ePrint 2026/2056, Appendix G) to symbols with derivatives. -/
open Polynomial Finset
namespace MultiplicityRecovery

/-- first-order Taylor expansion modulo t^2. -/
lemma taylor1 {A σ : Type*} [CommRing A] [Fintype σ] [DecidableEq σ] (x δ : σ → A) (t : A)
    (h : ∀ i, t ∣ δ i) (Q : MvPolynomial σ A) :
    t ^ 2 ∣ MvPolynomial.eval (x + δ) Q - MvPolynomial.eval x Q
      - ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i Q) * δ i := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := dvd_add hp hq
    simp only [map_add, add_mul, sum_add_distrib]
    convert this using 1; ring
  | mul_X p n hp =>
    have hs : t ∣ ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i p) * δ i :=
      dvd_sum fun i _ => (h i).mul_left _
    have h2 : t ^ 2 ∣ δ n * ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i p) * δ i := by
      rw [pow_two]; exact mul_dvd_mul (h n) hs
    have := dvd_add (hp.mul_left (x n + δ n)) h2
    have e : ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i (p * MvPolynomial.X n)) * δ i
        = x n * ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i p) * δ i
          + MvPolynomial.eval x p * δ n := by
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        sum_add_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · rw [sum_eq_single n]
        · simp
        · intro b _ hb; simp [MvPolynomial.pderiv_X_of_ne hb.symm]
        · simp
    rw [e]
    simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply]
    convert this using 1; ring

variable {K : Type*} [Field K]

lemma pow_dvd_iff (ξ : K) (m : ℕ) (h : K[X]) :
    (X - C ξ) ^ m ∣ h ↔ ∀ d < m, (hasseDeriv d h).eval ξ = 0 := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff, ← taylor_apply]
  simp only [taylor_coeff]

lemma hasse_hasse (ξ : K) (d i : ℕ) (h : K[X]) :
    (hasseDeriv d (hasseDeriv i h)).eval ξ
      = ((d + i).choose d : K) * (hasseDeriv (d + i) h).eval ξ := by
  have := LinearMap.congr_fun (hasseDeriv_comp (R := K) d i) h
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [this]; simp

/-- the jet substitution Y_i := f^[i]. -/
noncomputable def jet (s : ℕ) (f : K[X]) : Fin s → K[X] := fun i => hasseDeriv i f

/-- P_Q(f) = Q(X, f, f^[1], ..., f^[s-1]). -/
noncomputable def sub {s : ℕ} (Q : MvPolynomial (Fin s) K[X]) (f : K[X]) : K[X] :=
  MvPolynomial.eval (jet s f) Q

/-- uniqueness step: two roots with equal jets of order ≤ j at a nonsingular ξ coincide. -/
theorem unique_lift {s k : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p] (hk : k ≤ p)
    (Q : MvPolynomial (Fin s) K[X]) (j : Fin s) (hj : ∀ i ∈ Q.vars, i ≤ j)
    (f g : K[X]) (hf : f.degree < k) (hg : g.degree < k) (rf : sub Q f = 0) (rg : sub Q g = 0)
    (ξ : K) (hS : (sub (MvPolynomial.pderiv j Q) g).eval ξ ≠ 0)
    (hjet : ∀ i ≤ j.val, (hasseDeriv i f).eval ξ = (hasseDeriv i g).eval ξ) : f = g := by
  set δ := f - g with hδ
  have key : ∀ n, n < k → (hasseDeriv n δ).eval ξ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    by_cases hnj : n ≤ j.val
    · simp [hδ, hjet n hnj]
    obtain ⟨e, he⟩ : ∃ e, n = (e + 1) + j.val := ⟨n - j.val - 1, by omega⟩
    have hdiv : ∀ i m, m + i ≤ n → (X - C ξ) ^ m ∣ hasseDeriv i δ := by
      intro i m him
      rw [pow_dvd_iff]; intro d hd
      rw [hasse_hasse, ih (d + i) (by omega) (by omega), mul_zero]
    let δ' : Fin s → K[X] := fun i => if i ≤ j then hasseDeriv i δ else 0
    have h1 : ∀ i, (X - C ξ) ^ (e + 1) ∣ δ' i := by
      intro i; simp only [δ']; split_ifs with h
      · exact hdiv i _ (by have : i.val ≤ j.val := h; omega)
      · exact dvd_zero _
    have h2 := taylor1 (jet s g) δ' _ h1 Q
    have h3 : MvPolynomial.eval (jet s g + δ') Q = sub Q f := by
      apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
      intro i hi _
      simp [jet, δ', hj i hi, hδ]
    rw [h3, rf, show MvPolynomial.eval (jet s g) Q = 0 from rg, sub_zero, zero_sub, dvd_neg,
      ← pow_mul] at h2
    have h4 := (pow_dvd_pow _ (show e + 2 ≤ (e + 1) * 2 by omega)).trans h2
    rw [← add_sum_erase _ _ (mem_univ j), dvd_add_left] at h4
    · have h5 := (prime_X_sub_C ξ).pow_dvd_of_dvd_mul_left _ (by rw [dvd_iff_isRoot]; exact hS) h4
      simp only [δ', le_refl, ite_true] at h5
      have h6 := (pow_dvd_iff _ _ _).1 h5 (e + 1) (by omega)
      rw [hasse_hasse, ← he] at h6
      refine (mul_eq_zero.1 h6).resolve_left ?_
      rw [CharP.cast_eq_zero_iff K p]
      intro hd
      have hp : p.Prime := Fact.out
      have : p ∣ n.factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (show e + 1 ≤ n by omega), mul_assoc]
        exact hd.mul_right _
      have := hp.dvd_factorial.1 this
      omega
    · refine dvd_sum fun i hi => Dvd.dvd.mul_left ?_ _
      simp only [δ']; split_ifs with h
      · have h7 : i.val < j.val := lt_of_le_of_ne h (fun hh => (mem_erase.1 hi).1 (Fin.ext hh))
        exact hdiv i _ (by omega)
      · exact dvd_zero _
  have hd := (pow_dvd_iff ξ k δ).2 key
  have hlt : δ.degree < k := (degree_sub_le _ _).trans_lt (max_lt hf hg)
  have := eq_zero_of_dvd_of_degree_lt hd (by rwa [degree_pow, degree_X_sub_C, nsmul_one])
  exact sub_eq_zero.1 this

/-- support condition: monomials X^a Y^b with |b| ≤ l and a + (k-1)|b| ≤ D. -/
def Supp {s : ℕ} (k l D : ℕ) (Q : MvPolynomial (Fin s) K[X]) : Prop :=
  ∀ b, Q.coeff b ≠ 0 → ∑ i, b i ≤ l ∧ (Q.coeff b).natDegree + (k - 1) * ∑ i, b i ≤ D

lemma natDegree_sub_le' {s k l D : ℕ} {Q : MvPolynomial (Fin s) K[X]} (h : Supp k l D Q)
    {f : K[X]} (hf : f.degree < k) : (sub Q f).natDegree ≤ D := by
  have hf' : f.natDegree ≤ k - 1 := by
    by_cases h0 : f = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).2 hf; omega
  unfold sub
  rw [MvPolynomial.eval_eq']
  apply natDegree_sum_le_of_forall_le
  intro b hb
  refine natDegree_mul_le.trans (le_trans ?_ (h b (MvPolynomial.mem_support_iff.1 hb)).2)
  gcongr
  refine (natDegree_prod_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => natDegree_pow_le.trans ?_
  rw [mul_comm]
  have := natDegree_hasseDeriv_le f i
  exact Nat.mul_le_mul_right _ (by simp only [jet]; omega)

lemma Supp.pderiv {s k l D : ℕ} {Q : MvPolynomial (Fin s) K[X]} (h : Supp k (l + 1) D Q)
    (j : Fin s) : Supp k l D (MvPolynomial.pderiv j Q) := by
  intro b hb
  rw [MvPolynomial.coeff_pderiv] at hb ⊢
  obtain ⟨h1, h2⟩ := h _ (left_ne_zero_of_mul hb)
  have e : ∑ i, (b + Finsupp.single j 1 : Fin s →₀ ℕ) i = ∑ i, b i + 1 := by
    simp [sum_add_distrib, Finsupp.single_apply]
  rw [e] at h1 h2
  refine ⟨by omega, le_trans ?_ h2⟩
  have : ((b j : K[X]) + 1) = C ((b j : K) + 1) := by simp
  rw [this]
  exact add_le_add (natDegree_mul_C_le _ _) (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- vanishing step: order μ at each of |A| points and D < |A| μ force P_Q(f) = 0. -/
theorem sub_eq_zero_of_vanish {s k l D μ : ℕ} {Q : MvPolynomial (Fin s) K[X]} (h : Supp k l D Q)
    {f : K[X]} (hf : f.degree < k) (A : Finset K) (hA : D < #A * μ)
    (hv : ∀ x ∈ A, (X - C x) ^ μ ∣ sub Q f) : sub Q f = 0 := by
  have hd : (∏ x ∈ A, (X - C x) ^ μ) ∣ sub Q f := by
    apply Finset.prod_dvd_of_coprime _ hv
    intro x _ y _ hxy
    exact (pairwise_coprime_X_sub_C Function.injective_id hxy).pow
  apply eq_zero_of_dvd_of_natDegree_lt hd
  rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow μ)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul]
  exact (natDegree_sub_le' h hf).trans_lt hA

variable [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
lemma eval_sub' {s : ℕ} (Q : MvPolynomial (Fin s) K[X]) (f : K[X]) (ξ : K) :
    (sub Q f).eval ξ = MvPolynomial.eval (fun i : Fin s => (hasseDeriv i f).eval ξ)
      (MvPolynomial.map (evalRingHom ξ) Q) := by
  unfold sub
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp, jet]

/-- nonsingular roots: at most 2(l+1)|K|^n when the Y-degree is at most l+1 (s = n+1). -/
theorem nonsingular {n k l D : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p] (hk : k ≤ p)
    (hD : 2 * D ≤ Fintype.card K)
    (Q : MvPolynomial (Fin (n + 1)) K[X]) (h : Supp k (l + 1) D Q) (j : Fin (n + 1))
    (hj : ∀ i ∈ Q.vars, i ≤ j) (R : Finset K[X])
    (hR : ∀ f ∈ R, f.degree < k ∧ sub Q f = 0 ∧ sub (MvPolynomial.pderiv j Q) f ≠ 0) :
    #R ≤ 2 * (l + 1) * Fintype.card K ^ n := by
  classical
  set q := Fintype.card K with hq
  have hq0 : 0 < q := Fintype.card_pos
  have hdc : #R * (q - D) ≤ #(univ : Finset K) * ((l + 1) * q ^ n) := by
    apply card_mul_le_card_mul (fun f ξ => (sub (MvPolynomial.pderiv j Q) f).eval ξ ≠ 0)
    · intro f hf
      obtain ⟨h1, _, h3⟩ := hR f hf
      have hz : #{ξ : K | ¬ (sub (MvPolynomial.pderiv j Q) f).eval ξ ≠ 0} ≤ D := by
        refine le_trans (card_le_degree_of_subset_roots ?_) (natDegree_sub_le' (h.pderiv j) h1)
        intro x hx
        simp only [Finset.filter_val, Multiset.mem_filter] at hx
        rw [mem_roots h3]
        simpa using hx.2
      have := card_filter_add_card_filter_not (s := (univ : Finset K))
        (fun ξ => (sub (MvPolynomial.pderiv j Q) f).eval ξ ≠ 0)
      rw [card_univ] at this
      simp only [bipartiteAbove]
      omega
    · intro ξ _
      by_cases h0 : MvPolynomial.map (evalRingHom ξ) Q = 0
      · refine le_trans (le_of_eq (card_eq_zero.2 ?_)) (Nat.zero_le _)
        rw [eq_empty_iff_forall_notMem]
        intro f hf
        rw [mem_bipartiteBelow, eval_sub', ← MvPolynomial.pderiv_map, h0] at hf
        simp at hf
      have sz := MvPolynomial.schwartz_zippel_totalDegree h0 (univ : Finset K)
      have td : (MvPolynomial.map (evalRingHom ξ) Q).totalDegree ≤ l + 1 := by
        apply Finset.sup_le
        intro b hb
        have := (h b (MvPolynomial.mem_support_iff.1 (MvPolynomial.support_map_subset _ _ hb))).1
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      set Z := #{f ∈ Fintype.piFinset fun _ : Fin (n + 1) ↦ (univ : Finset K) |
        MvPolynomial.eval f (MvPolynomial.map (evalRingHom ξ) Q) = 0} with hZ
      have hZle : Z ≤ (l + 1) * q ^ n := by
        rw [card_univ, ← hq, div_le_div_iff₀ (by positivity) (by positivity)] at sz
        have : Z * q ≤ (MvPolynomial.map (evalRingHom ξ) Q).totalDegree * q ^ (n + 1) := by
          exact_mod_cast sz
        apply Nat.le_of_mul_le_mul_right _ hq0
        calc Z * q ≤ (l + 1) * q ^ (n + 1) := this.trans (Nat.mul_le_mul_right _ td)
          _ = _ := by ring
      refine le_trans ?_ hZle
      apply card_le_card_of_injOn (fun f (i : Fin (n + 1)) => (hasseDeriv i f).eval ξ)
      · intro f hf
        have hf' := (mem_bipartiteBelow _).1 (mem_coe.1 hf)
        simp only [coe_filter, Set.mem_ofPred_eq]
        rw [← eval_sub', (hR f hf'.1).2.1]
        simp
      · intro f hf g hg hfg
        have hf' := (mem_bipartiteBelow _).1 (mem_coe.1 hf)
        have hg' := (mem_bipartiteBelow _).1 (mem_coe.1 hg)
        exact unique_lift p hk Q j hj f g (hR f hf'.1).1 (hR g hg'.1).1 (hR f hf'.1).2.1
          (hR g hg'.1).2.1 ξ hg'.2 fun i hi => congrFun hfg ⟨i, by omega⟩
  rw [card_univ, ← hq] at hdc
  apply Nat.le_of_mul_le_mul_right _ hq0
  calc #R * q ≤ #R * (2 * (q - D)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (#R * (q - D)) := by ring
    _ ≤ 2 * (q * ((l + 1) * q ^ n)) := Nat.mul_le_mul_left _ hdc
    _ = _ := by ring

/-- **Root count.** K finite of characteristic p, k ≤ p, l < p, 2D ≤ |K|, Q ≠ 0 in s = n+1 jet
variables with support |b| ≤ l, a+(k-1)|b| ≤ D. Then at most l(l+1)|K|^(s-1) polynomials f of
degree < k satisfy Q(X,f,f^[1],..,f^[s-1]) = 0. (K = F_(p^2): L = l(l+1) p^(2(s-1)).) -/
theorem root_count {n k D : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p] (hk : k ≤ p)
    (hD : 2 * D ≤ Fintype.card K) : ∀ (l : ℕ), l < p →
    ∀ (Q : MvPolynomial (Fin (n + 1)) K[X]), Q ≠ 0 → Supp k l D Q → ∀ (R : Finset K[X]),
    (∀ f ∈ R, f.degree < k ∧ sub Q f = 0) → #R ≤ l * (l + 1) * Fintype.card K ^ n := by
  classical
  have hconst : ∀ (Q : MvPolynomial (Fin (n + 1)) K[X]), Q ≠ 0 → Q.vars = ∅ →
      ∀ f, sub Q f ≠ 0 := by
    intro Q hQ hv f
    have : Q = MvPolynomial.C (Q.coeff 0) := by
      apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
      rw [MvPolynomial.totalDegree_eq_zero_iff]
      intro m hm x
      exact MvPolynomial.mem_support_notMem_vars_zero hm (by simp [hv])
    intro h0
    rw [this] at h0 hQ
    simp only [sub, MvPolynomial.eval_C] at h0
    exact hQ (by rw [h0, map_zero])
  have hE : ∀ (Q : MvPolynomial (Fin (n + 1)) K[X]), Q ≠ 0 → Q.vars = ∅ → ∀ (R : Finset K[X]),
      (∀ f ∈ R, f.degree < k ∧ sub Q f = 0) → #R = 0 := fun Q hQ hv R hR =>
    card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun f hf => hconst Q hQ hv f (hR f hf).2)
  intro l
  induction l with
  | zero =>
    intro _ Q hQ h R hR
    rw [hE Q hQ _ R hR]; · simp
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨b, hb, hib⟩ := (MvPolynomial.mem_vars_iff_mem_support i).1 hi
    have := (h b (MvPolynomial.mem_support_iff.1 hb)).1
    have h2 := single_le_sum (f := fun i => b i) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := Finsupp.mem_support_iff.1 hib
    omega
  | succ l ih =>
    intro hl Q hQ h R hR
    rcases Q.vars.eq_empty_or_nonempty with hv | hv
    · rw [hE Q hQ hv R hR]; exact Nat.zero_le _
    set j := Q.vars.max' hv
    have hS : MvPolynomial.pderiv j Q ≠ 0 := by
      obtain ⟨b, hb, hib⟩ := (MvPolynomial.mem_vars_iff_mem_support j).1 (Q.vars.max'_mem hv)
      have hb' := MvPolynomial.mem_support_iff.1 hb
      have h1 := (h b hb').1
      have h2 := single_le_sum (f := fun i => b i) (fun _ _ => Nat.zero_le _) (mem_univ j)
      have h3 := Finsupp.mem_support_iff.1 hib
      have e : b - Finsupp.single j 1 + Finsupp.single j 1 = b :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
      intro h0
      have := MvPolynomial.coeff_pderiv (i := j) Q (b - Finsupp.single j 1)
      rw [h0, e] at this
      simp only [AddMonoidAlgebra.coeff_zero] at this
      rcases mul_eq_zero.1 this.symm with h4 | h4
      · exact hb' h4
      · have h5 : (((b - Finsupp.single j 1 : Fin (n + 1) →₀ ℕ) j + 1 : ℕ) : K[X]) = 0 := by
          exact_mod_cast h4
        rw [CharP.cast_eq_zero_iff K[X] p] at h5
        have := Nat.le_of_dvd (Nat.succ_pos _) h5
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at this
        omega
    have a1 := ih (by omega) _ hS (h.pderiv j) {f ∈ R | sub (MvPolynomial.pderiv j Q) f = 0}
      (fun f hf => ⟨(hR f (mem_filter.1 hf).1).1, (mem_filter.1 hf).2⟩)
    have a2 := nonsingular p hk hD Q h j (fun i hi => Q.vars.le_max' i hi)
      {f ∈ R | ¬ sub (MvPolynomial.pderiv j Q) f = 0}
      (fun f hf => ⟨(hR f (mem_filter.1 hf).1).1, (hR f (mem_filter.1 hf).1).2, (mem_filter.1 hf).2⟩)
    rw [← card_filter_add_card_filter_not (s := R) (fun f => sub (MvPolynomial.pderiv j Q) f = 0)]
    calc _ ≤ _ := add_le_add a1 a2
      _ = _ := by ring

/-! ### Interpolation -/
section interp
variable {K : Type*} [Field K]

lemma bern (x u n : ℕ) : x ^ (n + 1) + (n + 1) * u * x ^ n ≤ (x + u) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc _ ≤ (x ^ (n + 1) + (n + 1) * u * x ^ n) * (x + u) := by
          have : (x ^ (n + 1) + (n + 1) * u * x ^ n) * (x + u)
            = x ^ (n + 1 + 1) + (n + 1 + 1) * u * x ^ (n + 1) + (n + 1) * u * u * x ^ n := by ring
          omega
      _ ≤ _ := by rw [pow_succ (x + u) (n + 1)]; exact Nat.mul_le_mul_right _ ih

lemma tele (u S n : ℕ) : ∀ T R : ℕ,
    ∑ t ∈ range T, (if u * t ≤ R then (n + 1) * u * (R - u * t + S) ^ n else 0)
      ≤ (R + S + u) ^ (n + 1)
  | 0, R => by simp
  | T+1, R => by
    rw [sum_range_succ']
    simp only [mul_zero, zero_le, ite_true, Nat.sub_zero]
    refine le_trans (Nat.add_le_add_right ?_ _) (bern (R + S) u n)
    by_cases h : u ≤ R
    · have := tele u S n T (R - u)
      rw [show R - u + S + u = R + S by omega] at this
      refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
      rw [mul_add, mul_one]
      have e : (u * t + u ≤ R) ↔ (u * t ≤ R - u) := by omega
      rw [show R - (u * t + u) = R - u - u * t by omega]
      simp only [e]
    · rw [sum_eq_zero]; · exact Nat.zero_le _
      intro t _
      rw [mul_add, mul_one, ite_eq_right (by omega)]

/-- lattice points of a simplex: #{b : u·b ≤ R} · n! ∏u ≤ (R + ∑u)^n. -/
theorem simplex : ∀ (n : ℕ) (u : Fin n → ℕ) (R : ℕ) (B : Finset (Fin n → ℕ)),
    (∀ b ∈ B, ∑ i, u i * b i ≤ R) → #B * (n.factorial * ∏ i, u i) ≤ (R + ∑ i, u i) ^ n
  | 0, _, _, B, _ => by simpa using card_le_univ B
  | n+1, u, R, B, h => by
    rw [card_eq_sum_card_fiberwise (f := fun b => b 0) (t := range (B.sup (fun b => b 0) + 1))
      (fun b hb => by
        simp only [coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (le_sup (f := fun b => b 0) hb)), sum_mul, Fin.sum_univ_succ,
      show R + (u 0 + ∑ i : Fin n, u i.succ) = R + ∑ i : Fin n, u i.succ + u 0 by ring]
    refine le_trans (sum_le_sum fun t _ => ?_) (tele (u 0) (∑ i : Fin n, u i.succ) n _ R)
    split_ifs with ht
    · have ih := simplex n (Fin.tail u) (R - u 0 * t) (({b ∈ B | b 0 = t} : Finset _).image Fin.tail)
        (by
          intro c hc
          obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
          have := h b (mem_filter.1 hb).1
          rw [Fin.sum_univ_succ, (mem_filter.1 hb).2] at this
          simp only [Fin.tail]; omega)
      rw [card_image_of_injOn] at ih
      · rw [Fin.prod_univ_succ, Nat.factorial_succ]
        calc _ = (n + 1) * u 0 * (#{b ∈ B | b 0 = t} * (n.factorial * ∏ i, Fin.tail u i)) := by
              simp only [Fin.tail]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ ih
      · intro a ha b hb hab
        simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
        rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, ha.2, hb.2]
        exact congrArg _ hab
    · rw [card_eq_zero.2]; · simp
      rw [eq_empty_iff_forall_notMem]
      intro b hb
      have := h b (mem_filter.1 hb).1
      rw [Fin.sum_univ_succ, (mem_filter.1 hb).2] at this
      omega

/-- weights of the list-recovery theorem. -/
def v (m s j : ℕ) : ℕ := if j < m then m + s - 1 - 2 * j else 0
def om (j0 j : ℕ) : ℕ := j - j0
def dot {s : ℕ} (w : ℕ → ℕ) (b : Fin s →₀ ℕ) : ℕ := ∑ i : Fin s, w i * b i

lemma dot_add {s : ℕ} (w : ℕ → ℕ) (b c : Fin s →₀ ℕ) : dot w (b + c) = dot w b + dot w c := by
  simp [dot, mul_add, sum_add_distrib]

/-- the killed monomials T^a Z^b (a + v·b < μ, om·b ≤ W + a): the injection and the count. -/
theorem kill_count (m s j0 μ W : ℕ) (hμ : 0 < μ) (B : Finset (ℕ × (Fin s →₀ ℕ)))
    (h : ∀ c ∈ B, c.1 + dot (v m s) c.2 < μ ∧ dot (om j0) c.2 ≤ W + c.1) :
    #B * ((s + 1).factorial * ∏ i : Fin s, (v m s i + om j0 i))
      ≤ (μ + W + ∑ i : Fin s, (v m s i + om j0 i)) ^ (s + 1) := by
  have := simplex (s + 1) (Fin.cons 1 fun i : Fin s => v m s i + om j0 i) (μ + W - 1)
    (B.image fun c => Fin.cons (c.1 + W - dot (om j0) c.2) c.2) (by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := h c hc
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_mul, sum_add_distrib]
      simp only [dot] at h1 h2 ⊢
      omega)
  rw [card_image_of_injOn] at this
  · simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] at this
    rwa [← add_assoc, show μ + W - 1 + 1 = μ + W by omega] at this
  · intro a ha b hb hab
    have h2 : a.2 = b.2 := by
      ext i; simpa using congrFun hab i.succ
    have h1 := congrFun hab 0
    simp only [Fin.cons_zero, h2] at h1
    have h3 := (h a ha).2; have := (h b hb).2
    rw [h2] at h3
    exact Prod.ext (by omega) h2

lemma u_pos {m s j0 : ℕ} (hj : j0 < m) (i : Fin s) : 0 < v m s i + om j0 i := by
  have := i.2
  unfold v om; split_ifs <;> omega

theorem kill_finite (m s j0 μ W : ℕ) (hμ : 0 < μ) (hj : j0 < m) :
    {c : ℕ × (Fin s →₀ ℕ) | c.1 + dot (v m s) c.2 < μ ∧ dot (om j0) c.2 ≤ W + c.1}.Finite := by
  by_contra hinf
  obtain ⟨B, hB, hc⟩ := Set.Infinite.exists_subset_card_eq hinf
    ((μ + W + ∑ i : Fin s, (v m s i + om j0 i)) ^ (s + 1) + 1)
  have := kill_count m s j0 μ W hμ B (fun c hc => hB hc)
  have hp : 0 < (s + 1).factorial * ∏ i : Fin s, (v m s i + om j0 i) :=
    Nat.mul_pos (Nat.factorial_pos _) (prod_pos fun i _ => u_pos hj i)
  have := (Nat.le_mul_of_pos_right _ hp).trans this
  omega

/-- binomial expansion step: constants c with c_i = 1 and
∑_{i≤j<s} c_j C(e,j) = 0 for m ≤ e ≤ m+s-2-i. -/
theorem exists_coeffs (m s i : ℕ) (him : i < m) (his : i < s)
    (hch : ∀ n : ℕ, 0 < n → n ≤ m + s - 2 → (n : K) ≠ 0) :
    ∃ c : ℕ → K, c i = 1 ∧ ∀ e, m ≤ e → e < m + s - 1 - i →
      ∑ j ∈ Ico i s, c j * (e.choose j : K) = 0 := by
  classical
  set S : Finset ℕ := range i ∪ Ico m (m + s - 1 - i) with hS
  set P : Polynomial K := ∏ a ∈ S, (Polynomial.X - Polynomial.C (a : K)) with hP
  have hdeg : P.natDegree < s := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    have : #S ≤ _ := card_union_le (range i) (Ico m (m + s - 1 - i))
    simp only [card_range, Nat.card_Ico] at this
    omega
  have hzero : ∀ a ∈ S, P.eval (a : K) = 0 := by
    intro a ha
    rw [hP, Polynomial.eval_prod]
    exact prod_eq_zero ha (by simp)
  have hi : P.eval (i : K) ≠ 0 := by
    rw [hP, Polynomial.eval_prod, prod_ne_zero_iff]
    intro a ha
    simp only [hS, mem_union, mem_range, mem_Ico] at ha
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rcases ha with h | h
    · have := hch (i - a) (by omega) (by omega)
      rwa [Nat.cast_sub h.le] at this
    · have := hch (a - i) (by omega) (by omega)
      rw [Nat.cast_sub (by omega)] at this
      intro h0; apply this; linear_combination -h0
  set D : ℕ → K := fun j => (fwdDiff (1 : K))^[j] P.eval 0 with hD
  have hlow : ∀ j ≤ i, D j = if j = i then P.eval (i : K) else 0 := by
    intro j hj
    simp only [hD, fwdDiff_iter_eq_sum_shift, zero_add, nsmul_eq_mul, mul_one]
    rw [sum_range_succ, sum_eq_zero]
    · split_ifs with h
      · simp [h]
      · rw [hzero j (by simp [hS]; omega)]; simp
    · intro k hk
      rw [mem_range] at hk
      rw [hzero k (by simp [hS]; omega)]; simp
  have hhigh : ∀ j, s ≤ j → D j = 0 := by
    intro j hj
    simp only [hD]
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)]; rfl
  refine ⟨fun j => D j / P.eval (i : K), by simp [hlow i le_rfl, hi], ?_⟩
  intro e h1 h2
  have he := shift_eq_sum_fwdDiff_iter (1 : K) P.eval e 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at he
  rw [hzero e (by simp [hS]; omega)] at he
  have : ∑ j ∈ Ico i s, D j * (e.choose j : K) = ∑ k ∈ range (e + 1), (e.choose k : K) * D k := by
    rw [sum_subset (s₂ := range (e + s + 1)), sum_subset (s₁ := range (e + 1)) (s₂ := range (e + s + 1))]
    · exact sum_congr rfl fun _ _ => mul_comm _ _
    · intro x; simp; omega
    · intro x _ hx
      rw [Nat.choose_eq_zero_of_lt (by simpa using hx)]; simp
    · intro x; simp; omega
    · intro x _ hx
      simp only [mem_Ico, not_and_or, not_le, not_lt] at hx
      rcases hx with hx | hx
      · rw [hlow x hx.le, ite_eq_right hx.ne]; simp
      · rw [hhigh x hx]; simp
  have h3 : ∑ j ∈ Ico i s, D j * (e.choose j : K) = 0 := by rw [this]; exact he.symm
  calc _ = (∑ j ∈ Ico i s, D j * (e.choose j : K)) / P.eval (i : K) := by
        rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h3, zero_div]

/-- Vanishing orders, inverted: g^[i] = ∑_{j ≥ i} c'_ij T^(j-i) Z_j with T^(v_j) ∣ Z_j. -/
theorem inverted (m s : ℕ) (hch : ∀ n : ℕ, 0 < n → n ≤ m + s - 2 → (n : K) ≠ 0) :
    ∃ c' : Fin s → Fin s → K, (∀ i j, j < i → c' i j = 0) ∧ ∀ g : K[X], X ^ m ∣ g →
      ∃ Z : Fin s → K[X], (∀ j : Fin s, X ^ v m s j ∣ Z j) ∧
        ∀ i : Fin s, hasseDeriv i g = ∑ j, C (c' i j) * X ^ (j.val - i.val) * Z j := by
  classical
  have hrow : ∀ i : Fin s, ∃ c : Fin s → K, c i = 1 ∧ (∀ j, j < i → c j = 0) ∧
      ∀ g : K[X], X ^ m ∣ g →
        X ^ (i.val + v m s i) ∣ ∑ j, C (c j) * (X ^ j.val * hasseDeriv j g) := by
    intro i
    by_cases him : i.val < m
    · obtain ⟨c, h1, h2⟩ := exists_coeffs (K := K) m s i him i.2 hch
      refine ⟨fun j => if i ≤ j then c j else 0, by simp [h1], fun j hj => by simp [hj], ?_⟩
      intro g hg
      rw [X_pow_dvd_iff] at hg ⊢
      intro e he
      have hi := i.2
      simp only [v, him, ite_true] at he
      have : (∑ j : Fin s, C (if i ≤ j then c j else 0) * (X ^ j.val * hasseDeriv j g)).coeff e
          = (∑ j ∈ Ico i.val s, c j * (e.choose j : K)) * g.coeff e := by
        rw [finsetSum_coeff, sum_mul]
        have e1 : ∀ j : Fin s,
            (C (if i ≤ j then c j else 0) * (X ^ j.val * hasseDeriv j g)).coeff e
            = (fun j : ℕ => if i.val ≤ j then c j * (e.choose j : K) * g.coeff e else 0) j := by
          intro j
          rw [coeff_C_mul, coeff_X_pow_mul']
          simp only [Fin.le_def]
          split_ifs with h h'
          · rw [hasseDeriv_coeff, Nat.sub_add_cancel h']; ring
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          · simp
          · simp
        rw [sum_congr rfl fun j _ => e1 j, Fin.sum_univ_eq_sum_range
          (fun j : ℕ => if i.val ≤ j then c j * (e.choose j : K) * g.coeff e else 0) s,
          ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext x; simp [and_comm]
      rw [this]
      by_cases h : e < m
      · rw [hg _ h, mul_zero]
      · rw [h2 _ (by omega) (by omega), zero_mul]
    · refine ⟨Pi.single i 1, by simp, fun j hj => by simp [hj.ne], fun g _ => ?_⟩
      rw [sum_eq_single i]
      · simp [v, him]
      · intro b _ hb; simp [hb]
      · simp
  choose c h1 h2 h3 using hrow
  let M : Matrix (Fin s) (Fin s) K := Matrix.of c
  have htri : M.BlockTriangular id := fun i j h => h2 i j h
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_upperTriangular htri]; simp [M, h1]
  let _ : Invertible M := Matrix.invertibleOfIsUnitDet M (by simp [hdet])
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular htri
  refine ⟨fun i j => M⁻¹ i j, fun i j h => hinv h, fun g hg => ?_⟩
  choose w hw using fun i => h3 i g hg
  refine ⟨fun j => X ^ v m s j * w j, fun j => dvd_mul_right _ _, fun i => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero i.val (X_ne_zero (R := K)))
  have e1 : ∀ j : Fin s, X ^ i.val * (C (M⁻¹ i j) * X ^ (j.val - i.val) * (X ^ v m s j * w j))
      = ∑ t, C (M⁻¹ i j * M j t) * (X ^ t.val * hasseDeriv t g) := by
    intro j
    by_cases h : j < i
    · have h0 : M⁻¹ i j = 0 := hinv h
      simp only [h0, map_zero, zero_mul, mul_zero, sum_const_zero]
    · have : i.val ≤ j.val := not_lt.1 h
      simp only [map_mul, mul_assoc, ← mul_sum, M, Matrix.of_apply]
      rw [hw j]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
      rw [show j.val - i.val = d by omega, pow_add]
      generalize (X : K[X]) ^ v m s j = V
      rw [hd]; ring
  rw [mul_sum, sum_congr rfl fun j _ => e1 j, sum_comm]
  simp only [← sum_mul, ← map_sum, ← Matrix.mul_apply, Matrix.inv_mul_of_invertible]
  rw [sum_eq_single i]
  · simp
  · intro b _ hb; simp [Matrix.one_apply_ne hb.symm]
  · simp

/-- only monomials T^a Z^b with om·b ≤ w + a occur. -/
def G {s : ℕ} (j0 w : ℕ) (P : MvPolynomial (Fin s) K[X]) : Prop :=
  ∀ b, X ^ (dot (om j0) b - w) ∣ P.coeff b

lemma G.mono {s j0 w w' : ℕ} {P : MvPolynomial (Fin s) K[X]} (h : G j0 w P) (hw : w ≤ w') :
    G j0 w' P := fun b => (pow_dvd_pow _ (by omega)).trans (h b)

lemma G.mul {s j0 w w' : ℕ} {P P' : MvPolynomial (Fin s) K[X]} (h : G j0 w P) (h' : G j0 w' P') :
    G j0 (w + w') (P * P') := by
  intro b
  rw [MvPolynomial.coeff_mul]
  refine dvd_sum fun c hc => ?_
  have := mul_dvd_mul (h c.1) (h' c.2)
  rw [← pow_add] at this
  refine (pow_dvd_pow _ ?_).trans this
  rw [← mem_antidiagonal.1 hc, dot_add]; omega

lemma G.C {s j0 : ℕ} (a : K[X]) : G j0 0 (MvPolynomial.C a : MvPolynomial (Fin s) K[X]) := by
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · simp [← h, dot]
  · exact dvd_zero _

lemma G.sum {s j0 w : ℕ} {ι : Type*} (S : Finset ι) (P : ι → MvPolynomial (Fin s) K[X])
    (h : ∀ i ∈ S, G j0 w (P i)) : G j0 w (∑ i ∈ S, P i) := by
  intro b
  rw [MvPolynomial.coeff_sum]
  exact dvd_sum fun i hi => h i hi b

lemma G.pow {s j0 w : ℕ} {P : MvPolynomial (Fin s) K[X]} (h : G j0 w P) :
    ∀ n, G j0 (w * n) (P ^ n)
  | 0 => by simpa using G.C (1 : K[X])
  | n+1 => by rw [pow_succ, mul_add, mul_one]; exact (G.pow h n).mul h

lemma G.prod {s j0 : ℕ} {ι : Type*} (S : Finset ι) (w : ι → ℕ) (P : ι → MvPolynomial (Fin s) K[X])
    (h : ∀ i, G j0 (w i) (P i)) : G j0 (∑ i ∈ S, w i) (∏ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using G.C (1 : K[X])
  | insert a S ha ih => rw [sum_insert ha, prod_insert ha]; exact (h a).mul ih

/-- local change of variables at (x, y): X = T + x, Y_i = y^[i] + ∑ c'_ij T^(j-i) Z_j. -/
noncomputable def Ysub {s : ℕ} (c' : Fin s → Fin s → K) (y : K[X]) (i : Fin s) :
    MvPolynomial (Fin s) K[X] :=
  MvPolynomial.C (hasseDeriv i y) +
    ∑ j, MvPolynomial.monomial (Finsupp.single j 1) (C (c' i j) * X ^ (j.val - i.val))

noncomputable def loc {s : ℕ} (c' : Fin s → Fin s → K) (x : K) (y : K[X]) :
    MvPolynomial (Fin s) K[X] →+* MvPolynomial (Fin s) K[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (taylorAlgHom x : K[X] →+* K[X])) (Ysub c' y)

lemma G_Ysub {s : ℕ} (j0 : ℕ) (c' : Fin s → Fin s → K) (y : K[X]) (i : Fin s) :
    G j0 (om j0 i) (Ysub c' y i) := by
  intro b
  rw [Ysub, MvPolynomial.coeff_add]
  refine dvd_add ((G.C _).mono (Nat.zero_le _) b) (G.sum _ _ (fun j _ => ?_) b)
  intro b
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h
  · refine Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
    have : dot (om j0) b = om j0 j := by
      simp [← h, dot, Finsupp.single_apply]
    rw [this]; unfold om; omega
  · exact dvd_zero _

lemma G_loc {s : ℕ} (j0 : ℕ) (c' : Fin s → Fin s → K) (x : K) (y : K[X]) (b : Fin s →₀ ℕ)
    (a : K[X]) : G j0 (dot (om j0) b) (loc c' x y (MvPolynomial.monomial b a)) := by
  rw [loc, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have := (G.C (s := s) (j0 := j0) (taylor x a)).mul
    (G.prod univ _ _ (fun i => (G_Ysub j0 c' y i).pow (b i)))
  rw [zero_add] at this
  exact this

lemma taylor_hasse (x : K) (i : ℕ) (f : K[X]) :
    taylor x (hasseDeriv i f) = hasseDeriv i (taylor x f) := by
  ext d
  rw [taylor_coeff, hasse_hasse, hasseDeriv_coeff, taylor_coeff, Nat.choose_symm_add]

lemma eval_loc {s : ℕ} (c' : Fin s → Fin s → K) (x : K) (y f : K[X]) (Z : Fin s → K[X])
    (hZ : ∀ i : Fin s, hasseDeriv i (taylor x f - y) = ∑ j, C (c' i j) * X ^ (j.val - i.val) * Z j)
    (Q : MvPolynomial (Fin s) K[X]) :
    MvPolynomial.eval Z (loc c' x y Q) = taylor x (sub Q f) := by
  unfold sub
  induction Q using MvPolynomial.induction_on with
  | C a => simp [loc]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, MvPolynomial.eval_X, taylor_mul]
    congr 1
    have := hZ n
    rw [map_sub, sub_eq_iff_eq_add'] at this
    rw [jet, taylor_hasse, this]
    simp [loc, Ysub, MvPolynomial.eval_monomial]

lemma dvd_eval {s μ : ℕ} (w : ℕ → ℕ) (P : MvPolynomial (Fin s) K[X]) (Z : Fin s → K[X])
    (hZ : ∀ j : Fin s, X ^ w j ∣ Z j) (hP : ∀ b, X ^ (μ - dot w b) ∣ P.coeff b) :
    X ^ μ ∣ MvPolynomial.eval Z P := by
  rw [MvPolynomial.eval_eq']
  refine dvd_sum fun b _ => ?_
  have h1 : (X : K[X]) ^ dot w b ∣ ∏ i, Z i ^ b i := by
    rw [dot, ← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun i _ => by rw [pow_mul]; exact pow_dvd_pow_of_dvd (hZ i) _
  have := mul_dvd_mul (hP b) h1
  rw [← pow_add] at this
  exact (pow_dvd_pow _ (by omega)).trans this

/-- symbol of the multiplicity code at x: the first m Hasse derivatives. -/
noncomputable def sym (m : ℕ) (f : K[X]) (x : K) : Fin m → K := fun j => (hasseDeriv j f).eval x

/-- **Interpolation step.** -/
theorem interpolate (m s j0 μ W k l : ℕ) (hk : 2 ≤ k) (hμ : 0 < μ) (hj : j0 < m)
    (hch : ∀ n : ℕ, 0 < n → n ≤ m + s - 2 → (n : K) ≠ 0)
    (M : Finset (ℕ × (Fin s →₀ ℕ)))
    (hM : ∀ c ∈ M, c.1 + (k - 1) * ∑ i, c.2 i ≤ l * (k - 1) ∧ dot (om j0) c.2 ≤ W)
    (P : Finset (K × (Fin m → K)))
    (hbig : #P * (μ + W + ∑ i : Fin s, (v m s i + om j0 i)) ^ (s + 1)
      < #M * ((s + 1).factorial * ∏ i : Fin s, (v m s i + om j0 i))) :
    ∃ Q : MvPolynomial (Fin s) K[X], Q ≠ 0 ∧ Supp k l (l * (k - 1)) Q ∧
      ∀ f x, (x, sym m f x) ∈ P → (X - C x) ^ μ ∣ sub Q f := by
  classical
  obtain ⟨c', -, hc'⟩ := inverted (K := K) m s hch
  set B := (kill_finite m s j0 μ W hμ hj).toFinset with hB
  have hBc := kill_count m s j0 μ W hμ B
    (fun c hc => ((kill_finite m s j0 μ W hμ hj).mem_toFinset).1 hc)
  have hlt : #P * #B < #M := by
    apply Nat.lt_of_mul_lt_mul_right (a := (s + 1).factorial * ∏ i : Fin s, (v m s i + om j0 i))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hBc).trans_lt hbig
  let yp : (Fin m → K) → K[X] := fun y => ∑ j : Fin m, monomial j (y j)
  let A : Matrix (P × B) M K := fun r c =>
    ((loc c' r.1.1.1 (yp r.1.1.2) (MvPolynomial.monomial c.1.2 (X ^ c.1.1))).coeff r.2.1.2).coeff r.2.1.1
  have hker : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hlt
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hq
  set Q : MvPolynomial (Fin s) K[X] :=
    ∑ c : M, MvPolynomial.monomial c.1.2 (C (q c) * X ^ c.1.1) with hQ
  have hco : ∀ a b, (Q.coeff b).coeff a = ∑ c : M, if c.1 = (a, b) then q c else 0 := by
    intro a b
    rw [hQ, MvPolynomial.coeff_sum, finsetSum_coeff]
    refine sum_congr rfl fun c _ => ?_
    rw [MvPolynomial.coeff_monomial]
    by_cases h2 : c.1.2 = b <;> by_cases h1 : c.1.1 = a <;>
      simp [h1, h2, Prod.ext_iff, coeff_X_pow, @eq_comm _ a]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro h0
    apply hq0
    funext c
    have := hco c.1.1 c.1.2
    rw [h0, sum_eq_single c] at this
    · simpa using this.symm
    · intro d _ hd; rw [ite_eq_right]; exact fun h => hd (Subtype.ext h)
    · simp
  · intro b hb
    have := hco (Q.coeff b).natDegree b
    have h1 : (Q.coeff b).coeff (Q.coeff b).natDegree ≠ 0 := leadingCoeff_ne_zero.2 hb
    rw [this] at h1
    obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero h1
    have h2 : c.1 = ((Q.coeff b).natDegree, b) := by
      by_contra h; exact hc (ite_eq_right h)
    have h3 := (hM _ c.2).1
    rw [h2] at h3
    refine ⟨?_, h3⟩
    apply Nat.le_of_mul_le_mul_left (c := k - 1) _ (by omega)
    rw [mul_comm (k - 1) l]
    exact le_trans (Nat.le_add_left _ _) h3
  · intro f x hx
    have hg : X ^ m ∣ taylor x f - yp (sym m f x) := by
      rw [X_pow_dvd_iff]
      intro d hd
      rw [coeff_sub, taylor_coeff, finsetSum_coeff, sum_eq_single ⟨d, hd⟩]
      · simp [sym]
      · intro b _ hb; rw [coeff_monomial, ite_eq_right]; exact fun h => hb (Fin.ext h)
      · simp
    obtain ⟨Z, hZ1, hZ2⟩ := hc' _ hg
    rw [X_sub_C_pow_dvd_iff, ← taylor_apply, ← eval_loc c' x _ f Z hZ2]
    apply dvd_eval (v m s) _ _ hZ1
    intro b
    rw [X_pow_dvd_iff]
    intro a ha
    by_cases hw : dot (om j0) b ≤ W + a
    · have hmem : (a, b) ∈ B :=
        ((kill_finite m s j0 μ W hμ hj).mem_toFinset).2 ⟨by simp only; omega, hw⟩
      have := congrFun hq (⟨_, hx⟩, ⟨_, hmem⟩)
      simp only [Matrix.mulVec, dotProduct, A, Pi.zero_apply] at this
      rw [← this, hQ, map_sum, MvPolynomial.coeff_sum, finsetSum_coeff]
      refine sum_congr rfl fun c _ => ?_
      rw [← MvPolynomial.C_mul_monomial, map_mul,
        show loc c' x (yp (sym m f x)) (MvPolynomial.C (C (q c))) = MvPolynomial.C (C (q c)) by
          simp [loc], MvPolynomial.coeff_C_mul, coeff_C_mul, mul_comm]
    · have hG : G j0 W (loc c' x (yp (sym m f x)) Q) := by
        rw [hQ, map_sum]
        exact G.sum _ _ fun c _ => (G_loc j0 c' x _ _ _).mono (hM _ c.2).2
      exact X_pow_dvd_iff.1 (hG b) a (by omega)
end interp

/-- **List recovery, lattice-point form, over a field K with 2D ≤ |K|.** -/
theorem list_recovery_field (p : ℕ) [Fact p.Prime] [CharP K p] (m n j0 μ W k l A : ℕ)
    (hk2 : 2 ≤ k) (hk : k ≤ p) (hms : m + (n + 1) - 2 < p) (hj : j0 < m) (hl : l < p)
    (hD : 2 * (l * (k - 1)) ≤ Fintype.card K) (hμ : l * (k - 1) < A * μ)
    (M : Finset (ℕ × (Fin (n + 1) →₀ ℕ)))
    (hM : ∀ c ∈ M, c.1 + (k - 1) * ∑ i, c.2 i ≤ l * (k - 1) ∧ dot (om j0) c.2 ≤ W)
    (P : Finset (K × (Fin m → K)))
    (hbig : #P * (μ + W + ∑ i : Fin (n + 1), (v m (n + 1) i + om j0 i)) ^ (n + 2)
      < #M * ((n + 2).factorial * ∏ i : Fin (n + 1), (v m (n + 1) i + om j0 i)))
    (R : Finset K[X])
    (hR : ∀ f ∈ R, f.degree < k ∧ A ≤ #{x : K | (x, sym m f x) ∈ P}) :
    #R ≤ l * (l + 1) * Fintype.card K ^ n := by
  obtain ⟨Q, h0, hS, hv⟩ := interpolate m (n + 1) j0 μ W k l hk2
    (Nat.pos_of_ne_zero (by rintro rfl; simp at hμ)) hj (fun a h0 h1 h => by
      rw [CharP.cast_eq_zero_iff K p] at h
      have := Nat.le_of_dvd h0 h
      omega) M hM P hbig
  refine root_count p hk hD l hl Q h0 hS R fun f hf => ⟨(hR f hf).1, ?_⟩
  exact sub_eq_zero_of_vanish hS (hR f hf).1 _
    (hμ.trans_le (Nat.mul_le_mul_right _ (hR f hf).2)) fun x hx => hv f x (mem_filter.1 hx).2

/-- **List recovery, lattice-point form, over F_p (L = l(l+1)p^(2(s-1)), s = n+1).**
M is any set of admissible monomials; #M is bounded below by a volume in volume_bound / list_recovery. -/
theorem list_recovery_Fp (p : ℕ) [Fact p.Prime] (m n j0 μ W k l A N : ℕ)
    (hk2 : 2 ≤ k) (hk : k ≤ p) (hms : m + (n + 1) - 2 < p) (hj : j0 < m) (hl : l < p)
    (hD : 2 * (l * (k - 1)) ≤ p ^ 2) (hμ : l * (k - 1) < A * μ)
    (M : Finset (ℕ × (Fin (n + 1) →₀ ℕ)))
    (hM : ∀ c ∈ M, c.1 + (k - 1) * ∑ i, c.2 i ≤ l * (k - 1) ∧ dot (om j0) c.2 ≤ W)
    (hbig : N * (μ + W + ∑ i : Fin (n + 1), (v m (n + 1) i + om j0 i)) ^ (n + 2)
      < #M * ((n + 2).factorial * ∏ i : Fin (n + 1), (v m (n + 1) i + om j0 i)))
    (P : Finset (ZMod p × (Fin m → ZMod p))) (hP : #P ≤ N)
    (R : Finset (ZMod p)[X])
    (hR : ∀ f ∈ R, f.degree < k ∧ A ≤ #{x : ZMod p | (x, sym m f x) ∈ P}) :
    #R ≤ l * (l + 1) * p ^ (2 * n) := by
  classical
  let _ : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by norm_num)]
  let φ := algebraMap (ZMod p) (GaloisField p 2)
  have := list_recovery_field (K := GaloisField p 2) p m n j0 μ W k l A hk2 hk hms hj hl (by rwa [hc]) hμ M hM
    (P.image fun c => (φ c.1, fun j => φ (c.2 j)))
    ((Nat.mul_le_mul_right _ (card_image_le.trans hP)).trans_lt hbig) (R.image (Polynomial.map φ))
    (by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
      refine ⟨by rw [degree_map]; exact (hR f hf).1, (hR f hf).2.trans ?_⟩
      apply card_le_card_of_injOn φ _ φ.injective.injOn
      intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      refine mem_image.2 ⟨_, hx, Prod.ext rfl (funext fun j => ?_)⟩
      have : hasseDeriv j (f.map φ) = (hasseDeriv j f).map φ := by
        ext d; simp [hasseDeriv_coeff]
      simp only [sym, this, eval_map, eval₂_at_apply])
  rwa [card_image_of_injective _ (map_injective φ φ.injective), hc, ← pow_mul] at this

/-! ### The volume bound with the cap W (B-spline formula) -/
lemma hasDerivAt_pos_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * (max x 0) ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [max_eq_right h.le, zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy), zero_pow (by omega)]
  · subst h
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Filter.Tendsto (fun y : ℝ => (max y 0) ^ (n + 1)) (nhdsWithin 0 {0}ᶜ)
        (nhds ((max (0 : ℝ) 0) ^ (n + 1))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    simp only [max_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add, sub_zero] at hc ⊢
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    rcases le_total y 0 with h | h
    · simp [max_eq_right h]
    · rw [max_eq_left h, smul_eq_mul]; field_simp; ring
  · rw [max_eq_left h.le]
    refine (hasDerivAt_pow (n + 2) x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

noncomputable def den (j0 s i : ℕ) : ℝ :=
  (om j0 i : ℝ) ^ 2 * ∏ j ∈ (range s).erase i, ((om j0 i : ℝ) - om j0 j)

noncomputable def U (j0 s : ℕ) (l W : ℝ) : ℝ :=
  l ^ (s + 1) - ∑ i ∈ Ico (j0 + 1) s, (max (om j0 i * l - W) 0) ^ (s + 1) / den j0 s i

lemma om_ne {j0 i j : ℕ} (hi : j0 < i) (h : j ≠ i) : (om j0 i : ℝ) - om j0 j ≠ 0 := by
  rw [sub_ne_zero, Ne, Nat.cast_inj]; unfold om; omega

lemma den_succ {j0 s i : ℕ} (h : i < s) :
    den j0 (s + 1) i = den j0 s i * ((om j0 i : ℝ) - om j0 s) := by
  unfold den
  rw [range_add_one, erase_insert_of_ne h.ne', prod_insert (by simp)]; ring

lemma U_deriv (j0 s : ℕ) (l W t : ℝ) :
    HasDerivAt (fun t : ℝ => U j0 (s + 1) (l - t) (W - om j0 s * t))
      (-(((s + 2 : ℕ) : ℝ) * U j0 s (l - t) (W - om j0 s * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => (l - t) ^ (s + 2)) (((s + 2 : ℕ) : ℝ) * (l - t) ^ (s + 1) * (-1)) t :=
    (hasDerivAt_pow (s + 2) (l - t)).comp t ((hasDerivAt_id t).const_sub l)
  have h2 : ∀ i ∈ Ico (j0 + 1) (s + 1), HasDerivAt
      (fun t : ℝ => (max (om j0 i * (l - t) - (W - om j0 s * t)) 0) ^ (s + 2) / den j0 (s + 1) i)
      (((s + 2 : ℕ) : ℝ) * (max (om j0 i * (l - t) - (W - om j0 s * t)) 0) ^ (s + 1)
        * (om j0 i * (-1) - (-(om j0 s * 1))) / den j0 (s + 1) i) t := by
    intro i _
    exact ((hasDerivAt_pos_pow s _).comp t ((((hasDerivAt_id t).const_sub l).const_mul _).sub
      (((hasDerivAt_id t).const_mul _).const_sub W))).div_const _
  have h3 := h1.fun_sub (HasDerivAt.fun_sum h2)
  refine h3.congr_deriv ?_
  unfold U
  rw [← sum_subset (s₁ := Ico (j0 + 1) s) (Ico_subset_Ico_right (Nat.le_succ s)), mul_sub, mul_sum,
    neg_sub, sub_eq_add_neg, ← sum_neg_distrib, add_comm, mul_neg_one, ← sub_eq_add_neg]
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    have := om_ne (j0 := j0) (i := i) (j := s) hi.1 hi.2.ne'
    rw [den_succ hi.2, show (om j0 i : ℝ) * (-1) - (-(om j0 s * 1)) = -((om j0 i : ℝ) - om j0 s) by ring,
      mul_neg, neg_div, neg_neg, mul_div_mul_right _ _ this, mul_div_assoc]
  · intro i h h'
    simp only [mem_Ico] at h h'
    rw [show i = s by omega]; simp

lemma U_l_zero (j0 s : ℕ) {W : ℝ} (hW : 0 ≤ W) : U j0 s 0 W = 0 := by
  unfold U
  rw [sum_eq_zero]; · simp
  intro i _
  rw [max_eq_right (by linarith)]; simp

lemma U_W_zero (j0 s : ℕ) (hs : j0 < s) {l : ℝ} (hl : 0 ≤ l) : U j0 (s + 1) l 0 = 0 := by
  have hinj : Set.InjOn (fun i => (om j0 i : ℝ)) (Ico (j0 + 1) (s + 1) : Finset ℕ) := by
    intro i hi j _ h
    by_contra hne
    exact om_ne (j0 := j0) (mem_Ico.1 (mem_coe.1 hi)).1 (Ne.symm hne) (sub_eq_zero.2 h)
  have hc : #(Ico (j0 + 1) (s + 1)) = (s - j0 - 1) + 1 := by rw [Nat.card_Ico]; omega
  have := Lagrange.coeff_eq_sum hinj (P := X ^ (s - j0 - 1))
    (by rw [degree_X_pow, hc]; exact_mod_cast Nat.lt_succ_self _)
  rw [hc, Nat.add_sub_cancel, coeff_X_pow_self] at this
  unfold U
  rw [sub_eq_zero, ← mul_one (l ^ (s + 1 + 1)), this, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Ico] at hi
  have hpos : (0 : ℝ) < om j0 i := by rw [Nat.cast_pos]; unfold om; omega
  have hsplit : (range (s + 1)).erase i = range (j0 + 1) ∪ (Ico (j0 + 1) (s + 1)).erase i := by
    ext x; simp; omega
  have hz : ∏ j ∈ range (j0 + 1), ((om j0 i : ℝ) - om j0 j) = (om j0 i : ℝ) ^ (j0 + 1) := by
    rw [prod_congr rfl (g := fun _ => (om j0 i : ℝ))]; · simp
    intro j hj
    rw [mem_range] at hj
    rw [show om j0 j = 0 by unfold om; omega]; simp
  rw [den, hsplit, prod_union (by rw [disjoint_left]; intro x; simp; omega), hz, sub_zero,
    max_eq_left (by positivity), mul_pow, eval_pow, eval_X,
    show (om j0 i : ℝ) ^ (s + 1 + 1) = (om j0 i : ℝ) ^ 2 * (om j0 i : ℝ) ^ (j0 + 1)
      * (om j0 i : ℝ) ^ (s - j0 - 1) by rw [← pow_add, ← pow_add]; congr 1; omega,
    ← mul_assoc, mul_assoc _ _ (l ^ (s + 1 + 1)), mul_div_mul_left _ _ (by positivity)]
  ring

/-- lattice points ≥ volume for {a + κ|b| ≤ κ l, om·b ≤ W}. -/
theorem volume_bound (j0 κ : ℕ) : ∀ (s : ℕ) (l W : ℝ), 0 ≤ l → 0 ≤ W →
    ∃ B : Finset (ℕ × (Fin s → ℕ)),
      (∀ c ∈ B, (c.1 : ℝ) + κ * ∑ i, (c.2 i : ℝ) ≤ κ * l ∧ ∑ i : Fin s, (om j0 i : ℝ) * c.2 i ≤ W) ∧
      κ * U j0 s l W ≤ #B * ((s + 1).factorial : ℝ)
  | 0, l, W, hl, hW => by
    refine ⟨range (⌊κ * l⌋₊ + 1) ×ˢ univ, ?_, ?_⟩
    · intro c hc
      have h := mem_range.1 (mem_product.1 hc).1
      have : (c.1 : ℝ) ≤ κ * l := (Nat.le_floor_iff (by positivity)).1 (by omega)
      simpa [hW] using this
    · simpa [U] using (Nat.lt_floor_add_one (κ * l)).le
  | s+1, l, W, hl, hW => by
    obtain ⟨T, hT0, hTl, hTW, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ T ≤ l ∧ om j0 s * T ≤ W ∧
        U j0 (s + 1) (l - T) (W - om j0 s * T) = 0 := by
      by_cases h : om j0 s * l ≤ W
      · exact ⟨l, hl, le_rfl, h, by rw [sub_self]; exact U_l_zero _ _ (by linarith)⟩
      · have hpos : (0 : ℝ) < om j0 s := by
          rcases (Nat.cast_nonneg (α := ℝ) (om j0 s)).eq_or_lt with h0 | h0
          · rw [← h0, zero_mul] at h; exact absurd hW h
          · exact h0
        have hle : W / om j0 s ≤ l := by rw [div_le_iff₀ hpos]; linarith
        have e : om j0 s * (W / om j0 s) = W := by field_simp
        refine ⟨W / om j0 s, by positivity, hle, e.le, ?_⟩
        rw [e, sub_self]
        apply U_W_zero _ _ _ (by linarith)
        rw [Nat.cast_pos] at hpos; unfold om at hpos; omega
    set g : ℝ → ℝ := fun t => U j0 (s + 1) (l - t) (W - om j0 s * t) with hg
    have step : ∀ t : ℕ, ∃ B : Finset (ℕ × (Fin s → ℕ)), (t : ℝ) < T →
        (∀ c ∈ B, (c.1 : ℝ) + κ * ∑ i, (c.2 i : ℝ) ≤ κ * (l - t) ∧
          ∑ i : Fin s, (om j0 i : ℝ) * c.2 i ≤ W - om j0 s * t) ∧
        κ * (g (min (t : ℝ) T) - g (min ((t + 1 : ℕ) : ℝ) T)) ≤ #B * ((s + 2).factorial : ℝ) := by
      intro t
      by_cases ht : (t : ℝ) < T
      swap; · exact ⟨∅, fun h => absurd h ht⟩
      set b := min ((t + 1 : ℕ) : ℝ) T with hb
      have hb1 : b ≤ t + 1 := by rw [hb]; push_cast; exact min_le_left _ _
      have hb2 : b ≤ T := min_le_right _ _
      have hb3 : (t : ℝ) < b := by rw [hb]; push_cast; exact lt_min (by linarith) ht
      obtain ⟨ξ, ⟨x1, x2⟩, hξ⟩ := exists_hasDerivAt_eq_slope g _ hb3
        (fun x _ => (U_deriv j0 s l W x).continuousAt.continuousWithinAt)
        (fun x _ => U_deriv j0 s l W x)
      have ho : (0 : ℝ) ≤ om j0 s := Nat.cast_nonneg _
      have hk : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
      obtain ⟨B, h1, h2⟩ := volume_bound j0 κ s (l - ξ) (W - om j0 s * ξ) (by linarith)
        (by nlinarith)
      refine ⟨B, fun _ => ⟨fun c hc => ⟨(h1 c hc).1.trans (by nlinarith), (h1 c hc).2.trans (by nlinarith)⟩, ?_⟩⟩
      rw [min_eq_left ht.le]
      rw [eq_div_iff (by linarith)] at hξ
      have e : g t - g b = ((s + 2 : ℕ) : ℝ) * U j0 s (l - ξ) (W - om j0 s * ξ) * (b - t) := by
        linarith
      rw [e, Nat.factorial_succ (s + 1), Nat.cast_mul]
      calc _ = (((s + 2 : ℕ) : ℝ) * (b - t)) * (κ * U j0 s (l - ξ) (W - om j0 s * ξ)) := by ring
        _ ≤ (((s + 2 : ℕ) : ℝ) * (b - t)) * (#B * ((s + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        _ ≤ (((s + 2 : ℕ) : ℝ) * 1) * (#B * ((s + 1).factorial : ℝ)) := by
          gcongr; linarith
        _ = _ := by ring
    choose B hB using step
    refine ⟨((range ⌈T⌉₊).sigma fun t => B t).image (fun c => (c.2.1, Fin.snoc c.2.2 c.1)), ?_, ?_⟩
    · intro b hb
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
      rw [mem_sigma, mem_range] at hc
      obtain ⟨h1, h2⟩ := (hB _ (Nat.lt_ceil.1 hc.1)).1 _ hc.2
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
        Fin.val_last]
      constructor <;> linarith
    · rw [card_image_of_injective, card_sigma, Nat.cast_sum, sum_mul]
      · refine le_trans (le_of_eq ?_)
          (sum_le_sum fun t ht => (hB t (Nat.lt_ceil.1 (mem_range.1 ht))).2)
        rw [← mul_sum, sum_range_sub' (fun t : ℕ => g (min (t : ℝ) T)),
          min_eq_right (Nat.le_ceil T), Nat.cast_zero, min_eq_left hT0]
        simp only [hg, hT]; simp
      · rintro ⟨a, b, b'⟩ ⟨c, d, d'⟩ h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        simp only at h1 h2
        obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 h2
        subst h1; rfl

lemma den_closed (j0 e : ℕ) : ∀ d : ℕ, den j0 (j0 + 1 + e + 1 + d) (j0 + 1 + e)
    = (-1) ^ d * (((e + 1 : ℕ) : ℝ) ^ (j0 + 3) * e.factorial * d.factorial)
  | 0 => by
    have ho : om j0 (j0 + 1 + e) = e + 1 := by unfold om; omega
    unfold den
    rw [add_zero, range_add_one, erase_insert (by simp), prod_range_add, ho]
    have h1 : ∏ j ∈ range (j0 + 1), (((e + 1 : ℕ) : ℝ) - om j0 j) = ((e + 1 : ℕ) : ℝ) ^ (j0 + 1) := by
      rw [prod_congr rfl (g := fun _ => ((e + 1 : ℕ) : ℝ))]; · simp
      intro j hj
      rw [mem_range] at hj
      rw [show om j0 j = 0 by unfold om; omega]; simp
    have h2 : ∏ j ∈ range e, (((e + 1 : ℕ) : ℝ) - om j0 (j0 + 1 + j)) = e.factorial := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine prod_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show om j0 (j0 + 1 + j) = j + 1 by unfold om; omega, Nat.cast_sub hj.le]
      push_cast; ring
    rw [h1, h2]; simp; ring
  | d+1 => by
    rw [← add_assoc, den_succ (by omega), den_closed j0 e d,
      show om j0 (j0 + 1 + e) = e + 1 by unfold om; omega,
      show om j0 (j0 + 1 + e + 1 + d) = e + 2 + d by unfold om; omega, Nat.factorial_succ d]
    push_cast; ring

/-- Phi(x) = 1 - ∑_{x<i≤r} (-1)^(r-i) (i-x)^(s+1) / (i^(s+2-r) (i-1)! (r-i)!), r = s-1-j0,
written with i = e+1 and the positive part. -/
def Phi (s j0 : ℕ) (x : ℚ) : ℚ :=
  1 - ∑ e ∈ range (s - 1 - j0), (-1) ^ (s - 1 - j0 - (e + 1)) * (max (((e + 1 : ℕ) : ℚ) - x) 0) ^ (s + 1)
    / (((e + 1 : ℕ) : ℚ) ^ (s + 2 - (s - 1 - j0)) * e.factorial * (s - 1 - j0 - (e + 1)).factorial)

lemma U_eq_Phi (s j0 l W : ℕ) (hl : 0 < l) :
    U j0 s l W = (l : ℝ) ^ (s + 1) * (Phi s j0 (W / l) : ℚ) := by
  unfold U Phi
  rw [sum_Ico_eq_sum_range, show s - (j0 + 1) = s - 1 - j0 by omega]
  push_cast
  rw [mul_sub, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun e he => ?_
  rw [mem_range] at he
  have h := den_closed j0 e (s - 1 - j0 - (e + 1))
  rw [show j0 + 1 + e + 1 + (s - 1 - j0 - (e + 1)) = s by omega] at h
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hm : max (((e : ℝ) + 1) * l - W) 0 = l * max ((e : ℝ) + 1 - W / l) 0 := by
    rw [mul_max_of_nonneg _ _ hl'.le, mul_zero]; congr 1; field_simp
  rw [h, show om j0 (j0 + 1 + e) = e + 1 by unfold om; omega,
    show s + 2 - (s - 1 - j0) = j0 + 3 by omega]
  push_cast
  rw [hm, mul_pow]
  rcases neg_one_pow_eq_or ℝ (s - 1 - j0 - (e + 1)) with h | h <;> rw [h]
  · ring
  · rw [neg_one_mul, neg_one_mul, div_neg, neg_div, mul_neg, mul_div_assoc]

/-- (N,A,L)-recoverability of the order-m multiplicity code of dimension k over F_p, all p
positions: any N points (x, symbol) in total cover at most L words on ≥ A positions. -/
def Recoverable (p : ℕ) [Fact p.Prime] (m k N A L : ℕ) : Prop :=
  ∀ P : Finset (ZMod p × (Fin m → ZMod p)), #P ≤ N → ∀ R : Finset (ZMod p)[X],
    (∀ f ∈ R, f.degree < k ∧ A ≤ #{x : ZMod p | (x, sym m f x) ∈ P}) → #R ≤ L

/-- **List recovery of multiplicity codes.** -/
theorem list_recovery (p : ℕ) [Fact p.Prime] (m s j0 μ W k l A N : ℕ)
    (hk : k ≤ p) (hms : m + s - 2 < p) (hj : j0 < m) (hjs : j0 < s) (hl : l < p)
    (hD : 2 * (l * (k - 1)) ≤ p ^ 2) (hμ : l * (k - 1) < A * μ)
    (hbig : ((N * (μ + W + ∑ i : Fin s, (v m s i + om j0 i)) ^ (s + 1) : ℕ) : ℚ)
      < (((k - 1) * l ^ (s + 1) * ∏ i : Fin s, (v m s i + om j0 i) : ℕ) : ℚ)
        * Phi s j0 ((W : ℚ) / (l : ℚ))) :
    Recoverable p m k N A (l * (l + 1) * p ^ (2 * (s - 1))) := by
  intro P hP R hR
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hne : (k - 1) * l ^ (n + 1 + 1) ≠ 0 := by
    intro h
    rw [h, zero_mul, Nat.cast_zero, zero_mul] at hbig
    exact absurd hbig (not_lt.2 (Nat.cast_nonneg _))
  have hk2 : 2 ≤ k := by have := left_ne_zero_of_mul hne; omega
  have hl0 : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
  obtain ⟨B, h1, h2⟩ := volume_bound j0 (k - 1) (n + 1) l W (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine list_recovery_Fp p m n j0 μ W k l A N hk2 hk hms hj hl hD hμ
    (B.image fun c => (c.1, Finsupp.equivFunOnFinite.symm c.2)) ?_ ?_ P hP R hR
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
    obtain ⟨h3, h4⟩ := h1 b hb
    have h3' : b.1 + (k - 1) * ∑ i, b.2 i ≤ (k - 1) * l := by exact_mod_cast h3
    have h4' : ∑ i : Fin (n + 1), om j0 i * b.2 i ≤ W := by exact_mod_cast h4
    exact ⟨by rw [mul_comm l]; exact h3', h4'⟩
  · rw [card_image_of_injective]
    · rw [U_eq_Phi _ _ _ _ hl0] at h2
      have h5 := (Rat.cast_lt (K := ℝ)).2 hbig
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at h5
      rw [← Nat.cast_lt (α := ℝ)]
      refine h5.trans_le ?_
      generalize ∏ i : Fin (n + 1), (v m (n + 1) i + om j0 i) = PP at *
      have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) PP)
      simp only [Nat.cast_mul, Nat.cast_pow]
      linarith
    · intro a b h
      have h' := Prod.ext_iff.1 h
      exact Prod.ext h'.1 (Finsupp.equivFunOnFinite.symm.injective h'.2)

/-! ### Certificates checked by the kernel at N = 2^128: p = 65521 (l = 59888), and two Mersenne primes for longer words -/
instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 524287) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 131071) := ⟨by norm_num⟩
theorem stair_65521_s20 : Recoverable 65521 48 35841 (2 ^ 128) 41885 (59888 * (59888 + 1) * 65521 ^ (2 * (20 - 1))) :=
  list_recovery 65521 48 20 19 51245 0 35841 59888 41885 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s26 : Recoverable 65521 48 35841 (2 ^ 128) 17116 (59888 * (59888 + 1) * 65521 ^ (2 * (26 - 1))) :=
  list_recovery 65521 48 26 25 125403 0 35841 59888 17116 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s32 : Recoverable 65521 48 35841 (2 ^ 128) 10020 (59888 * (59888 + 1) * 65521 ^ (2 * (32 - 1))) :=
  list_recovery 65521 48 32 31 214211 0 35841 59888 10020 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s38 : Recoverable 65521 48 35841 (2 ^ 128) 7112 (59888 * (59888 + 1) * 65521 ^ (2 * (38 - 1))) :=
  list_recovery 65521 48 38 37 301798 0 35841 59888 7112 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s44 : Recoverable 65521 48 35841 (2 ^ 128) 5739 (59888 * (59888 + 1) * 65521 ^ (2 * (44 - 1))) :=
  list_recovery 65521 48 44 43 374000 0 35841 59888 5739 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s50 : Recoverable 65521 48 35841 (2 ^ 128) 5110 (59888 * (59888 + 1) * 65521 ^ (2 * (50 - 1))) :=
  list_recovery 65521 48 50 41 420037 29040 35841 59888 5110 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s58 : Recoverable 65521 48 35841 (2 ^ 128) 4533 (59888 * (59888 + 1) * 65521 ^ (2 * (58 - 1))) :=
  list_recovery 65521 48 58 40 473503 81108 35841 59888 4533 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s66 : Recoverable 65521 48 35841 (2 ^ 128) 4125 (59888 * (59888 + 1) * 65521 ^ (2 * (66 - 1))) :=
  list_recovery 65521 48 66 39 520336 146026 35841 59888 4125 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s75 : Recoverable 65521 48 35841 (2 ^ 128) 3784 (59888 * (59888 + 1) * 65521 ^ (2 * (75 - 1))) :=
  list_recovery 65521 48 75 38 567227 229001 35841 59888 3784 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s86 : Recoverable 65521 48 35841 (2 ^ 128) 3474 (59888 * (59888 + 1) * 65521 ^ (2 * (86 - 1))) :=
  list_recovery 65521 48 86 37 617843 339545 35841 59888 3474 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s100 : Recoverable 65521 48 35841 (2 ^ 128) 3183 (59888 * (59888 + 1) * 65521 ^ (2 * (100 - 1))) :=
  list_recovery 65521 48 100 36 674328 490412 35841 59888 3183 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s120 : Recoverable 65521 48 35841 (2 ^ 128) 2889 (59888 * (59888 + 1) * 65521 ^ (2 * (120 - 1))) :=
  list_recovery 65521 48 120 35 742952 715583 35841 59888 2889 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s150 : Recoverable 65521 48 35841 (2 ^ 128) 2598 (59888 * (59888 + 1) * 65521 ^ (2 * (150 - 1))) :=
  list_recovery 65521 48 150 34 826169 1066480 35841 59888 2598 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_65521_s200 : Recoverable 65521 48 35841 (2 ^ 128) 2308 (59888 * (59888 + 1) * 65521 ^ (2 * (200 - 1))) :=
  list_recovery 65521 48 200 32 929977 1697099 35841 59888 2308 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_524287_s80 : Recoverable 524287 40 441506 (2 ^ 128) 61166 (311232 * (311232 + 1) * 524287 ^ (2 * (80 - 1))) :=
  list_recovery 524287 40 80 32 2246518 1575612 441506 311232 61166 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_524287_s160 : Recoverable 524287 40 441506 (2 ^ 128) 42052 (311232 * (311232 + 1) * 524287 ^ (2 * (160 - 1))) :=
  list_recovery 524287 40 160 29 3267633 5733477 441506 311232 42052 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_524287_s320 : Recoverable 524287 40 441506 (2 ^ 128) 32440 (311232 * (311232 + 1) * 524287 ^ (2 * (320 - 1))) :=
  list_recovery 524287 40 320 26 4235835 14992629 441506 311232 32440 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_131071_s80 : Recoverable 131071 45 92522 (2 ^ 128) 10772 (92800 * (92800 + 1) * 131071 ^ (2 * (80 - 1))) :=
  list_recovery 131071 45 80 36 797062 433550 92522 92800 10772 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_131071_s130 : Recoverable 131071 45 92522 (2 ^ 128) 8007 (92800 * (92800 + 1) * 131071 ^ (2 * (130 - 1))) :=
  list_recovery 131071 45 130 33 1072306 1296300 92522 92800 8007 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem stair_131071_s180 : Recoverable 131071 45 92522 (2 ^ 128) 7127 (92800 * (92800 + 1) * 131071 ^ (2 * (180 - 1))) :=
  list_recovery 131071 45 180 31 1204708 2209800 92522 92800 7127 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

/-- Recoverable is not trivially true: with L = 0 it fails as soon as A ≤ N (here p = 2, A = N = 1). -/
example : ¬ Recoverable 2 1 1 1 1 0 := by
  intro h
  have := h {(0, sym 1 0 0)} (by simp) {0} (by
    intro f hf
    rw [mem_singleton] at hf
    subst hf
    exact ⟨by simp, card_pos.2 ⟨0, by simp⟩⟩)
  simp at this

#print axioms list_recovery
#print axioms root_count
#print axioms stair_65521_s20
#print axioms stair_65521_s26
#print axioms stair_65521_s32
#print axioms stair_65521_s38
#print axioms stair_65521_s44
#print axioms stair_65521_s50
#print axioms stair_65521_s58
#print axioms stair_65521_s66
#print axioms stair_65521_s75
#print axioms stair_65521_s86
#print axioms stair_65521_s100
#print axioms stair_65521_s120
#print axioms stair_65521_s150
#print axioms stair_65521_s200
#print axioms stair_524287_s80
#print axioms stair_524287_s160
#print axioms stair_524287_s320
#print axioms stair_131071_s80
#print axioms stair_131071_s130
#print axioms stair_131071_s180
end MultiplicityRecovery
