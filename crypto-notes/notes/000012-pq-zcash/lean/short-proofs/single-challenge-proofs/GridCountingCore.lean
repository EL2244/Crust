import Mathlib
open Finset Polynomial
namespace GridLocatorCount
variable {K : Type*} [Field K]

lemma agree {A : Type*} [Fintype A] (z : A → K) (hz : Function.Injective z) (p p' : K[X]) (d : ℕ)
    (h : p.degree < d) (h' : p'.degree < d) (ne : p ≠ p') (S : Finset A) (hS : ∀ a ∈ S, p.eval (z a) = p'.eval (z a)) :
    S.card + 1 ≤ d := by
  by_contra c
  have : (d : WithBot ℕ) ≤ S.card := by exact_mod_cast (by omega : d ≤ S.card)
  exact ne (eq_of_degrees_lt_of_eval_index_eq S hz.injOn (h.trans_le this) (h'.trans_le this) hS)

/-- Last step: I + Z Q = Φ on dP rows, both of degree < dP, so I = Φ on the lanes. -/
theorem locator_final {R : Type*} [Fintype R] (y : R → K) (hy : Function.Injective y) (dP : ℕ) (I Z Q Φ : K[X])
    (h1 : (I + Z * Q).degree < dP) (h2 : Φ.degree < dP) (S : Finset R) (hS : dP ≤ S.card)
    (h : ∀ r ∈ S, (I + Z * Q).eval (y r) = Φ.eval (y r)) (l : K) (hl : Z.eval l = 0) : Φ.eval l = I.eval l := by
  have : I + Z * Q = Φ := by by_contra ne; have := agree y hy _ _ dP h1 h2 ne S h; omega
  simp [← this, hl]

lemma markov {A : Type*} [Fintype A] (f : A → ℕ) (t : ℕ) (S : Finset A) (h : ∀ a ∈ S, t ≤ f a) :
    S.card * t ≤ ∑ a, f a :=
  le_trans (by simpa using card_nsmul_le_sum S f t h) (sum_le_sum_of_subset (subset_univ _))

/-- Hypotheses i and ii with k ≥ 2 and d ≥ 2 give F < (b-k+1)(a-eY-d+1). -/
lemma arith (a b k d eX eY F : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (i : F < (eX+1)*(eY+1))
    (ii : (k-1+eX) * a + (d-1+eY) * b < a * b) :
    k + eX ≤ b ∧ d + eY ≤ a ∧ F < (b + 1 - k) * (a + 1 - eY - d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [show k + 2 - 1 = k + 1 from rfl, show d + 2 - 1 = d + 1 from rfl] at ii
  have h1 : k + 1 + eX < b := by
    by_contra c; nlinarith [Nat.mul_le_mul_right a (not_lt.1 c), Nat.zero_le ((d + 1 + eY) * b)]
  have h2 : d + 1 + eY < a := by
    by_contra c; nlinarith [Nat.mul_le_mul_right b (not_lt.1 c), Nat.zero_le ((k + 1 + eX) * a)]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt h1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h2
  refine ⟨by omega, by omega, ?_⟩
  rw [show k + 1 + eX + s + 1 + 1 - (k + 2) = eX + s + 1 by omega, show d + 1 + eY + t + 1 + 1 - eY - (d + 2) = t + 1 by omega]
  have : (k + 1 + eX) * (d + 1 + eY) < (s+1) * (t+1) := by nlinarith
  nlinarith [Nat.mul_le_mul (show eX + 1 ≤ k + 1 + eX by omega) (show eY + 1 ≤ d + 1 + eY by omega), Nat.zero_le (eX * (t+1))]

/-- The hypotheses k ≥ 2 and d ≥ 2 of arith cannot both be weakened to 1. -/
example : ¬ (∀ a b k d eX eY F : ℕ, 1 ≤ k → 1 ≤ d → F < (eX+1)*(eY+1) → (k-1+eX) * a + (d-1+eY) * b < a * b →
    F < (b + 1 - k) * (a + 1 - eY - d)) := fun h => absurd (h 3 1 1 1 0 2 2 le_rfl le_rfl (by norm_num) (by norm_num)) (by norm_num)

open Classical in
/-- **Grid lemma, counting core.**  Components j; pre j c says that the column data from which component j is computed is good.
Pr, Pc = rows and columns of the bivariate P_j given by the Polishchuk-Spielman lemma.  Hypothesis iii uses floor division. -/
theorem grid_count {R C S : Type*} [Fintype R] [Fintype C] (k d dP eX eY : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d)
    (x : S → C → K) (y : R → K) (hx : ∀ j, Function.Injective (x j)) (hy : Function.Injective y)
    (row Pr : S → R → K[X]) (col Pc : S → C → K[X]) (pre : S → C → Prop) (fail : R → C → Prop)
    (d1 : ∀ j r, (row j r).degree < k ∧ (Pr j r).degree < k) (d2 : ∀ j c, (col j c).degree < d ∧ (Pc j c).degree < d)
    (hP : ∀ j r c, (Pr j r).eval (x j c) = (Pc j c).eval (y r))
    (pass : ∀ j r c, ¬ fail r c → pre j c → (row j r).eval (x j c) = (col j c).eval (y r))
    (hpre : ∀ j c, ¬ pre j c → ∃ j', pre j' c ∧ col j' c ≠ Pc j' c)
    (bR : ∀ j, (univ.filter fun r => row j r ≠ Pr j r).card ≤ eY)
    (bC : ∀ j, (univ.filter fun c => ¬ pre j c ∨ col j c ≠ Pc j c).card ≤ eX)
    (F : ℕ) (hF : F = ∑ c, (univ.filter fun r => fail r c).card)
    (i : F < (eX+1)*(eY+1)) (ii : (k-1+eX) * Fintype.card R + (d-1+eY) * Fintype.card C < Fintype.card R * Fintype.card C)
    (iii : dP + F / (Fintype.card C + 1 - min eX (F / (Fintype.card R + 1 - eY - d)) - k) ≤ Fintype.card R)
    (L : Finset C) (hL : L.card = k)
    (least : ∀ c ∈ L, ∀ c' ∉ L, (univ.filter fun r => fail r c).card ≤ (univ.filter fun r => fail r c').card) :
    (∀ c ∈ L, ∀ j, pre j c ∧ col j c = Pc j c) ∧ dP ≤ (univ.filter fun r => ∀ j, row j r = Pr j r).card := by
  obtain ⟨h1, h2, h3⟩ := arith _ _ k d eX eY F hk hd i ii
  set a := Fintype.card R with ha
  set b := Fintype.card C with hb
  have cb0 : ∀ j c, pre j c → col j c ≠ Pc j c → a + 1 - eY - d ≤ (univ.filter fun r => fail r c).card := by
    intro j c p ne
    have e := agree y hy _ _ d (d2 j c).1 (d2 j c).2 ne (univ.filter fun r => ¬ fail r c ∧ row j r = Pr j r)
      fun r hr => by have := (mem_filter.1 hr).2; rw [← pass j r c this.1 p, this.2, hP]
    have : a ≤ ((univ.filter fun r => ¬ fail r c ∧ row j r = Pr j r) ∪ ((univ.filter fun r => fail r c) ∪
        univ.filter fun r => row j r ≠ Pr j r)).card := card_le_card fun r _ => by simp; tauto
    have := this.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have := bR j
    omega
  have cb : ∀ j c, (¬ pre j c ∨ col j c ≠ Pc j c) → a + 1 - eY - d ≤ (univ.filter fun r => fail r c).card := by
    intro j c h
    by_cases p : pre j c
    · exact cb0 j c p (h.resolve_left (not_not.2 p))
    · obtain ⟨j', p', ne⟩ := hpre j c p
      exact cb0 j' c p' ne
  constructor
  · intro c hc j
    by_contra hb'
    have t := cb j c (by tauto)
    have := markov (fun c => (univ.filter fun r => fail r c).card) _ (insert c Lᶜ) fun c' h => by
      rcases mem_insert.1 h with rfl | h
      exacts [t, t.trans (least c hc c' (mem_compl.1 h))]
    rw [card_insert_of_notMem (by simpa using hc), card_compl, hL, ← hF, ← hb, show b - k + 1 = b + 1 - k by omega] at this
    omega
  set b' := min eX (F / (a + 1 - eY - d)) with hb'
  have bC' : ∀ j, (univ.filter fun c => ¬ pre j c ∨ col j c ≠ Pc j c).card ≤ b' := fun j =>
    le_min (bC j) ((Nat.le_div_iff_mul_le (by omega)).2
      (hF ▸ markov (fun c => (univ.filter fun r => fail r c).card) _ _ fun c h => cb j c (mem_filter.1 h).2))
  have rb : ∀ r, (¬ ∀ j, row j r = Pr j r) → b + 1 - b' - k ≤ (univ.filter fun c => fail r c).card := by
    intro r h
    push Not at h
    obtain ⟨j, ne⟩ := h
    have e := agree (x j) (hx j) _ _ k (d1 j r).1 (d1 j r).2 ne
      (univ.filter fun c => ¬ fail r c ∧ pre j c ∧ col j c = Pc j c)
      fun c hc => by have := (mem_filter.1 hc).2; rw [pass j r c this.1 this.2.1, this.2.2, hP]
    have : b ≤ ((univ.filter fun c => ¬ fail r c ∧ pre j c ∧ col j c = Pc j c) ∪ ((univ.filter fun c => fail r c) ∪
        univ.filter fun c => ¬ pre j c ∨ col j c ≠ Pc j c)).card := card_le_card fun r _ => by simp; tauto
    have := this.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have := bC' j
    omega
  have hF' : F = ∑ r, (univ.filter fun c => fail r c).card := by
    rw [hF]; simp only [card_filter]; exact sum_comm
  have b'e : b' ≤ eX := min_le_left _ _
  have := (Nat.le_div_iff_mul_le (k := b + 1 - b' - k) (by omega)).2
    (hF' ▸ markov (fun r => (univ.filter fun c => fail r c).card) _ (univ.filter fun r => ¬ ∀ j, row j r = Pr j r)
      fun r h => rb r (mem_filter.1 h).2)
  have e := card_filter_add_card_filter_not (s := (univ : Finset R)) (fun r => ∀ j, row j r = Pr j r)
  rw [card_univ] at e
  omega

/-- Error locator: F < (eX+1)(eY+1) points lie on a nonzero form of bidegree (eX,eY). -/
theorem locator (eX eY : ℕ) {A : Type*} [Fintype A] (x y : A → K) (h : Fintype.card A < (eX+1)*(eY+1)) :
    ∃ c : Fin (eX+1) × Fin (eY+1) → K, c ≠ 0 ∧ ∀ a, ∑ z, c z * (x a ^ z.1.val * y a ^ z.2.val) = 0 := by
  have : ¬ LinearIndependent K (fun (z : Fin (eX+1) × Fin (eY+1)) (a : A) => x a ^ z.1.val * y a ^ z.2.val) := fun l => by
    have := l.fintype_card_le_finrank
    simp at this; omega
  obtain ⟨c, h1, i, h2⟩ := Fintype.not_linearIndependent_iff.1 this
  exact ⟨c, fun e => h2 (by simp [e]), fun a => by simpa using congrFun h1 a⟩

end GridLocatorCount
open Finset Polynomial Polynomial.Bivariate
namespace GridDivision
variable {K : Type*} [Field K]
/-- Specialise the inner variable. -/
noncomputable abbrev ev (x : K) (p : K[X][X]) : K[X] := p.map (evalRingHom x)

lemma coeff_swap (p : K[X][X]) (i j : ℕ) : ((swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r => rw [swap_monomial_monomial]; simp only [coeff_monomial]; split_ifs <;> simp_all [coeff_monomial]
lemma cdeg (p : K[X][X]) (j : ℕ) : (p.coeff j).natDegree ≤ (swap p).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

lemma res_ne {A B : K[X][X]} (hA : A ≠ 0) (h : IsRelPrime A B) (n : ℕ) (hn : B.natDegree ≤ n) :
    resultant A B A.natDegree n ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl]
  refine mul_ne_zero (pow_ne_zero _ (by simpa using hA)) fun z => ?_
  set φ := algebraMap K[X] (FractionRing K[X])
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  have A0 : A.map φ ≠ 0 := (Polynomial.map_ne_zero_iff inj).2 hA
  obtain ⟨a, b, c, h1, h2, h3⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ A0 (B.map φ)
  by_cases u : IsUnit c
  · refine resultant_ne_zero (A.map φ) (B.map φ) ?_ ?_
    · rw [← h2, ← h3]; exact (isCoprime_mul_unit_left u _ _).2 h1.isCoprime
    · rw [natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj, resultant_map_map, z, map_zero]
  have c0 : c ≠ 0 := fun e => A0 (by rw [← h2, e, zero_mul])
  have a0 : a ≠ 0 := fun e => A0 (by rw [← h2, e, mul_zero])
  obtain ⟨s, s0, hs⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) a
  obtain ⟨t, t0, ht⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) b
  set a' := IsLocalization.integerNormalization (nonZeroDivisors K[X]) a
  set b' := IsLocalization.integerNormalization (nonZeroDivisors K[X]) b
  have sm : ∀ (r : K[X]) (p : (FractionRing K[X])[X]), r • p = C (φ r) * p := fun r p => by
    rw [Algebra.smul_def]; rfl
  rw [sm] at hs ht
  have m : (C t * a').map φ = C (φ (t * s)) * a := by
    rw [Polynomial.map_mul, map_C, hs, map_mul, C_mul, mul_assoc]
  have ts : φ (t * s) ≠ 0 := (map_ne_zero_iff _ inj).2 (nonZeroDivisors.ne_zero (mul_mem t0 s0))
  have e : B * (C t * a') = A * (C s * b') := Polynomial.map_injective φ inj (by
    simp only [Polynomial.map_mul, map_C]; rw [hs, ht, ← h2, ← h3]; ring)
  have d := natDegree_le_of_dvd (h.dvd_of_dvd_mul_left ⟨_, e⟩) fun e => by
    rw [e, Polynomial.map_zero] at m; exact mul_ne_zero (C_ne_zero.2 ts) a0 m.symm
  rw [← natDegree_map_eq_of_injective inj, ← natDegree_map_eq_of_injective inj (C t * a'), m, natDegree_C_mul ts, ← h2,
    natDegree_mul c0 a0] at d
  have := natDegree_pos_of_not_isUnit_of_dvd_monic (p := c * C c.leadingCoeff⁻¹) (monic_mul_leadingCoeff_inv c0) u ⟨_, rfl⟩
  omega

lemma res_deg (A B : K[X][X]) (m n a b : ℕ) (ha : ∀ j, (A.coeff j).natDegree ≤ a) (hb : ∀ j, (B.coeff j).natDegree ≤ b) :
    (resultant A B m n).natDegree ≤ m * b + n * a := by
  rw [resultant, Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  rw [Fin.sum_univ_add]
  refine add_le_add (le_trans (sum_le_card_nsmul _ _ b fun i _ => ?_) (by simp)) (le_trans (sum_le_card_nsmul _ _ a fun i _ => ?_) (by simp))
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs <;> simp [hb]
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs <;> simp [ha]

lemma degB (A B : K[X][X]) (S : Finset K) (d : ℕ) (h : ∀ x ∈ S, ∃ Q, Q.natDegree ≤ d ∧ ev x B = ev x A * Q)
    (hS : (swap B).natDegree < S.card) : B.natDegree ≤ A.natDegree + d :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S (fun x hx => by
      obtain ⟨Q, h1, h2⟩ := h x hx
      have := congrArg (coeff · j) h2
      simp only [coeff_map, coe_evalRingHom] at this
      rw [this]
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add natDegree_map_le h1)) hj))
      ((cdeg B j).trans_lt hS)

lemma half {A B : K[X][X]} (hA : A ≠ 0) (r : IsRelPrime A B) (S : Finset K) (d b : ℕ)
    (h : ∀ x ∈ S, ∃ Q, Q.natDegree ≤ d ∧ ev x B = ev x A * Q) (hB : B.natDegree ≤ A.natDegree + d)
    (hb : (swap B).natDegree ≤ b) :
    A.natDegree * S.card ≤ A.natDegree * b + (A.natDegree + d) * (swap A).natDegree := by
  refine le_trans ?_ (res_deg A B _ _ _ _ (cdeg A) fun j => (cdeg B j).trans hb)
  have dv : ∏ x ∈ S, (X - C x) ^ A.natDegree ∣ resultant A B A.natDegree (A.natDegree + d) := by
    refine Finset.prod_dvd_of_coprime (fun x _ y _ ne => (pairwise_coprime_X_sub_C Function.injective_id ne).pow) fun x hx => ?_
    obtain ⟨Q, h1, h2⟩ := h x hx
    obtain ⟨B', e⟩ : C (X - C x) ∣ B - A * Q.map C := (C_dvd_iff_dvd_coeff _ _).2 fun j => dvd_iff_isRoot.2 (by
      have : ev x (B - A * Q.map C) = 0 := by
        have k : (Q.map C).map (evalRingHom x) = Q := by ext; simp
        rw [ev, Polynomial.map_sub, Polynomial.map_mul, k]; exact sub_eq_zero.2 h2
      have := congrArg (coeff · j) this
      simp only [coeff_map, coe_evalRingHom, coeff_zero] at this; exact this)
    rw [sub_eq_iff_eq_add.1 e, resultant_add_mul_right _ _ _ _ _ (by have := natDegree_map_le (f := C) (p := Q); omega) le_rfl,
      resultant_C_mul_right]
    exact dvd_mul_right _ _
  have := natDegree_le_of_dvd dv (res_ne hA r _ hB)
  rwa [prod_pow, natDegree_pow, natDegree_finset_prod_X_sub_C_eq_card] at this

open Classical in
lemma few (G : K[X][X]) (hG : G ≠ 0) (S : Finset K) : (S.filter fun x => ev x G = 0).card ≤ (swap G).natDegree := by
  refine le_trans (card_le_degree_of_subset_roots (p := G.leadingCoeff) fun x hx => ?_) (cdeg G _)
  rw [mem_roots (leadingCoeff_ne_zero.2 hG)]
  have := congrArg (coeff · G.natDegree) (mem_filter.1 hx).2
  simp only [coeff_map, coe_evalRingHom, coeff_zero] at this; exact this

lemma strip (G A B : K[X][X]) (hG : G ≠ 0) (S : Finset K) (d : ℕ)
    (h : ∀ x ∈ S, ∃ Q, Q.natDegree ≤ d ∧ ev x (G * B) = ev x (G * A) * Q) :
    ∃ S' : Finset K, S.card ≤ S'.card + (swap G).natDegree ∧ ∀ x ∈ S', ∃ Q, Q.natDegree ≤ d ∧ ev x B = ev x A * Q := by
  classical
  refine ⟨S.filter fun x => ¬ ev x G = 0, ?_, fun x hx => ?_⟩
  · have := card_filter_add_card_filter_not (s := S) fun x => ev x G = 0
    have e : (S.filter fun x => ev x G = 0).card ≤ (swap G).natDegree := by convert few G hG S
    omega
  · obtain ⟨Q, h1, h2⟩ := h x (mem_filter.1 hx).1
    refine ⟨Q, h1, mul_left_cancel₀ (mem_filter.1 hx).2 ?_⟩
    simpa only [ev, Polynomial.map_mul, mul_assoc] using h2

lemma ar (a a' aX aY dX dY sx sy tx ty : ℕ) (l1 : aX + dX < sx) (l2 : aY + dY < sy)
    (h : (aX + dX) * sy + (aY + dY) * sx < sx * sy) (i1 : a ≤ aY) (i2 : a' ≤ aX) (i3 : sx + a' ≤ tx + aX) (i4 : sy + a ≤ ty + aY)
    (H1 : a * tx ≤ a * (a' + dX) + (a + dY) * a') (H2 : a' * ty ≤ a' * (a + dY) + (a' + dX) * a) : a = 0 ∧ a' = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt l1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt l2
  have k : (aX + dX) * (aY + dY) < (s+1) * (t+1) := by
    generalize aX + dX = u at h; generalize aY + dY = v at h; linarith
  have k' : (a' + dX) * (a + dY) < (s+1) * (t+1) := lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) k
  have e1 : a * (s+1) ≤ (a + dY) * a' := by linarith [Nat.mul_le_mul_left a (show a' + dX + (s+1) ≤ tx by omega)]
  have e2 : a' * (t+1) ≤ (a' + dX) * a := by linarith [Nat.mul_le_mul_left a' (show a + dY + (t+1) ≤ ty by omega)]
  have e3 : a * a' = 0 := by
    by_contra c
    linarith [Nat.mul_le_mul e1 e2, Nat.mul_lt_mul_of_pos_left k' (Nat.pos_of_ne_zero c)]
  rcases Nat.mul_eq_zero.1 e3 with rfl | rfl
  · simpa using e2
  · simpa using e1

/-- **Polishchuk-Spielman (after 2020/654).**  Inner variable X (degree via swap), outer variable Y. -/
theorem polishchuk_spielman (A B : K[X][X]) (hA : A ≠ 0) (aX aY dX dY : ℕ) (SX SY : Finset K)
    (a1 : (swap A).natDegree ≤ aX) (a2 : A.natDegree ≤ aY) (b1 : (swap B).natDegree ≤ aX + dX) (b2 : B.natDegree ≤ aY + dY)
    (hX : ∀ x ∈ SX, ∃ Q, Q.natDegree ≤ dY ∧ ev x B = ev x A * Q)
    (hY : ∀ y ∈ SY, ∃ Q, Q.natDegree ≤ dX ∧ ev y (swap B) = ev y (swap A) * Q)
    (h : (aX + dX) * SY.card + (aY + dY) * SX.card < SX.card * SY.card) :
    ∃ P, B = A * P ∧ (swap P).natDegree ≤ dX ∧ P.natDegree ≤ dY := by
  by_cases hB : B = 0
  · exact ⟨0, by simp [hB], by simp, by simp⟩
  obtain ⟨A, B, G, r, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors A hA B
  have G0 : G ≠ 0 := left_ne_zero_of_mul hA
  have A0 : A ≠ 0 := right_ne_zero_of_mul hA
  have B0 : B ≠ 0 := right_ne_zero_of_mul hB
  have s0 : ∀ p : K[X][X], p ≠ 0 → swap p ≠ 0 := fun p h => by simpa using h
  have r' : IsRelPrime (swap A) (swap B) := fun c h1 h2 => by
    have := r (d := swap c) (by simpa only [swap_swap_apply] using map_dvd swap h1) (by simpa only [swap_swap_apply] using map_dvd swap h2)
    simpa only [swap_swap_apply] using this.map swap
  simp only [map_mul] at a1 b1 hY
  rw [natDegree_mul (s0 _ G0) (s0 _ A0)] at a1
  rw [natDegree_mul (s0 _ G0) (s0 _ B0)] at b1
  rw [natDegree_mul G0 A0] at a2
  rw [natDegree_mul G0 B0] at b2
  obtain ⟨TX, x1, x2⟩ := strip G A B G0 SX dY hX
  obtain ⟨TY, y1, y2⟩ := strip _ _ _ (s0 _ G0) SY dX hY
  rw [swap_swap_apply] at y1
  have l1 : aX + dX < SX.card := by
    by_contra c; nlinarith [Nat.mul_le_mul_right SY.card (not_lt.1 c), Nat.zero_le ((aY + dY) * SX.card)]
  have l2 : aY + dY < SY.card := by
    by_contra c; nlinarith [Nat.mul_le_mul_right SX.card (not_lt.1 c), Nat.zero_le ((aX + dX) * SY.card)]
  have dB1 := degB A B TX dY x2 (by omega)
  have dB2 := degB _ _ TY dX y2 (by rw [swap_swap_apply]; omega)
  have H1 := half A0 r TX dY _ x2 dB1 dB2
  have H2 := half (s0 _ A0) r' TY dX (A.natDegree + dY) y2 dB2 (by rw [swap_swap_apply]; exact dB1)
  rw [swap_swap_apply] at H2
  have z := ar _ _ aX aY dX dY _ _ _ _ l1 l2 h (by omega) (by omega) (by omega) (by omega) H1 H2
  have u : IsUnit A := by
    rw [eq_C_of_natDegree_eq_zero z.1] at A0 ⊢
    have c := cdeg A 0
    rw [eq_C_of_natDegree_eq_zero (show (A.coeff 0).natDegree = 0 by omega)] at A0 ⊢
    exact isUnit_C.2 (isUnit_C.2 (Ne.isUnit fun e => A0 (by simp [e])))
  obtain ⟨P, rfl⟩ := u.dvd (a := B)
  have P0 : P ≠ 0 := right_ne_zero_of_mul B0
  rw [map_mul, natDegree_mul (s0 _ A0) (s0 _ P0)] at dB2
  rw [natDegree_mul A0 P0] at dB1
  exact ⟨P, by ring, by omega, by omega⟩

lemma ev_swap (p : K[X][X]) (x y : K) : (ev y (swap p)).eval x = (ev x p).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [ev, map_add, Polynomial.map_add, eval_add] at *; rw [hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [ev, map_add, Polynomial.map_add, eval_add] at *; rw [hp, hq]
    | monomial m r => rw [swap_monomial_monomial]; simp; ring

/-- One component of the grid lemma: B by interpolation, then polishchuk_spielman. -/
theorem component {R Cl : Type*} [Fintype R] [Fintype Cl] (x : Cl → K) (y : R → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (k d eX eY : ℕ) (row : R → K[X]) (col : Cl → K[X])
    (dr : ∀ r, (row r).natDegree ≤ k) (dc : ∀ c, (col c).natDegree ≤ d) (A : K[X][X]) (hA : A ≠ 0)
    (a1 : (swap A).natDegree ≤ eX) (a2 : A.natDegree ≤ eY)
    (h : ∀ r c, (ev (x c) A).eval (y r) = 0 ∨ (row r).eval (x c) = (col c).eval (y r))
    (ii : (eX + k) * Fintype.card R + (eY + d) * Fintype.card Cl < Fintype.card Cl * Fintype.card R) :
    ∃ P : K[X][X], (swap P).natDegree ≤ k ∧ P.natDegree ≤ d ∧ (∀ c, ev (x c) A ≠ 0 → col c = ev (x c) P) ∧
      ∀ r, ev (y r) (swap A) ≠ 0 → row r = ev (y r) (swap P) := by
  classical
  have l1 : eX + k < Fintype.card Cl := by
    by_contra c; nlinarith [Nat.mul_le_mul_right (Fintype.card R) (not_lt.1 c), Nat.zero_le ((eY + d) * Fintype.card Cl)]
  have l2 : eY + d < Fintype.card R := by
    by_contra c; nlinarith [Nat.mul_le_mul_right (Fintype.card Cl) (not_lt.1 c), Nat.zero_le ((eX + k) * Fintype.card R)]
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset R)) (n := eY + d + 1) l2
  have h' : ∀ r c, (ev (y r) (swap A) * row r).eval (x c) = (ev (x c) A * col c).eval (y r) := fun r c => by
    rw [eval_mul, eval_mul, ev_swap]; rcases h r c with e | e <;> simp only [e, zero_mul]
  have dr' : ∀ r, (ev (y r) (swap A) * row r).natDegree ≤ eX + k := fun r =>
    natDegree_mul_le.trans (add_le_add (natDegree_map_le.trans a1) (dr r))
  set B : K[X][X] := ∑ r ∈ S, C (ev (y r) (swap A) * row r) * (Lagrange.basis S y r).map C with hB
  have b1 : (swap B).natDegree ≤ eX + k := by
    rw [hB, map_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
    rw [map_mul, swap_C, swap_map_C]
    exact (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (dr' r))
  have b2 : B.natDegree ≤ eY + d := natDegree_sum_le_of_forall_le _ _ fun r hr =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by rw [Lagrange.natDegree_basis hy.injOn hr, hS]; rfl))
  have c1 : ∀ c, ev (x c) B = ev (x c) A * col c := fun c => by
    rw [Lagrange.eq_interpolate (s := S) (v := y) (f := ev (x c) A * col c) hy.injOn (degree_le_natDegree.trans_lt (by
      have := natDegree_mul_le.trans (add_le_add ((natDegree_map_le (f := evalRingHom (x c))).trans a2) (dc c))
      exact_mod_cast lt_of_le_of_lt this (by omega))), Lagrange.interpolate_apply, hB, ev, Polynomial.map_sum]
    refine sum_congr rfl fun r _ => ?_
    have k : ((Lagrange.basis S y r).map C).map (evalRingHom (x c)) = Lagrange.basis S y r := by ext; simp
    rw [Polynomial.map_mul, k, map_C, coe_evalRingHom, h']
  have c2 : ∀ r, ev (y r) (swap B) = ev (y r) (swap A) * row r := fun r =>
    eq_of_natDegree_lt_card_of_eval_eq _ _ hx (fun c => by rw [ev_swap, c1, h'])
      (max_lt ((natDegree_map_le.trans b1).trans_lt l1) ((dr' r).trans_lt l1))
  obtain ⟨P, e, p1, p2⟩ := polishchuk_spielman A B hA eX eY k d (univ.image x) (univ.image y) a1 a2 b1 b2
    (fun z hz => by obtain ⟨c, -, rfl⟩ := mem_image.1 hz; exact ⟨_, dc c, c1 c⟩)
    (fun z hz => by obtain ⟨r, -, rfl⟩ := mem_image.1 hz; exact ⟨_, dr r, c2 r⟩)
    (by rwa [card_image_of_injective _ hx, card_image_of_injective _ hy])
  refine ⟨P, p1, p2, fun c hc => mul_left_cancel₀ hc ?_, fun r hr => mul_left_cancel₀ hr ?_⟩
  · rw [← c1, e, ev, Polynomial.map_mul]
  · rw [← c2, e, map_mul, ev, Polynomial.map_mul]

lemma loc (eX eY : ℕ) {T : Type*} [Fintype T] (x y : T → K) (h : Fintype.card T < (eX+1)*(eY+1)) :
    ∃ A : K[X][X], A ≠ 0 ∧ (swap A).natDegree ≤ eX ∧ A.natDegree ≤ eY ∧ ∀ t, (ev (x t) A).eval (y t) = 0 := by
  obtain ⟨c, c0, hc⟩ := GridLocatorCount.locator eX eY x y h
  refine ⟨∑ z, monomial z.2.val (monomial z.1.val (c z)), fun e => c0 (funext fun z => ?_), ?_, ?_, fun t => ?_⟩
  · have := congrArg (fun p => (p.coeff z.2.val).coeff z.1.val) e
    simp only [finset_sum_coeff, coeff_zero] at this
    rw [sum_eq_single z] at this
    · simpa using this
    · intro w _ ne
      simp only [coeff_monomial]
      split_ifs with h1
      · rw [coeff_monomial, if_neg fun h2 => ne (Prod.ext (Fin.ext h2) (Fin.ext h1))]
      · simp
    · simp
  · rw [map_sum]
    exact natDegree_sum_le_of_forall_le _ _ fun z _ => by
      rw [swap_monomial_monomial]; exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 z.1.isLt)
  · exact natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 z.2.isLt)
  · rw [← hc t, ev, Polynomial.map_sum, eval_finset_sum]
    exact sum_congr rfl fun z _ => by simp; ring

open Classical in
lemma few' {T : Type*} [Fintype T] (x : T → K) (hx : Function.Injective x) (A : K[X][X]) (hA : A ≠ 0) (p : T → Prop) {_ : DecidablePred p}
    (n : ℕ) (hn : (swap A).natDegree ≤ n) (h : ∀ t, p t → ev (x t) A = 0) : (univ.filter p).card ≤ n :=
  le_trans (card_le_card_of_injOn x (fun t ht => by simpa using h t (by simpa using ht)) hx.injOn) ((few A hA (univ.image x)).trans hn)
end GridDivision
