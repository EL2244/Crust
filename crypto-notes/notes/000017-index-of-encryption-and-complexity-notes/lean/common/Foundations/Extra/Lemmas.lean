import Mathlib

/-! Small facts about Mathlib's notions, in the forms in which the proofs use them. -/

open Finset

universe u v

/-! ## Finite types, orders and permutations -/

theorem Finite.exists_list (α : Type u) [Finite α] : ∃ l : List α, ∀ a, a ∈ l :=
  let ⟨l, _, h⟩ := Finite.exists_univ_list α
  ⟨l, h⟩

theorem Finite.of_list {α : Type u} (l : List α) (H : ∀ x : α, x ∈ l) : Finite α :=
  Set.finite_univ_iff.1 (l.finite_toSet.subset fun x _ => H x)

theorem card_eq_of_list {α : Type u} [Fintype α] (l : List α) (h : l.Nodup) (g : ∀ a, a ∈ l) :
    Fintype.card α = l.length :=
  congrArg Finset.card (eq_univ_of_forall (s := (⟨(l : Multiset α), h⟩ : Finset α)) g).symm

theorem Fintype.card_unit_le {n : ℕ} [Fintype Unit] (h : 1 ≤ n) : Fintype.card Unit ≤ n :=
  Fintype.card_unique.trans_le h

theorem Nat.exists_least {p : ℕ → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m :=
  ⟨sInf {n | p n}, Nat.sInf_mem (s := {n | p n}) h, fun _ hm => Nat.sInf_le hm⟩

theorem Finset.pairwise_lt_sort {α : Type u} [LinearOrder α] (s : Finset α) :
    List.Pairwise (· < ·) (s.sort (· ≤ ·)) :=
  s.sortedLT_sort.pairwise

theorem Equiv.Perm.sign_mul_int {α : Type u} [DecidableEq α] [Fintype α] (σ τ : Perm α) :
    (sign (σ * τ) : ℤ) = sign σ * sign τ := by
  rw [map_mul, Units.val_mul]

theorem Equiv.Perm.sign_swap_int {α : Type u} [DecidableEq α] [Fintype α] {i j : α} (h : i ≠ j) :
    (sign (swap i j) : ℤ) = -1 := by
  rw [sign_swap h]; rfl

/-! ## Linear algebra -/

theorem LinearIndependent.map_of_injective {ι R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {v : ι → M} (hv : LinearIndependent R v) (f : M →ₗ[R] N)
    (hf : Function.Injective f) : LinearIndependent R (f ∘ v) :=
  hv.map_injOn f hf.injOn

theorem LinearMap.surjective_of_injective_of_finrank_le {K V W : Type*} [DivisionRing K] [AddCommGroup V]
    [AddCommGroup W] [Module K V] [Module K W] [Module.Finite K W] {f : V →ₗ[K] W} (hf : Function.Injective f)
    (h : Module.finrank K W ≤ Module.finrank K V) : Function.Surjective f :=
  range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    ((Submodule.finrank_le _).antisymm (h.trans_eq (finrank_range_of_inj hf).symm)))

theorem Matrix.isUnit_vandermonde_of_injective {K : Type*} [Field K] {k : ℕ} {v : Fin k → K}
    (hv : Function.Injective v) : IsUnit (vandermonde v) :=
  (isUnit_iff_isUnit_det _).2 (det_vandermonde_ne_zero_iff.2 hv).isUnit

/-! ## Polynomials -/

namespace Polynomial

theorem _root_.AdjoinRoot.nontrivial_of_not_isUnit {R : Type u} [CommRing R] {f : R[X]} (h : ¬ IsUnit f) :
    Nontrivial (AdjoinRoot f) :=
  Ideal.Quotient.nontrivial_iff.2 (mt Ideal.span_singleton_eq_top.1 h)

theorem eq_zero_of_monic_dvd_of_coeff {R : Type u} [CommRing R] {p q : R[X]} (hq : q.Monic) (h : q ∣ p)
    (hp : ∀ m, q.natDegree ≤ m → p.coeff m = 0) : p = 0 := by
  by_contra h0
  exact hq.not_dvd_of_natDegree_lt h0 (not_le.1 fun le => h0 (leadingCoeff_eq_zero.1 (hp _ le))) h

theorem exists_div_monic {R : Type u} [CommRing R] {q : R[X]} (p : R[X]) (hq : q.Monic) :
    ∃ d r : R[X], r + q * d = p ∧ ∀ m, q.natDegree ≤ m → r.coeff m = 0 := by
  refine ⟨p /ₘ q, p %ₘ q, modByMonic_add_div .., fun m hm => ?_⟩
  nontriviality R
  exact coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt p hq).trans_le (degree_le_of_natDegree_le hm))

theorem exists_monic_generator {K : Type u} [Field K] (I : Ideal K[X]) {p : K[X]} (hp : p ∈ I) (h0 : p ≠ 0) :
    ∃ d ∈ I, d.Monic ∧ (∀ q ∈ I, d ∣ q) ∧ ∀ q ∈ I, q ≠ 0 → d.natDegree ≤ q.natDegree := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, ∀ q, q ∈ I ↔ g ∣ q := ⟨_, fun _ => Submodule.IsPrincipal.mem_iff_generator_dvd I⟩
  have dvd : ∀ q ∈ I, normalize g ∣ q := fun q hq => normalize_dvd_iff.2 ((hg q).1 hq)
  exact ⟨normalize g, (hg _).2 (dvd_normalize_iff.2 dvd_rfl),
    monic_normalize (ne_zero_of_dvd_ne_zero h0 ((hg p).1 hp)), dvd, fun q hq => natDegree_le_of_dvd (dvd q hq)⟩

theorem monic_X_pow_sub_X {K : Type u} [Field K] {q : ℕ} (h : 1 < q) :
    (X ^ q - X : K[X]).Monic ∧ (X ^ q - X : K[X]).natDegree = q :=
  ⟨monic_X_pow_sub (degree_X.trans_lt (Nat.one_lt_cast.2 h)), FiniteField.X_pow_card_sub_X_natDegree_eq K h⟩

end Polynomial

theorem MvPolynomial.X_eq_monomial {σ R : Type*} [CommSemiring R] (n : σ) :
    (X n : MvPolynomial σ R) = monomial (Finsupp.single n 1) 1 := rfl

/-! ## Finite fields -/

theorem CharP.natCast_eq_natCast_iff_mod (R : Type u) [AddMonoidWithOne R] [IsLeftCancelAdd R] (p : ℕ) [CharP R p]
    (x y : ℕ) : (x : R) = y ↔ x % p = y % p :=
  CharP.cast_eq_iff_mod_eq R p

theorem CharP.of_prime_cast_eq_zero {R : Type u} [Ring R] [Nontrivial R] {p : ℕ} (hp : p.Prime) (h : (p : R) = 0) :
    CharP R p :=
  (CharP.charP_iff_prime_eq_zero hp).2 h

namespace FiniteField

variable {K : Type u} [Field K] [Fintype K]

open _root_.Polynomial in
theorem card_le_of_pow_eq_pow {q r : ℕ} (lt : r < q) (h : ∀ a : K, a ^ q = a ^ r) : Fintype.card K ≤ q := by
  have deg : (X ^ q - X ^ r : K[X]).natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using lt), natDegree_X_pow]
  by_contra! big
  rw [eq_zero_of_natDegree_lt_card_of_eval_eq_zero (X ^ q - X ^ r : K[X]) Function.injective_id
    (fun a => by simp [h a]) (deg.trans_lt big), natDegree_zero] at deg
  omega

theorem exists_of_order {d : ℕ} (hd : d ∣ Fintype.card K - 1) :
    ∃ z : K, z ^ d = 1 ∧ ∀ l : ℕ, z ^ l = 1 → d ∣ l := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, ← orderOf_units] at hg
  have order := orderOf_pow_orderOf_div (x := (g : K)) (n := d)
    (hg ▸ Nat.sub_ne_zero_of_lt Fintype.one_lt_card) (hg ▸ hd)
  exact ⟨_, orderOf_dvd_iff_pow_eq_one.1 order.dvd, fun _ h => order.symm.dvd.trans (orderOf_dvd_of_pow_eq_one h)⟩

theorem exists_pow_ne_one {d : ℕ} (pos : 0 < d) (lt : d < Fintype.card K - 1) : ∃ a : K, a ≠ 0 ∧ a ^ d ≠ 1 := by
  obtain ⟨z, one, least⟩ := exists_of_order (K := K) dvd_rfl
  refine ⟨z, ?_, fun h => (Nat.le_of_dvd pos (least d h)).not_gt lt⟩
  rintro rfl
  exact zero_ne_one ((zero_pow (by omega)).symm.trans one)

theorem exists_card_pow (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), CharP K p ∧ Fintype.card K = p ^ n :=
  letI := Fintype.ofFinite (GaloisField p n)
  ⟨GaloisField p n, inferInstance, this, inferInstance, Fintype.card_eq_nat_card.trans (GaloisField.card p n hn)⟩

theorem exists_field_two_pow {n : ℕ} (hn : n ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (K ≃+ (Fin n → ZMod 2)) :=
  ⟨GaloisField 2 n, inferInstance, Fintype.ofFinite _,
    ⟨(Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 hn)).equivFun.toAddEquiv⟩⟩

/-- A nonzero element of a reduced ring stays nonzero in some quotient field, if the ring is finite. -/
theorem exists_field_quotient {R : Type} [CommRing R] [Finite R] (red : ∀ a : R, a * a = 0 → a = 0) {f : R}
    (hf : f ≠ 0) : ∃ (K : Type) (_ : Field K) (φ : R →+* K), Function.Surjective φ ∧ φ f ≠ 0 := by
  have : IsReduced R := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a h => red a (sq a ▸ h)
  have h := mt nilpotent_iff_mem_prime.2 fun h : IsNilpotent f => hf h.eq_zero
  push Not at h
  obtain ⟨I, prime, out⟩ := h
  have : Finite (R ⧸ I) := .of_surjective _ Ideal.Quotient.mk_surjective
  have : I.IsMaximal := Ideal.Quotient.maximal_of_isField I (Finite.isField_of_domain _)
  exact ⟨R ⧸ I, Ideal.Quotient.field I, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective,
    mt Ideal.Quotient.eq_zero_iff_mem.1 out⟩

end FiniteField

theorem CharTwo.exists_addMonoidHom_one {K : Type} [Ring K] [CharP K 2] [Nontrivial K] :
    ∃ ψ : K →+ ZMod 2, ψ 1 = 1 := by
  let _ := ZMod.algebra K 2
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero' K)
  exact ⟨ψ.toAddMonoidHom, hψ⟩

theorem Polynomial.exists_monic_irreducible_of_card {F : Type u} {L : Type v} [Field F] [Fintype F] [Field L]
    [Fintype L] (i : F →+* L) {n : ℕ} (hc : Fintype.card L = Fintype.card F ^ n) :
    ∃ p : Polynomial F, p.Monic ∧ Irreducible p ∧ p.natDegree = n := by
  let _ := i.toAlgebra
  obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_top F L
  have integral := IsIntegral.of_finite F a
  refine ⟨minpoly F a, minpoly.monic integral, minpoly.irreducible integral, ?_⟩
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq F a).1 ha]
  exact Nat.pow_right_injective (Fintype.one_lt_card (α := F))
    ((Module.card_eq_pow_finrank (K := F) (V := L)).symm.trans hc)

/-! ## Primes -/

/-- The argument for Bertrand's postulate, as a lower bound on the number of primes between `n` and `2 n`. -/
theorem Nat.four_pow_le_pow_card_primes {n r : ℕ} (hn : 3 ≤ n) (hr : 2 * n < (r + 1) ^ 2) :
    4 ^ (n - 2 * n / 3) ≤ (2 * n) ^ (r + #{u ∈ range n | 0 < u ∧ (n + u).Prime} + 1) := by
  set S := {u ∈ range n | 0 < u ∧ (n + u).Prime}
  have factor (p : ℕ) (hp : p ∈ (centralBinom n).primeFactors) : p ^ (centralBinom n).factorization p ≤
      (if p ∈ Icc 1 r ∪ S.image (n + ·) then 2 * n else 1) * if p ≤ 2 * n / 3 then p else 1 := by
    have prime := prime_of_mem_primeFactors hp
    have occurs : (centralBinom n).factorization p ≠ 0 := Finsupp.mem_support_iff.1 hp
    have bound : p ^ (centralBinom n).factorization p ≤ 2 * n := pow_factorization_choose_le (by omega)
    by_cases mem : p ∈ Icc 1 r ∪ S.image (n + ·)
    · rw [ite_eq_left mem]
      exact bound.trans (Nat.le_mul_of_pos_right _ (by split; exacts [prime.pos, Nat.one_pos]))
    have large : r < p := not_le.1 fun h => mem (mem_union_left _ (mem_Icc.2 ⟨prime.pos, h⟩))
    have small : p ≤ 2 * n / 3 := by
      by_contra big
      have : n < p := not_le.1 fun h =>
        occurs (factorization_centralBinom_of_two_mul_self_lt_three_mul hn h (by omega))
      have : p ≤ 2 * n := (Nat.le_self_pow occurs p).trans bound
      have : p ≠ 2 * n := fun e => not_prime_mul (a := 2) (b := n) (by omega) (by omega) (e ▸ prime)
      have e : n + (p - n) = p := by omega
      exact mem (mem_union_right _
        (mem_image.2 ⟨p - n, mem_filter.2 ⟨mem_range.2 (by omega), by omega, by rwa [e]⟩, e⟩))
    have once := (Nat.pow_lt_pow_iff_right prime.one_lt).1
      (bound.trans_lt (hr.trans_le (Nat.pow_le_pow_left large 2)))
    rw [ite_eq_right mem, ite_eq_left small, one_mul, show (centralBinom n).factorization p = 1 by omega, pow_one]
  have upper : centralBinom n ≤ (2 * n) ^ (r + #S) * 4 ^ (2 * n / 3) := by
    refine (prod_factorization_pow_eq_self (centralBinom_ne_zero n)).ge.trans ((prod_le_prod factor).trans ?_)
    rw [prod_mul_distrib, prod_ite_mem, prod_const, ← prod_filter]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ?_) (le_trans ?_ (primorial_le_four_pow _))
    · exact (card_le_card inter_subset_right).trans
        ((card_union_le _ _).trans (Nat.add_le_add (by simp) Finset.card_image_le))
    · refine prod_le_prod_of_subset_of_one_le (fun p hp => ?_) fun p hp _ => (mem_filter.1 hp).2.pos
      rw [mem_filter] at hp ⊢
      exact ⟨mem_range_succ_iff.2 hp.2, prime_of_mem_primeFactors hp.1⟩
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 4 ^ (2 * n / 3) by positivity)
  rw [← pow_add, Nat.sub_add_cancel (by omega), Nat.pow_succ', mul_assoc]
  exact (four_pow_le_two_mul_self_mul_centralBinom n (by omega)).trans (Nat.mul_le_mul_left _ upper)

/-! ## Real numbers -/

namespace Real

theorem exists_lub (S : ℝ → Prop) (hne : ∃ x, S x) (hbd : ∃ b, ∀ x, S x → x ≤ b) :
    ∃ l : ℝ, (∀ x, S x → x ≤ l) ∧ ∀ b, (∀ x, S x → x ≤ b) → l ≤ b :=
  let ⟨l, h⟩ := Real.exists_isLUB (s := {x | S x}) hne (hbd.imp fun _ hb x hx => hb x hx)
  ⟨l, fun _ hx => h.1 hx, fun _ hb => h.2 fun x hx => hb x hx⟩

theorem exists_rat_within (x : ℝ) {ε : ℚ} (hε : 0 < ε) : ∃ q : ℚ, (q : ℝ) ≤ x + ε ∧ x ≤ q + ε := by
  have pos : (0 : ℝ) < ε := Rat.cast_pos.2 hε
  obtain ⟨q, above, below⟩ := exists_rat_btwn (lt_add_of_pos_right x pos)
  exact ⟨q, below.le, by linarith⟩

theorem exp_convex' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ℝ) :
    exp (a * u + b * v) ≤ a * exp u + b * exp v :=
  convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab

theorem exp_mul_exp_neg' (x : ℝ) : exp x * exp (-x) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

theorem exp_mul_one_sub_le' (x : ℝ) : exp x * (1 - x) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (one_sub_le_exp_neg x) (exp_pos x).le).trans_eq (exp_mul_exp_neg' x)

end Real

theorem sum_pow_le_of_lt_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (S : Finset ℕ) : ∑ k ∈ S, r ^ k ≤ 1 / (1 - r) :=
  (sum_le_hasSum S (fun k _ => pow_nonneg h0 k) (hasSum_geometric_of_lt_one h0 h1)).trans_eq (one_div _).symm

/-- The minimax theorem: if every weighting of the points of `s` has a good answer in `A`, then one mixture of
answers is good at all of these points. -/
theorem exists_mem_convexHull_nonneg_on {X : Type*} (s : Finset X) : ∀ {A : Set (X → ℝ)}, A.Finite →
    (∀ μ : X → ℝ, (∀ x, 0 ≤ μ x) → ∃ a ∈ A, 0 ≤ ∑ x ∈ s, a x * μ x) → ∃ v ∈ convexHull ℝ A, ∀ x ∈ s, 0 ≤ v x := by
  classical
  intro A fin h
  by_contra none
  let restrict : (X → ℝ) →ₗ[ℝ] s → ℝ := LinearMap.funLeft ℝ ℝ Subtype.val
  have apart : Disjoint (convexHull ℝ (restrict '' A)) (Set.Ici 0) := by
    rw [← restrict.image_convexHull, Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ good
    exact none ⟨v, hv, fun x hx => good ⟨x, hx⟩⟩
  obtain ⟨f, u, v, below, uv, above⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (fin.image restrict)) (convex_Ici 0) isClosed_Ici apart
  have neg : v < 0 := by simpa using above 0 (Set.mem_Ici.2 le_rfl)
  have nonneg (b : s → ℝ) (hb : 0 ≤ b) : 0 ≤ f b := not_lt.1 fun lt => by
    simpa [lt.ne] using above ((v / f b) • b) (smul_nonneg (div_pos_of_neg_of_neg neg lt).le hb)
  obtain ⟨a, ha, good⟩ := h (fun x => f fun j => if x = j then 1 else 0) fun x =>
    nonneg _ fun _ => ite_nonneg zero_le_one le_rfl
  have sum : f (restrict a) = ∑ x ∈ s, a x * f fun j => if x = j then 1 else 0 := by
    rw [← sum_coe_sort s]
    refine (f.toLinearMap.pi_apply_eq_sum_univ _).trans (sum_congr rfl fun x _ => ?_)
    simp only [Subtype.ext_iff]; rfl
  linarith [below _ (subset_convexHull ℝ _ ⟨a, ha, rfl⟩)]
