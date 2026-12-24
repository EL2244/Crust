import Mathlib
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Polynomial Finset
namespace ZeroErrorEncodings
variable {F : Type*} {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

section ring
variable [CommRing F] [AddCommGroup V] [Module F V]
/-- P_C -/
noncomputable def PC (c : ι → F) : F[X] := ∏ e, (X - C (c e))
/-- the pairing <q,U> over coordinates 0..N -/
noncomputable def pair (N : ℕ) (U : ℕ → V) : F[X] →ₗ[F] V where
  toFun q := ∑ i ∈ range (N+1), q.coeff i • U i
  map_add' := by intro a b; simp [add_smul, sum_add_distrib]
  map_smul' := by intro a b; simp [smul_sum, mul_smul]
/-- noise on c: coordinate i is sum_e c_e^i r_e -/
def noise (c : ι → F) (r : ι → V) : ℕ → V := fun i => ∑ e, c e ^ i • r e
/-- (0,..,0,G,Y) -/
def payload (N : ℕ) (G Y : V) : ℕ → V := fun i => if i = N then Y else if i + 1 = N then G else 0

lemma pair_add (N) (U W : ℕ → V) (q : F[X]) : pair N (U + W) q = pair N U q + pair N W q := by
  simp [pair, smul_add, sum_add_distrib]

lemma pair_noise (N) (c : ι → F) (r : ι → V) (q : F[X]) (h : q.natDegree ≤ N) :
    pair N (noise c r) q = ∑ e, q.eval (c e) • r e := by
  simp only [pair, noise, LinearMap.coe_mk, AddHom.coe_mk, smul_sum, ← mul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_smul, eval_eq_sum_range' (Nat.lt_succ_of_le h)]

lemma PC_eval (c : ι → F) (e) : (PC c).eval (c e) = 0 := by
  rw [PC, eval_prod]; exact prod_eq_zero (mem_univ e) (by simp)

lemma PC_monic (c : ι → F) : (PC c).Monic := monic_prod_X_sub_C _ _
lemma PC_deg [Nontrivial F] (c : ι → F) : (PC c).natDegree = Fintype.card ι := by
  rw [PC, natDegree_finset_prod_X_sub_C_eq_card]; rfl

/-- P_C kills the noise, with or without collisions. -/
theorem kills [Nontrivial F] (c : ι → F) (r : ι → V) :
    pair (Fintype.card ι) (noise c r) (PC c) = 0 := by
  rw [pair_noise _ _ _ _ (PC_deg c).le]; simp [PC_eval]

lemma pair_payload [Nontrivial F] [Nonempty ι] (c : ι → F) (G Y : V) :
    pair (Fintype.card ι) (payload (Fintype.card ι) G Y) (PC c) = Y - (∑ e, c e) • G := by
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  have h1 : (PC c).coeff (M+1) = 1 := by
    have := (PC_monic c).coeff_natDegree; rwa [PC_deg, hM] at this
  have h2 : (PC c).coeff M = -∑ e, c e := by
    have := prod_X_sub_C_coeff_card_pred (univ : Finset ι) c (by simp [Fintype.card_pos])
    rwa [card_univ, hM] at this
  simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, hM, sum_range_succ, h1, h2, payload]
  rw [sum_eq_zero]
  · simp [sub_eq_neg_add]
  · intro i hi
    have := mem_range.1 hi
    rw [if_neg (by omega), if_neg (by omega), smul_zero]

/-- Perfect correctness over any nontrivial commutative ring: A = c on Sᶜ, B = c on S,
no distinctness assumed. U is the sum of the two parties' vectors. -/
theorem correct [Nontrivial F] [Nonempty ι] (c : ι → F) (S : Finset ι) (β : F)
    (hB : ∑ e ∈ S, c e = -β) (Xv G : V) (r : ι → V) :
    pair (Fintype.card ι)
      ((payload (Fintype.card ι) G (Xv + (∑ e ∈ Sᶜ, c e) • G) + fun i => ∑ e ∈ Sᶜ, c e ^ i • r e)
        + fun i => ∑ e ∈ S, c e ^ i • r e) (PC c) = Xv + β • G := by
  have : ((fun i => ∑ e ∈ Sᶜ, c e ^ i • r e) + fun i => ∑ e ∈ S, c e ^ i • r e) = noise c r := by
    funext i; simp [noise, sum_compl_add_sum]
  rw [add_assoc, this, pair_add, kills, pair_payload, ← sum_compl_add_sum S, hB]
  module
end ring

section field
variable [Field F] [AddCommGroup V] [Module F V]

lemma pair_X_pow (N i) (h : i ≤ N) (U : ℕ → V) : pair N U ((X : F[X]) ^ i) = U i := by
  simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow, ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq', if_pos (mem_range.2 (by omega))]

/-- distinct elements: every U in the hyperplane is the noise of exactly one r. -/
theorem spans (c : ι → F) (hc : Function.Injective c) (U : ℕ → V)
    (hU : pair (Fintype.card ι) U (PC c) = 0) :
    ∃! r : ι → V, ∀ i ≤ Fintype.card ι, noise c r i = U i := by
  have hinj : Set.InjOn c (univ : Finset ι) := hc.injOn
  have key : ∀ q : F[X], q.degree < (Fintype.card ι : ℕ) →
      ∑ e, q.eval (c e) • pair (Fintype.card ι) U (Lagrange.basis univ c e)
        = pair (Fintype.card ι) U q := by
    intro q hq
    conv_rhs => rw [Lagrange.eq_interpolate (s := univ) (f := q) hinj (by simpa using hq)]
    simp only [Lagrange.interpolate_apply, map_sum, ← smul_eq_C_mul, map_smul]
  refine ⟨fun e => pair (Fintype.card ι) U (Lagrange.basis univ c e), ?_, ?_⟩
  · intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · have := key (X ^ i) (by rw [degree_X_pow]; exact_mod_cast hi)
      rw [pair_X_pow _ _ hi.le] at this
      simpa [noise] using this
    · have hd : (X ^ Fintype.card ι : F[X]).degree = (PC c).degree := by
        rw [degree_X_pow, degree_eq_natDegree (PC_monic c).ne_zero, PC_deg]
      have := key (X ^ Fintype.card ι - PC c) (by
        have := degree_sub_lt hd (monic_X_pow _).ne_zero (by rw [monic_X_pow, PC_monic])
        rwa [degree_X_pow] at this)
      rw [map_sub, hU, pair_X_pow _ _ le_rfl] at this
      simpa [noise, PC_eval] using this
  · intro r hr
    funext e
    have h1 : pair (Fintype.card ι) U (Lagrange.basis univ c e)
        = pair (Fintype.card ι) (noise c r) (Lagrange.basis univ c e) := by
      simp only [pair, LinearMap.coe_mk, AddHom.coe_mk]
      exact sum_congr rfl fun i hi => by rw [hr i (Nat.lt_succ_iff.1 (mem_range.1 hi))]
    rw [h1, pair_noise _ _ _ _ (by rw [Lagrange.natDegree_basis hinj (mem_univ e)]; simp),
      sum_eq_single e]
    · rw [Lagrange.eval_basis_self hinj (mem_univ e), one_smul]
    · intro b _ hb; rw [Lagrange.eval_basis_of_ne hb.symm (mem_univ b), zero_smul]
    · simp

/-- Newton: power sums 1..D determine P_C when 1..D are nonzero in F (p > D). -/
theorem newton (c d : ι → F) (hp : ∀ k : ℕ, 0 < k → k ≤ Fintype.card ι → (k : F) ≠ 0)
    (h : ∀ k, 0 < k → k ≤ Fintype.card ι → ∑ e, c e ^ k = ∑ e, d e ^ k) : PC c = PC d := by
  have E : ∀ k, k ≤ Fintype.card ι → MvPolynomial.aeval c (MvPolynomial.esymm ι F k)
      = MvPolynomial.aeval d (MvPolynomial.esymm ι F k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · simp
      apply mul_left_cancel₀ (hp k k0 hk)
      have hc := congrArg (MvPolynomial.aeval c) (MvPolynomial.mul_esymm_eq_sum ι F k)
      have hd := congrArg (MvPolynomial.aeval d) (MvPolynomial.mul_esymm_eq_sum ι F k)
      simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one, MvPolynomial.psum,
        MvPolynomial.aeval_X] at hc hd
      rw [hc, hd]; congr 1
      refine sum_congr rfl fun a ha => ?_
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (by omega), h a.2 (by omega) (by omega)]
  have P : ∀ c : ι → F, PC c = ((univ.val.map c).map fun t => X - C t).prod := by
    intro c; rw [Multiset.map_map]; rfl
  ext j
  by_cases hj : j ≤ Fintype.card ι
  · rw [P, P, Multiset.prod_X_sub_C_coeff _ (by simpa using hj),
      Multiset.prod_X_sub_C_coeff _ (by simpa using hj)]
    simp only [← MvPolynomial.aeval_esymm_eq_multiset_esymm ι F, Multiset.card_map, card_val, card_univ]
    rw [E _ (Nat.sub_le _ _)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [PC_deg]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [PC_deg]; omega)]
end field
/-- instance with a collision (c = 3,3 in Z/7, b = 1, beta = 4) -/
example (x g : ZMod 7) (r : Fin 2 → ZMod 7) :=
  @correct (ZMod 7) (ZMod 7) (Fin 2) _ _ _ _ _ ⟨0, 1, by decide⟩ _ ![3,3] {1} 4 (by decide) x g r
example : ∃! r : Fin 2 → ℚ, ∀ i ≤ Fintype.card (Fin 2), noise ![(1:ℚ),2] r i = noise ![(1:ℚ),2] ![5,7] i :=
  spans _ (by intro a b; fin_cases a <;> fin_cases b <;> simp) _ (kills _ _)
end ZeroErrorEncodings
#print axioms ZeroErrorEncodings.kills
#print axioms ZeroErrorEncodings.correct
#print axioms ZeroErrorEncodings.spans
#print axioms ZeroErrorEncodings.newton
