import Mathlib
/-! The row lemma `anti_mod` and the parity-over-Z steps of the fold argument. -/
open Finset Polynomial
namespace PrivateServerProving.ParityRows
set_option linter.unusedSectionVars false

section TensorTest
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def flip (i : I) (u : I → Bool) : I → Bool := Function.update u i (!u i)

theorem flip_flip (i : I) (u : I → Bool) : flip i (flip i u) = u := by
  simp [flip]

theorem half (i : I) (P : (I → Bool) → Prop) [DecidablePred P] (h : ∀ u, P u → ¬ P (flip i u)) :
    2 * (univ.filter P).card ≤ Fintype.card (I → Bool) := by
  have h1 : (univ.filter P).card ≤ (univ.filter fun u => ¬ P u).card := by
    refine card_le_card_of_injOn (flip i) (fun u hu => ?_) (fun u _ v _ e => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu ⊢
      exact h u hu
    · rw [← flip_flip i u, e, flip_flip]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (I → Bool))) P
  rw [card_univ] at h2
  omega

variable {A : Type*} [AddCommGroup A]

/-- subset sum ⟨u, v⟩ for a bit vector u -/
def dot (u : I → Bool) (v : I → A) : A := ∑ i, if u i then v i else 0

theorem dot_flip (i : I) (u : I → Bool) (v : I → A) :
    dot (flip i u) v - dot u v = v i ∨ dot u v - dot (flip i u) v = v i := by
  have e : ∀ w : I → Bool, dot w v = (if w i then v i else 0) + ∑ j ∈ univ.erase i, if w j then v j else 0 :=
    fun w => (add_sum_erase univ (fun j => if w j then v j else 0) (mem_univ i)).symm
  have e2 : (∑ j ∈ univ.erase i, if flip i u j then v j else 0) = ∑ j ∈ univ.erase i, if u j then v j else 0 :=
    sum_congr rfl fun j hj => by simp [flip, Function.update_of_ne (ne_of_mem_erase hj)]
  rw [e (flip i u), e u, e2]
  cases hu : u i <;> simp [flip, hu]

/-- one factor: a coordinate above 2C lets at most half of the bit vectors land within C -/
theorem one_factor (nrm : A → ℕ) (hsub : ∀ a b, nrm (a - b) ≤ nrm a + nrm b)
    (v : I → A) (y : A) (C : ℕ) (i : I) (hi : 2 * C < nrm (v i)) :
    2 * (univ.filter fun u : I → Bool => nrm (dot u v + y) ≤ C).card ≤ Fintype.card (I → Bool) := by
  refine half i _ fun u h1 h2 => ?_
  rcases dot_flip i u v with e | e
  · have := hsub (dot (flip i u) v + y) (dot u v + y)
    rw [add_sub_add_right_eq_sub, e] at this; omega
  · have := hsub (dot u v + y) (dot (flip i u) v + y)
    rw [add_sub_add_right_eq_sub, e] at this; omega

/-- ⟨u ⊗ u', mu⟩ -/
def tens (u : I → Bool) (u' : K → Bool) (mu : I → K → A) : A :=
  ∑ i, ∑ k, if u i && u' k then mu i k else 0

theorem tens_eq (u : I → Bool) (u' : K → Bool) (mu : I → K → A) :
    tens u u' mu = dot u' fun k => dot u fun i => mu i k := by
  unfold tens dot
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  cases u' k <;> simp

theorem tensor_test_abs (nrm : A → ℕ) (hsub : ∀ a b, nrm (a - b) ≤ nrm a + nrm b)
    (mu : I → K → A) (y : A) (B : ℕ) (i : I) (k : K) (h : 4 * B < nrm (mu i k)) :
    4 * (univ.filter fun p : (I → Bool) × (K → Bool) => nrm (tens p.1 p.2 mu + y) ≤ B).card
      ≤ 3 * Fintype.card ((I → Bool) × (K → Bool)) := by
  set bad := univ.filter fun u : I → Bool => nrm (dot u (fun i => mu i k) + 0) ≤ 2 * B with hbad
  have hb : 2 * bad.card ≤ Fintype.card (I → Bool) :=
    one_factor nrm hsub (fun i => mu i k) 0 (2 * B) i (by omega)
  have e : (univ.filter fun p : (I → Bool) × (K → Bool) => nrm (tens p.1 p.2 mu + y) ≤ B).card
      = ∑ u : I → Bool, (univ.filter fun u' : K → Bool => nrm (tens u u' mu + y) ≤ B).card := by
    simp only [card_filter, Fintype.sum_prod_type]
  have pt : ∀ u : I → Bool, 2 * (univ.filter fun u' : K → Bool => nrm (tens u u' mu + y) ≤ B).card
      ≤ Fintype.card (K → Bool) + if u ∈ bad then Fintype.card (K → Bool) else 0 := by
    intro u
    by_cases hu : u ∈ bad
    · have := card_le_univ (univ.filter fun u' : K → Bool => nrm (tens u u' mu + y) ≤ B)
      rw [if_pos hu]; omega
    · rw [if_neg hu]
      simp only [hbad, mem_filter, mem_univ, true_and, add_zero, not_le] at hu
      simp only [tens_eq]
      exact one_factor nrm hsub (fun k => dot u fun i => mu i k) y B k hu
  have s := sum_le_sum fun u (_ : u ∈ (univ : Finset (I → Bool))) => pt u
  rw [← mul_sum, ← e, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
    smul_eq_mul, smul_eq_mul] at s
  rw [Fintype.card_prod]
  nlinarith [Nat.mul_le_mul_right (Fintype.card (K → Bool)) hb]

/-- centred absolute value mod q -/
def cabs {q : ℕ} (a : ZMod q) : ℕ := a.valMinAbs.natAbs

theorem cabs_neg {q : ℕ} (a : ZMod q) : cabs (-a) = cabs a := ZMod.natAbs_valMinAbs_neg a

theorem cabs_sub {q : ℕ} (a b : ZMod q) : cabs (a - b) ≤ cabs a + cabs b := by
  rw [sub_eq_add_neg, ← cabs_neg b]
  exact le_trans (ZMod.natAbs_valMinAbs_add_le a (-b)) (Int.natAbs_add_le _ _)

/-- Any modulus q. -/
theorem anti_mod {q : ℕ} (mu : I → K → ZMod q) (y : ZMod q) (B : ℕ) (i : I) (k : K)
    (h : 4 * B < cabs (mu i k)) :
    4 * (univ.filter fun p : (I → Bool) × (K → Bool) => cabs (tens p.1 p.2 mu + y) ≤ B).card
      ≤ 3 * Fintype.card ((I → Bool) × (K → Bool)) :=
  tensor_test_abs cabs cabs_sub mu y B i k h

/-- Signed form: entries in {0, ±1} with fixed public signs. -/
theorem tensor_test_signed {q : ℕ} (mu : I → K → ZMod q) (y : ZMod q) (B : ℕ) (i : I) (k : K)
    (sg : I → ZMod q) (sg' : K → ZMod q) (hs : ∀ i, sg i = 1 ∨ sg i = -1)
    (hs' : ∀ k, sg' k = 1 ∨ sg' k = -1) (h : 4 * B < cabs (mu i k)) :
    4 * (univ.filter fun p : (I → Bool) × (K → Bool) =>
        cabs ((∑ i, ∑ k, (if p.1 i then sg i else 0) * (if p.2 k then sg' k else 0) * mu i k) + y) ≤ B).card
      ≤ 3 * Fintype.card ((I → Bool) × (K → Bool)) := by
  have := anti_mod (fun i k => sg i * sg' k * mu i k) y B i k (by
    rcases hs i with e | e <;> rcases hs' k with e' | e' <;> simp [e, e', cabs_neg, h])
  convert this using 7 with p
  unfold tens
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  cases p.1 i <;> cases p.2 k <;> simp

/-- kap independent rows, each with its own fixed mask y_j: all pass with probability ≤ (3/4)^kap. -/
theorem tensor_test_rows {q : ℕ} (kap : ℕ) (mu : I → K → ZMod q) (y : Fin kap → ZMod q) (B : ℕ)
    (i : I) (k : K) (h : 4 * B < cabs (mu i k)) :
    4 ^ kap * (univ.filter fun r : Fin kap → (I → Bool) × (K → Bool) =>
        ∀ j, cabs (tens (r j).1 (r j).2 mu + y j) ≤ B).card
      ≤ 3 ^ kap * Fintype.card (Fin kap → (I → Bool) × (K → Bool)) := by
  have e : (univ.filter fun r : Fin kap → (I → Bool) × (K → Bool) =>
        ∀ j, cabs (tens (r j).1 (r j).2 mu + y j) ≤ B)
      = Fintype.piFinset fun j => univ.filter fun p : (I → Bool) × (K → Bool) =>
          cabs (tens p.1 p.2 mu + y j) ≤ B := by
    ext r; simp [Fintype.mem_piFinset]
  rw [e, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  have := prod_le_prod' (s := (univ : Finset (Fin kap))) fun j _ => anti_mod mu (y j) B i k h
  rw [prod_mul_distrib] at this
  simpa using this
end TensorTest

section Par
/-- no wrap: equal mod q and close over Z means equal over Z -/
theorem no_wrap {q : ℕ} (a b : ℤ) (h : (a : ZMod q) = (b : ZMod q)) (hb : |a| + |b| < q) : a = b := by
  have hd : (q : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 h
  have : |b - a| < q := lt_of_le_of_lt (abs_sub b a) (by linarith)
  have := Int.eq_zero_of_abs_lt_dvd hd this
  omega

/-- one coefficient of the last step of the parity argument -/
theorem parity_step {q : ℕ} (t Z p h : ℤ) (hp : p = 0 ∨ p = 1)
    (he : (t : ZMod q) = (Z : ZMod q) + p + 2 * h) (hb : |t| + |Z| + 1 + 2 * |h| < q) :
    t = Z + p + 2 * h ∧ (t : ZMod 2) + (p : ZMod 2) = (Z : ZMod 2) := by
  have e : t = Z + p + 2 * h := by
    refine no_wrap (q := q) _ _ (by push_cast; exact he) ?_
    have h1 : |Z + p + 2 * h| ≤ |Z| + |p| + |2 * h| := abs_add_three _ _ _
    have h2 : |p| ≤ 1 := by rcases hp with rfl | rfl <;> simp
    rw [abs_mul] at h1
    norm_num at h1
    linarith
  refine ⟨e, ?_⟩
  rw [e]; push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination ((p : ZMod 2) + h) * h2

variable {I K : Type*} [Fintype I] [Fintype K]

/-- the fold sum_{i,k} sg_i sg'_k al_i ga_k m[i,k] mod f over a ring -/
noncomputable def fold {R : Type*} [CommRing R] (f : R[X]) (sg : I → R) (sg' : K → R)
    (al : I → R[X]) (ga : K → R[X]) (m : I → K → R) : R[X] :=
  (∑ i, ∑ k, C (sg i * sg' k * m i k) * (al i * ga k)) %ₘ f

theorem fold_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R[X]) (hf : f.Monic)
    (sg : I → R) (sg' : K → R) (al : I → R[X]) (ga : K → R[X]) (m : I → K → R) :
    (fold f sg sg' al ga m).map φ = fold (f.map φ) (fun i => φ (sg i)) (fun k => φ (sg' k))
      (fun i => (al i).map φ) (fun k => (ga k).map φ) (fun i k => φ (m i k)) := by
  unfold fold
  rw [map_modByMonic φ hf]
  simp [Polynomial.map_sum]

/-- Par(mu): centred lift mod 2 -/
def Par {q : ℕ} (a : ZMod q) : ZMod 2 := (a.valMinAbs : ZMod 2)

/-- Parity-over-Z step. f, al, ga are ANY integer lifts (f monic),
mu ANY matrix over Z_q. If t = Zq + p + 2h coefficientwise mod q, where Zq is the fold computed over
Z_q, and the integer fold is bounded so that nothing wraps, then Par(t) + p is coefficient n of the fold of Par(mu) in F2[T]/f. -/
theorem parity_fold {q : ℕ} [NeZero q] (f : ℤ[X]) (hf : f.Monic) (sg : I → ℤ) (sg' : K → ℤ)
    (hs : ∀ i, sg i = 1 ∨ sg i = -1) (hs' : ∀ k, sg' k = 1 ∨ sg' k = -1)
    (al : I → ℤ[X]) (ga : K → ℤ[X]) (mu : I → K → ZMod q) (n : ℕ) (t h : ZMod q) (p : ℤ)
    (hp : p = 0 ∨ p = 1) (BZ B2 B3 : ℕ) (hq : BZ + 2 * B2 + 1 + B3 < q)
    (hZ : |(fold f sg sg' al ga fun i k => (mu i k).valMinAbs).coeff n| ≤ BZ)
    (hh : cabs h ≤ B2) (ht : cabs t ≤ B3)
    (he : t = (fold (f.map (Int.castRingHom (ZMod q))) (fun i => (sg i : ZMod q)) (fun k => (sg' k : ZMod q))
        (fun i => (al i).map (Int.castRingHom (ZMod q))) (fun k => (ga k).map (Int.castRingHom (ZMod q)))
        mu).coeff n + p + 2 * h) :
    Par t + (p : ZMod 2) =
      ((∑ i, ∑ k, C (Par (mu i k)) * ((al i).map (Int.castRingHom (ZMod 2)) *
        (ga k).map (Int.castRingHom (ZMod 2)))) %ₘ f.map (Int.castRingHom (ZMod 2))).coeff n := by
  set Z := fold f sg sg' al ga fun i k => (mu i k).valMinAbs with hZd
  have mq := congrArg (fun P => P.coeff n) (fold_map (Int.castRingHom (ZMod q)) f hf sg sg' al ga
    fun i k => (mu i k).valMinAbs)
  have m2 := congrArg (fun P => P.coeff n) (fold_map (Int.castRingHom (ZMod 2)) f hf sg sg' al ga
    fun i k => (mu i k).valMinAbs)
  simp only [coeff_map, eq_intCast, ZMod.coe_valMinAbs, ← hZd] at mq m2
  have h1 : |h.valMinAbs| ≤ B2 := by rw [← Int.natCast_natAbs]; exact_mod_cast hh
  have h3 : |t.valMinAbs| ≤ B3 := by rw [← Int.natCast_natAbs]; exact_mod_cast ht
  have hq' : (BZ : ℤ) + 2 * B2 + 1 + B3 < q := by exact_mod_cast hq
  have := (parity_step (q := q) t.valMinAbs (Z.coeff n) p h.valMinAbs hp
    (by rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, mq]; exact he) (by linarith)).2
  unfold Par
  rw [this, m2]
  have s1 : ∀ i, ((sg i : ℤ) : ZMod 2) = 1 := fun i => by rcases hs i with e | e <;> rw [e] <;> decide
  have s2 : ∀ k, ((sg' k : ℤ) : ZMod 2) = 1 := fun k => by rcases hs' k with e | e <;> rw [e] <;> decide
  simp [fold, s1, s2]

/-- Without a bound on the quotient H, every remainder passes when q is odd. -/
theorem unbounded_quotient_passes {q : ℕ} (hq : Odd q) (r : ZMod q) : ∃ H : ZMod q, r = 2 * H := by
  obtain ⟨m, rfl⟩ := hq
  refine ⟨(m + 1) * r, ?_⟩
  have : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  push_cast at this
  linear_combination (-r) * this

/-- p1 p2 = P12 + f Q over Z_q with deg P12 < deg f fixes P12 as the
image of the integer remainder; Q needs no bound. -/
theorem P12_determined {q : ℕ} [Fact (1 < q)] (f p1 p2 : ℤ[X]) (hf : f.Monic) (P12 Q : (ZMod q)[X])
    (hd : P12.degree < f.degree)
    (he : p1.map (Int.castRingHom _) * p2.map (Int.castRingHom _) = P12 + f.map (Int.castRingHom _) * Q) :
    P12 = ((p1 * p2) %ₘ f).map (Int.castRingHom (ZMod q)) := by
  rw [map_modByMonic _ hf, Polynomial.map_mul]
  exact ((div_modByMonic_unique Q P12 (hf.map _) ⟨he.symm, by rwa [hf.degree_map]⟩).2).symm

/-- om = Rm + 2h mod q, where Rm is the remainder of v1 v2 - v3 - c0 mod f; om even and everything in range gives D = 0 in
F2[T]/f, i.e. f divides v1 v2 - v3 - c0 mod 2, where v_j = tau_j + p_j. -/
theorem D_zero {q : ℕ} (f v1 v2 v3 c0 : ℤ[X]) (hf : f.Monic) (om h : ℕ → ℤ) (BR B2 B4 : ℤ)
    (hq : BR + 2 * B2 + B4 < q)
    (hR : ∀ n < f.natDegree, |((v1 * v2 - v3 - c0) %ₘ f).coeff n| ≤ BR)
    (hh : ∀ n < f.natDegree, |h n| ≤ B2) (ho : ∀ n < f.natDegree, |om n| ≤ B4 ∧ Even (om n))
    (he : ∀ n < f.natDegree,
      (om n : ZMod q) = (((v1 * v2 - v3 - c0) %ₘ f).coeff n : ℤ) + 2 * (h n : ZMod q)) :
    f.map (Int.castRingHom (ZMod 2)) ∣ (v1 * v2 - v3 - c0).map (Int.castRingHom (ZMod 2)) := by
  rw [← modByMonic_eq_zero_iff_dvd (hf.map _), ← map_modByMonic _ hf]
  ext n
  rw [coeff_map, coeff_zero]
  by_cases hn : n < f.natDegree
  · have e : om n = ((v1 * v2 - v3 - c0) %ₘ f).coeff n + 2 * h n := by
      refine no_wrap (q := q) _ _ (by push_cast; exact he n hn) ?_
      have h1 := abs_add_le (((v1 * v2 - v3 - c0) %ₘ f).coeff n) (2 * h n)
      rw [abs_mul] at h1
      norm_num at h1
      linarith [hR n hn, hh n hn, (ho n hn).1]
    obtain ⟨m, hm⟩ := (ho n hn).2
    rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨m - h n, by push_cast; linarith⟩
  · have : ((v1 * v2 - v3 - c0) %ₘ f).coeff n = 0 := by
      refine coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_modByMonic_lt _ hf) ?_)
      exact le_trans degree_le_natDegree (by exact_mod_cast not_lt.mp hn)
    simp [this]

/-- For q prime, p (p - 1) = 0 forces p to be a bit; `bit_composite` shows that q = 15 fails. -/
theorem bit_prime {q : ℕ} [Fact q.Prime] (p : ZMod q) (h : p * (p - 1) = 0) : p = 0 ∨ p = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)
theorem bit_composite : ∃ p : ZMod 15, p * (p - 1) = 0 ∧ p ≠ 0 ∧ p ≠ 1 := ⟨6, by decide⟩

/-! ### General weights (sums of tensors), coefficient form, |Rm| bound, index law -/
noncomputable def foldW {R : Type*} [CommRing R] (f : R[X]) (wt : I → K → R[X]) (m : I → K → R) : R[X] :=
  (∑ i, ∑ k, C (m i k) * wt i k) %ₘ f

theorem foldW_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R[X]) (hf : f.Monic)
    (wt : I → K → R[X]) (m : I → K → R) :
    (foldW f wt m).map φ = foldW (f.map φ) (fun i k => (wt i k).map φ) (fun i k => φ (m i k)) := by
  unfold foldW
  rw [map_modByMonic φ hf]
  simp [Polynomial.map_sum]

/-- each coefficient of the fold is a linear form in the entries of m -/
theorem foldW_coeff {R : Type*} [CommRing R] (f : R[X]) (wt : I → K → R[X]) (m : I → K → R) (n : ℕ) :
    (foldW f wt m).coeff n = ∑ i, ∑ k, m i k * (wt i k %ₘ f).coeff n := by
  unfold foldW
  rw [← modByMonicHom_apply]
  simp only [map_sum, ← smul_eq_C_mul, map_smul, modByMonicHom_apply, finset_sum_coeff, coeff_smul,
    smul_eq_mul]

theorem parity_fold_general {q : ℕ} [NeZero q] (f : ℤ[X]) (hf : f.Monic) (sg : I → K → ℤ)
    (hs : ∀ i k, sg i k = 1 ∨ sg i k = -1) (wt : I → K → ℤ[X]) (mu : I → K → ZMod q) (n : ℕ)
    (t h : ZMod q) (p : ℤ) (hp : p = 0 ∨ p = 1) (BZ B2 B3 : ℕ) (hq : BZ + 2 * B2 + 1 + B3 < q)
    (hZ : |(foldW f wt fun i k => sg i k * (mu i k).valMinAbs).coeff n| ≤ BZ)
    (hh : cabs h ≤ B2) (ht : cabs t ≤ B3)
    (he : t = (foldW (f.map (Int.castRingHom (ZMod q))) (fun i k => (wt i k).map (Int.castRingHom (ZMod q)))
        fun i k => (sg i k : ZMod q) * mu i k).coeff n + p + 2 * h) :
    Par t + (p : ZMod 2) = (foldW (f.map (Int.castRingHom (ZMod 2)))
      (fun i k => (wt i k).map (Int.castRingHom (ZMod 2))) fun i k => Par (mu i k)).coeff n := by
  set Z := foldW f wt fun i k => sg i k * (mu i k).valMinAbs with hZd
  have mq := congrArg (fun P => P.coeff n) (foldW_map (Int.castRingHom (ZMod q)) f hf wt
    fun i k => sg i k * (mu i k).valMinAbs)
  have m2 := congrArg (fun P => P.coeff n) (foldW_map (Int.castRingHom (ZMod 2)) f hf wt
    fun i k => sg i k * (mu i k).valMinAbs)
  have s1 : ∀ i k, ((sg i k : ℤ) : ZMod 2) = 1 := fun i k => by
    rcases hs i k with e | e <;> rw [e] <;> decide
  simp only [coeff_map, eq_intCast, Int.cast_mul, ZMod.coe_valMinAbs, ← hZd] at mq
  simp only [coeff_map, eq_intCast, Int.cast_mul, s1, one_mul, ← hZd] at m2
  have h1 : |h.valMinAbs| ≤ B2 := by rw [← Int.natCast_natAbs]; exact_mod_cast hh
  have h3 : |t.valMinAbs| ≤ B3 := by rw [← Int.natCast_natAbs]; exact_mod_cast ht
  have hq' : (BZ : ℤ) + 2 * B2 + 1 + B3 < q := by exact_mod_cast hq
  have := (parity_step (q := q) t.valMinAbs (Z.coeff n) p h.valMinAbs hp
    (by rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, mq]; exact he) (by linarith)).2
  unfold Par
  rw [this, m2]

/-- a 0/1 lift of an element of F2[T]/f -/
def Lift (f a : ℤ[X]) : Prop := a.degree < f.degree ∧ ∀ n, a.coeff n = 0 ∨ a.coeff n = 1

theorem Rm_bound (f t1 t2 t3 p1 p2 p3 c0 : ℤ[X]) (hf : f.Monic) (w0 : ℤ)
    (hw : ∀ a b, Lift f a → Lift f b → ∀ n, |((a * b) %ₘ f).coeff n| ≤ w0)
    (h1 : Lift f t1) (h2 : Lift f t2) (h3 : Lift f t3) (g1 : Lift f p1) (g2 : Lift f p2)
    (g3 : Lift f p3) (hc : Lift f c0) (n : ℕ) :
    |(((t1 + p1) * (t2 + p2) - (t3 + p3) - c0) %ₘ f).coeff n| ≤ 4 * w0 + 3 := by
  have e : (t1 + p1) * (t2 + p2) - (t3 + p3) - c0
      = t1 * t2 + t1 * p2 + p1 * t2 + p1 * p2 - t3 - p3 - c0 := by ring
  rw [e]
  simp only [sub_modByMonic, add_modByMonic, (modByMonic_eq_self_iff hf).2 h3.1,
    (modByMonic_eq_self_iff hf).2 g3.1, (modByMonic_eq_self_iff hf).2 hc.1, coeff_sub, coeff_add]
  have a := abs_le.mp (hw _ _ h1 h2 n)
  have b := abs_le.mp (hw _ _ h1 g2 n)
  have c := abs_le.mp (hw _ _ g1 h2 n)
  have d := abs_le.mp (hw _ _ g1 g2 n)
  have := h3.2 n
  have := g3.2 n
  have := hc.2 n
  rw [abs_le]; omega

/-- index law: accepted-at-i plus the draw after k rejections equals c_i -/
theorem index_law (a : ℝ) (i k : ℕ) (h : 1 - (1 - a) ^ k ≠ 0) :
    (1 - a) ^ i * a + (1 - a) ^ k * ((1 - a) ^ i * a / (1 - (1 - a) ^ k))
      = (1 - a) ^ i * a / (1 - (1 - a) ^ k) := by
  field_simp; ring
end Par

#print axioms one_factor
#print axioms foldW_coeff
#print axioms parity_fold_general
#print axioms Rm_bound
#print axioms index_law
#print axioms anti_mod
#print axioms tensor_test_signed
#print axioms tensor_test_rows
#print axioms parity_step
#print axioms parity_fold
#print axioms unbounded_quotient_passes
#print axioms P12_determined
#print axioms D_zero
#print axioms bit_prime
#print axioms bit_composite
end PrivateServerProving.ParityRows
