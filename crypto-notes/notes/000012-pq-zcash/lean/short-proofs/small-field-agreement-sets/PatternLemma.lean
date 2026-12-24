import Mathlib
/-! The lemma on patterns. -/
open Polynomial Finset
open scoped Classical
namespace ShortAgreementSets
variable {F : Type*} [Field F]

/-- weight 1 / Z_S'(x) -/
noncomputable def wt (S : Finset F) (x : F) : F := (∏ y ∈ S.erase x, (x - y))⁻¹

lemma wt_ne (S : Finset F) (x : F) : wt S x ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 (ne_of_mem_erase hy).symm)

lemma synd_zero (S : Finset F) (p : F[X]) (hp : p.natDegree + 1 < #S) :
    ∑ x ∈ S, wt S x * p.eval x = 0 := by
  have h := Lagrange.coeff_eq_sum (s := S) (v := id) (Set.injOn_id _) (P := p)
    (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : p.natDegree < #S)))
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h
  rw [h]
  exact sum_congr rfl fun x _ => by simp [wt, div_eq_inv_mul]

/-- the locator matrix of a sequence -/
def loc {R : Type*} [CommRing R] (d : ℕ) (s : ℕ → R) (x : R) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j => if (i : ℕ) < d then s (i + j) else x ^ (j : ℕ)

lemma loc_det (d : ℕ) (R : Finset F) (β : F → F) (hβ : ∀ y ∈ R, β y ≠ 0) (s : ℕ → F)
    (hs : ∀ i < 2 * d, s i = ∑ y ∈ R, β y * y ^ i) (x : F) (hR : #R ≤ d) :
    (loc d s x).det = 0 ↔ #(insert x R) ≤ d := by
  have key : ∀ (c : Fin (d + 1) → F) (i : Fin (d + 1)), (loc d s x).mulVec c i =
      if (i : ℕ) < d then ∑ y ∈ R, β y * y ^ (i : ℕ) * ∑ j : Fin (d + 1), c j * y ^ (j : ℕ)
      else ∑ j : Fin (d + 1), c j * x ^ (j : ℕ) := fun c i => by
    simp only [Matrix.mulVec, dotProduct, loc, Matrix.of_apply]
    split_ifs with h
    · simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [hs _ (by have := j.2; omega), sum_mul]
      exact sum_congr rfl fun y _ => by ring
    · exact sum_congr rfl fun j _ => mul_comm _ _
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨c, hc, h0⟩
    by_contra hcard
    have hx : x ∉ R := fun h => hcard (by rwa [insert_eq_of_mem h])
    rw [card_insert_of_notMem hx] at hcard
    let D : F[X] := ∑ j : Fin (d + 1), C (c j) * X ^ (j : ℕ)
    have hD : ∀ y, D.eval y = ∑ j : Fin (d + 1), c j * y ^ (j : ℕ) := fun y => by
      simp [D, eval_finsetSum]
    have hdeg : D.natDegree ≤ d :=
      natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_X_pow_le _ _).trans l.is_le
    have h1 : ∀ y ∈ R, D.eval y = 0 := fun y hy => by
      let p : F[X] := ∏ z ∈ R.erase y, (X - C z)
      have hp : p.natDegree < d := by
        have := natDegree_finsetProd_X_sub_C_eq_card (R.erase y) (fun z : F => z)
        have h2 := card_erase_of_mem hy
        have h3 := card_pos.2 ⟨y, hy⟩
        simp only [p]; omega
      have h2 : ∑ z ∈ R, β z * p.eval z * D.eval z = 0 := by
        simp only [eval_eq_sum_range' hp, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_eq_zero fun i hi => ?_
        have h3 := congrFun h0 ⟨i, by have := mem_range.1 hi; omega⟩
        rw [key, if_pos (mem_range.1 hi)] at h3
        simp only [← hD, Pi.zero_apply] at h3
        rw [← mul_zero (p.coeff i), ← h3, mul_sum]
        exact sum_congr rfl fun z _ => by ring
      rw [sum_eq_single_of_mem y hy fun z hz hzy => by
        simp only [p, eval_prod]
        rw [prod_eq_zero (mem_erase.2 ⟨hzy, hz⟩) (by simp)]; ring] at h2
      refine (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (hβ y hy) ?_)
      simp only [p, eval_prod]
      exact prod_ne_zero_iff.2 fun z hz => by simpa using sub_ne_zero.2 (ne_of_mem_erase hz).symm
    have h2 : D.eval x = 0 := by
      have h3 := congrFun h0 (Fin.last d)
      rw [key, if_neg (by simp)] at h3
      rw [hD]; exact h3
    have h3 : D = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D (insert x R)
      (fun y hy => by rcases mem_insert.1 hy with rfl | hy; exacts [h2, h1 y hy])
      (by rw [card_insert_of_notMem hx]; omega)
    exact hc (funext fun j => by
      simpa [D, coeff_X_pow, Fin.val_inj] using congrArg (coeff · j) h3)
  · intro h
    let D : F[X] := ∏ z ∈ insert x R, (X - C z)
    have hdeg : D.natDegree < d + 1 := by
      have := natDegree_finsetProd_X_sub_C_eq_card (insert x R) (fun z : F => z)
      simp only [D]; omega
    have hD : ∀ y ∈ insert x R, ∑ j : Fin (d + 1), D.coeff j * y ^ (j : ℕ) = 0 := fun y hy => by
      rw [Fin.sum_univ_eq_sum_range (fun j => D.coeff j * y ^ j), ← eval_eq_sum_range' hdeg]
      simp only [D, eval_prod]
      exact prod_eq_zero hy (by simp)
    refine ⟨fun j => D.coeff j, fun e => ?_, funext fun i => ?_⟩
    · have hm : D.Monic := monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z
      exact one_ne_zero (hm.coeff_natDegree.symm.trans (congrFun e ⟨_, hdeg⟩))
    · rw [key]
      split_ifs
      · exact sum_eq_zero fun y hy => by rw [hD y (mem_insert_of_mem hy), mul_zero]
      · exact hD x (mem_insert_self _ _)

/-- a multiplicative filtration of an algebra -/
structure Filt (F R : Type*) [Field F] [CommRing R] [Algebra F R] where
  P : ℕ → Submodule F R
  mono : Monotone P
  one : 1 ∈ P 0
  mul : ∀ {i j p q}, p ∈ P i → q ∈ P j → p * q ∈ P (i + j)

variable {R : Type*} [CommRing R] [Algebra F R]

lemma Filt.prod (Φ : Filt F R) {ι : Type*} (s : Finset ι) (f : ι → R) (n : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ Φ.P (n i)) : ∏ i ∈ s, f i ∈ Φ.P (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact Φ.mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Filt.const (Φ : Filt F R) (x : F) : algebraMap F R x ∈ Φ.P 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; exact (Φ.P 0).smul_mem _ Φ.one

lemma Filt.loc (Φ : Filt F R) (d : ℕ) (s : ℕ → R) (hs : ∀ i, s i ∈ Φ.P 1) (x : F) :
    (loc d s (algebraMap F R x)).det ∈ Φ.P d := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := Φ.prod univ (fun i : Fin (d + 1) => (ShortAgreementSets.loc d s (algebraMap F R x)).transpose (σ i) i)
    (fun i => if (i : ℕ) < d then 1 else 0) fun i _ => by
      simp only [Matrix.transpose_apply, ShortAgreementSets.loc, Matrix.of_apply]
      split_ifs
      · exact hs _
      · rw [← map_pow]; exact Φ.const _
  rwa [Fin.sum_univ_castSucc, if_neg (by simp), sum_congr rfl fun i _ => if_pos (by simp),
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_zero] at this

/-- **Patterns.** Points are algebra maps ev a; W x is the word at x; A0 the first coordinate;
f a the fit of degree below k; T a its agreement set in S. -/
theorem patterns {ι : Type*} [Fintype ι] (S : Finset F) {k r s : ℕ} (hk : 1 ≤ k)
    (hS : k + 2 * r ≤ #S) (ev : ι → R →ₐ[F] F) (W : F → R) (A0 : R) (f : ι → F[X])
    (hf : ∀ a, (f a).degree < k) (T : ι → Finset F)
    (hT : ∀ a, T a = S.filter fun x => ev a (W x) = (f a).eval x) (hc : ∀ a, #S ≤ #(T a) + r)
    (hs : ∀ a, #{b | T b = T a} ≤ s) (h0 : ∀ a b, T a = T b → ev a A0 = ev b A0 → a = b)
    (Φ Ψ : Filt F R) (hW : ∀ x, W x ∈ Φ.P 1) (hA : A0 ∈ Ψ.P 1)
    (N : Submodule F R) [Module.Finite F N]
    (hN : ∀ p ∈ Φ.P ((#S - r) * r), ∀ q ∈ Ψ.P (s - 1), p * q ∈ N) :
    Fintype.card ι ≤ Module.finrank F N := by
  let syn : ℕ → R := fun i => ∑ x ∈ S, (wt S x * x ^ i) • W x
  let e : ι → ℕ := fun a => #(S \ T a)
  have hTS : ∀ a, T a ⊆ S := fun a => hT a ▸ filter_subset _ _
  have he : ∀ a, e a + #(T a) = #S := fun a => card_sdiff_add_card_eq_card (hTS a)
  have her : ∀ a, e a ≤ r := fun a => by have := he a; have := hc a; omega
  have hdet : ∀ a d x, e a ≤ d → d ≤ r →
      (ev a (loc d syn (algebraMap F R x)).det = 0 ↔ #(insert x (S \ T a)) ≤ d) := by
    intro a d x h1 h2
    rw [← loc_det d (S \ T a) (fun y => wt S y * (ev a (W y) - (f a).eval y)) (fun y hy =>
      mul_ne_zero (wt_ne _ _) (sub_ne_zero.2 fun h => (mem_sdiff.1 hy).2
        (hT a ▸ mem_filter.2 ⟨(mem_sdiff.1 hy).1, h⟩))) (fun i => ev a (syn i)) ?_ x h1,
      AlgHom.map_det]
    · refine Eq.congr_left (congrArg _ ?_)
      ext i j
      simp [loc, apply_ite (ev a)]
    · intro i hi
      have hd : (f a).natDegree < k := by
        by_cases h : f a = 0
        · rw [h, natDegree_zero]; exact hk
        · exact (natDegree_lt_iff_degree_lt h).2 (hf a)
      have h3 := synd_zero S (X ^ i * f a) (by
        have := natDegree_mul_le (p := (X ^ i : F[X])) (q := f a)
        rw [natDegree_X_pow] at this; omega)
      rw [sum_subset sdiff_subset fun y hy hy' => by
        have : y ∈ T a := by by_contra h; exact hy' (mem_sdiff.2 ⟨hy, h⟩)
        rw [hT] at this
        rw [(mem_filter.1 this).2]; ring]
      simp only [syn, map_sum, map_smul, smul_eq_mul]
      rw [← sub_zero (∑ x ∈ S, _), ← h3, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by simp only [eval_mul, eval_pow, eval_X]; ring
  let G : ι → R := fun a => (∏ x ∈ T a, (loc (e a) syn (algebraMap F R x)).det) *
    ∏ b ∈ ({b | T b = T a} : Finset ι).erase a, (A0 - algebraMap F R (ev b A0))
  have hG : ∀ a, G a ∈ N := fun a => by
    refine hN _ (Φ.mono ?_ (Φ.prod _ _ (fun _ => e a) fun x _ => Φ.loc _ _ (fun i =>
      Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hW x)) x)) _
      (Ψ.mono ?_ (Ψ.prod _ _ (fun _ => 1) fun b _ => Submodule.sub_mem _ hA
        (Ψ.mono (zero_le_one) (Ψ.const _))))
    · rw [sum_const, smul_eq_mul]
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (her a)
      obtain ⟨l, hl⟩ : ∃ l, #S = 2 * r + l := ⟨#S - 2 * r, by omega⟩
      have h1 : #(T a) = e a + 2 * j + l := by have := he a; omega
      have h2 : #S - r = e a + j + l := by omega
      rw [h1, h2, hj]; nlinarith [Nat.zero_le (j * j), Nat.zero_le (l * j)]
    · rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (by simp)]
      have := hs a; omega
  have h1 : ∀ a, ev a (G a) ≠ 0 := fun a => by
    simp only [G, map_mul, map_prod]
    refine mul_ne_zero (prod_ne_zero_iff.2 fun x hx h => ?_) (prod_ne_zero_iff.2 fun b hb h => ?_)
    · rw [hdet a _ x le_rfl (her a), card_insert_of_notMem (by simp [hx])] at h
      exact absurd h (by simp [e])
    · rw [map_sub, AlgHom.commutes, sub_eq_zero] at h
      exact (mem_erase.1 hb).1 (h0 b a (by simpa using (mem_erase.1 hb).2) h.symm)
  have h2 : ∀ a b, b ≠ a → e b ≤ e a → ev b (G a) = 0 := fun a b hne hle => by
    simp only [G, map_mul, map_prod]
    by_cases h : T b = T a
    · rw [prod_eq_zero (i := b) (s := Finset.erase _ a) (by simp [hne, h]) (by simp), mul_zero]
    · have : ∃ x ∈ T a, #(insert x (S \ T b)) ≤ e a := by
        by_cases h3 : T a ⊆ T b
        · obtain ⟨x, hx⟩ : (T a).Nonempty := card_pos.1 (by have := hc a; omega)
          have := card_lt_card (HasSubset.Subset.ssubset_of_ne h3 (Ne.symm h))
          have := card_insert_le x (S \ T b)
          have := he a; have := he b
          exact ⟨x, hx, by simp only [e] at *; omega⟩
        · obtain ⟨x, hx, hx'⟩ := not_subset.1 h3
          exact ⟨x, hx, by rw [insert_eq_of_mem (mem_sdiff.2 ⟨hTS a hx, hx'⟩)]; exact hle⟩
      obtain ⟨x, hx, hx'⟩ := this
      rw [prod_eq_zero hx ((hdet b _ x hle (her a)).2 hx'), zero_mul]
  refine LinearIndependent.fintype_card_le_finrank (b := fun a => (⟨G a, hG a⟩ : N)) ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc0
  by_contra hne
  obtain ⟨b, hb, hmin⟩ := exists_min_image {a | c a ≠ 0} e (by
    obtain ⟨a, ha⟩ := not_forall.1 hne; exact ⟨a, by simpa using ha⟩)
  have h3 := congrArg (fun v : N => ev b (v : R)) hc0
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul,
    Submodule.coe_zero, map_zero] at h3
  rw [sum_eq_single b (fun a _ hab => by
    by_cases h : c a = 0
    · rw [h, zero_mul]
    · rw [h2 a b hab.symm (hmin a (by simpa using h)), mul_zero]) (by simp)] at h3
  exact mul_ne_zero (by simpa using hb) (h1 b) h3
#print axioms patterns
end ShortAgreementSets
