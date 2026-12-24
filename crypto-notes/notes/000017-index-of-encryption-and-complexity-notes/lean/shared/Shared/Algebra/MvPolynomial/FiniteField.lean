import Shared.Algebra.MvPolynomial.Nullstellensatz

/-!
# Polynomial functions over a finite field

Over a field with `q` elements, every function is given by exactly one polynomial whose exponents are below `q`. From this
come the dimension and the least weight of the functions of degree at most `d`. A function of degree below `(q - 1) n` sums
to zero.
-/

noncomputable section

open Finset MvPolynomial

variable {σ ι Ω F : Type*} [Fintype σ] [Field F] [Fintype F] {d : ℕ} {f : (σ → F) → F}

local notation "q" => Fintype.card F

private theorem exists_small_exponent (k : ℕ) : ∃ j : Fin q, j ≤ k ∧ ∀ a : F, a ^ k = a ^ (j : ℕ) := by
  induction k with
  | zero => exact ⟨⟨0, Fintype.card_pos⟩, le_rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨j, hj, h⟩ := ih
    obtain hq | hq := (Nat.succ_le_of_lt j.2).lt_or_eq
    · exact ⟨⟨_, hq⟩, Nat.succ_le_succ hj, fun a => by simp [pow_succ, h]⟩
    · exact ⟨⟨1, Fintype.one_lt_card⟩, by simp, fun a => by
        rw [pow_succ, h, ← pow_succ, ← Nat.succ_eq_add_one, hq, FiniteField.pow_card, pow_one]⟩

/-- The monomials with exponents below `q` span the functions of low degree. -/
theorem lowDegree_eq_span : lowDegree σ F d =
    Submodule.span F ((fun (s : σ → Fin q) (x : σ → F) => ∏ i, x i ^ (s i : ℕ)) '' {s | ∑ i, (s i : ℕ) ≤ d}) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro f ⟨p, hp, ep⟩
    choose r hr e using exists_small_exponent (F := F)
    have : f = ∑ s ∈ p.support, p.coeff s • fun x : σ → F => ∏ i, x i ^ (r (s i) : ℕ) := by
      ext x; simp [ep, eval_eq', ← e]
    exact this ▸ Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ <| Submodule.subset_span
      ⟨fun i => r (s i), (sum_le_sum fun i _ => hr _).trans ((sum_le_totalDegree hs).trans hp), rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (HasDegreeLEIn.prod fun i _ => (hasDegreeLE_apply i).pow (s i)).mono (by simpa using hs)

omit [Fintype F] in
theorem MvPolynomial.eval_monomial_equivFunOnFinite (x : σ → F) (s : σ → ℕ) (a : F) :
    eval x (monomial (Finsupp.equivFunOnFinite.symm s) a) = a * ∏ i, x i ^ s i := by simp [eval_monomial]

theorem HasDegreeLE.exists_reduced (hf : HasDegreeLE f d) :
    ∃ p : MvPolynomial σ F, (∀ i, degreeOf i p < q) ∧ p.totalDegree ≤ d ∧ ∀ x, f x = eval x p := by
  rw [← mem_lowDegree, lowDegree_eq_span] at hf
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, fun _ => Fintype.card_pos, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨⟨p, rp, hp, ep⟩, r, rr, hr, er⟩ := And.intro hf hg
    exact ⟨p + r, fun i => (degreeOf_add_le ..).trans_lt (max_lt (rp i) (rr i)), totalDegree_add_le hp hr,
      by simp [ep, er]⟩
  | smul a f _ hf =>
    obtain ⟨p, rp, hp, ep⟩ := hf
    exact ⟨a • p, fun i => (degreeOf_smul_le ..).trans_lt (rp i), (totalDegree_smul_le ..).trans hp, by simp [ep]⟩
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    exact ⟨monomial (Finsupp.equivFunOnFinite.symm fun i => s i) 1, fun i => (degreeOf_monomial_le ..).trans_lt (s i).2,
      (totalDegree_monomial_le ..).trans ((Finsupp.sum_id_eq_sum _).trans_le hs), by simp [eval_monomial]⟩

/-- Every function is a polynomial. -/
theorem hasDegreeLE_card (f : (σ → F) → F) : HasDegreeLE f ((q - 1) * Fintype.card σ) := by
  classical exact ⟨lowDegreeExtension (fun _ => univ) f, (totalDegree_lowDegreeExtension_le ..).trans (by simp [mul_comm]),
    fun x => (eval_lowDegreeExtension_of_mem _ f fun _ => mem_univ _).symm⟩

theorem MvPolynomial.eq_zero_of_eval_eq_zero_of_degreeOf_lt {p : MvPolynomial σ F} (h : ∀ x, eval x p = 0)
    (hp : ∀ i, degreeOf i p < q) : p = 0 :=
  eq_zero_of_eval_zero_at_prod_finset p (fun _ => univ) hp fun x _ => h x

theorem linearIndependent_monomial_functions :
    LinearIndependent F fun (s : σ → Fin q) (x : σ → F) => ∏ i, x i ^ (s i : ℕ) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c h s => ?_
  let e (s : σ → Fin q) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => s i
  have he : Function.Injective e := fun s t h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
  have : ∑ s, monomial (e s) (c s) = 0 :=
    eq_zero_of_eval_eq_zero_of_degreeOf_lt (fun x => by simpa [e, eval_monomial] using congrFun h x) fun i =>
      (degreeOf_finsetSum_le fun s _ => (degreeOf_monomial_le (e s) i _).trans (Nat.le_sub_one_of_lt (s i).2)).trans_lt
        (Nat.sub_lt Fintype.card_pos one_pos)
  simpa [coeff_sum, he.eq_iff] using congrArg (·.coeff (e s)) this

theorem finrank_lowDegree [DecidableEq σ] :
    Module.finrank F (lowDegree σ F d) = #{s : σ → Fin q | ∑ i, (s i : ℕ) ≤ d} := by
  rw [lowDegree_eq_span, Set.image_eq_range]
  exact (finrank_span_eq_card (linearIndependent_monomial_functions.comp Subtype.val Subtype.val_injective)).trans
    (Fintype.card_subtype _)

/-- A product `∏ (m + 1 - s i)` with a given sum of the `s i ≤ m` is least when the `s i` are as unequal as possible. -/
private theorem mul_pow_le_prod_sub_mul_pow (I : Finset ι) (m : ℕ) (s : ι → ℕ) (hs : ∀ i, s i ≤ m) (a b : ℕ) (hb : b ≤ m)
    (h : ∑ i ∈ I, s i ≤ a * m + b) : (m + 1 - b) * (m + 1) ^ #I ≤ (∏ i ∈ I, (m + 1 - s i)) * (m + 1) ^ (a + 1) := by
  induction I using Finset.cons_induction generalizing a b with
  | empty => simpa using (Nat.sub_le _ b).trans (Nat.le_self_pow a.succ_ne_zero (m + 1))
  | cons i I hi ih =>
    rw [sum_cons] at h
    rw [card_cons, prod_cons, mul_assoc]
    have hsi := hs i
    obtain hle | hlt := le_or_gt (s i) b
    · refine le_trans ?_ (Nat.mul_le_mul_left _ (ih a (b - s i) (by omega) (by omega)))
      rw [pow_succ', ← mul_assoc, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [show s i + u + w + 1 - (s i + u) = w + 1 by omega, show s i + u + w + 1 - s i = u + w + 1 by omega,
        show s i + u + w + 1 - (s i + u - s i) = s i + w + 1 by omega]
      exact Nat.le.intro (k := u * s i) (by ring)
    · obtain _ | a := a
      · omega
      rw [Nat.succ_mul] at h
      rw [pow_succ _ (a + 1), ← mul_assoc (∏ _ ∈ _, _)]
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (ih a (m + b - s i) (by omega) (by omega))))
      rw [pow_succ, mul_assoc, ← mul_assoc (m + 1 - s i)]
      refine Nat.mul_le_mul_right _ ?_
      rw [show m + 1 - b = (m - s i) + (s i - b) + 1 by omega, show m + 1 - s i = (m - s i) + 1 by omega,
        show m + 1 - (m + b - s i) = (s i - b) + 1 by omega]
      exact Nat.le.intro (k := (m - s i) * (s i - b)) (by ring)

/-- A nonzero function of degree at most `a (q - 1) + b` is nonzero on a fraction `(q - b) / q ^ (a + 1)` of the points, or
more. -/
theorem HasDegreeLE.sub_mul_pow_le_card_mul_pow [DecidableEq σ] [DecidableEq F] {a b : ℕ}
    (hf : HasDegreeLE f (a * (q - 1) + b)) (h0 : f ≠ 0) : (q - b) * q ^ Fintype.card σ ≤ #{x | f x ≠ 0} * q ^ (a + 1) := by
  obtain hb | hb := le_or_gt q b
  · simp [Nat.sub_eq_zero_of_le hb]
  obtain ⟨p, hr, hp, ep⟩ := hf.exists_reduced
  obtain ⟨s, hs, h⟩ := footprint_bound (p := p) (fun h => h0 (funext fun x => by simp [ep, h])) fun _ => univ
  have := mul_pow_le_prod_sub_mul_pow univ (q - 1) s
    (fun i => Nat.le_sub_one_of_lt ((monomial_le_degreeOf i hs).trans_lt (hr i))) a b (Nat.le_sub_one_of_lt hb)
    ((sum_le_totalDegree hs).trans hp)
  rw [Nat.sub_add_cancel Fintype.card_pos] at this
  exact this.trans (Nat.mul_le_mul_right _ (by simpa [ep] using h))

/-- A function of less than the largest possible degree sums to zero. -/
theorem HasDegreeLE.sum_eq_zero [DecidableEq σ] (hf : HasDegreeLE f d) (h : d < (q - 1) * Fintype.card σ) :
    ∑ x, f x = 0 := by
  obtain ⟨p, hp, ep⟩ := hf
  simpa only [ep] using sum_eval_eq_zero p (hp.trans_lt h)
