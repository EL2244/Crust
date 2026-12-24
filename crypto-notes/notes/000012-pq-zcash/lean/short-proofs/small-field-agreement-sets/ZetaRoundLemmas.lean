import DegreeFractions
/-! The round of zeta, with d_0 = d_1. -/
open Polynomial Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {F : Type*} [Field F] {n : ℕ} {ι : Type*} [Fintype ι] (a : ι → Fin (n + 1) → F)
  (ha : ∀ z, Function.Injective (a z)) (hb : ∀ j, Function.Injective fun z => a z j)
  (σ : F[X]) (S : Finset F) (W : Fin (n + 1) → F → F) {k r μ : ℕ}

/-- the points of S at which g equals the tested word for the point a z -/
noncomputable def pass (z : ι) (g : F[X]) : Finset F :=
  S.filter fun x => g.eval x = ∑ j, W j x * (Lg a z j).eval (σ.eval x)

include ha in
lemma vand (z : ι) (j) (y : F) : (Matrix.vandermonde (Function.update (a z) j y)).det =
    (Lg a z j).eval y * (Matrix.vandermonde (a z)).det := by
  rw [← smul_eq_mul, ← Matrix.det_updateRow_sum _ j fun l => (Lg a z l).eval y]
  congr 1
  ext l i
  rw [Matrix.updateRow_apply, Matrix.vandermonde_apply, Function.update_apply]
  split_ifs
  · have := congrArg (eval y) (Lagrange.eq_interpolate (s := univ) (ha z).injOn (f := X ^ (i : ℕ))
      (by rw [degree_X_pow]; simpa using Nat.cast_lt.2 i.2))
    simpa [Lagrange.interpolate_apply, eval_finsetSum, Lg, Finset.sum_apply, mul_comm] using this
  · rfl

include ha hb in
lemma count (hk : 1 ≤ k) (hS : k + 2 * r ≤ #S) {s : ℕ} (Z : Finset ι) (g : ι → F[X])
    (hg : ∀ z ∈ Z, (g z).natDegree < k ∧ #S ≤ #(pass a σ S W z (g z)) + r)
    (hs : ∀ z ∈ Z, #{y ∈ Z | pass a σ S W y (g y) = pass a σ S W z (g z)} ≤ s) :
    #Z ≤ ((#S - r) * r * (n + 1).choose 2 + (s - 1) + (n + 1)).choose (n + 1) := by
  have := patterns_total (ι := Z) (s := s) (d := (n + 1).choose 2) S hk hS (fun z => a z)
    (fun x => ∑ j, MvPolynomial.C (W j x) * (Matrix.vandermonde (Function.update MvPolynomial.X j
      (MvPolynomial.C (σ.eval x)))).det) (fun x => ?_) 0
    (fun z => C (Matrix.vandermonde (a z)).det * g z) (fun z => ?_)
    (fun z => pass a σ S W z (g z)) (fun z => ?_) (fun z => (hg z z.2).2) (fun z => ?_)
    fun y z _ h => Subtype.ext (hb 0 h)
  · simpa using this
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Matrix.det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun π _ => (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ((sum_le_sum (g := fun i : Fin (n + 1) => (i : ℕ))
        fun i _ => ?_).trans ?_))
    · rw [Matrix.vandermonde_apply]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [Function.update_apply]
      split_ifs <;> simp
    · rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]
  · exact degree_le_natDegree.trans_lt
      (Nat.cast_lt.2 ((natDegree_C_mul_le _ _).trans_lt (hg z z.2).1))
  · refine filter_congr fun x _ => ?_
    have h1 : ∀ j, MvPolynomial.eval (a z) (Matrix.vandermonde (Function.update MvPolynomial.X j
        (MvPolynomial.C (σ.eval x)))).det =
        (Lg a z j).eval (σ.eval x) * (Matrix.vandermonde (a z)).det := fun j => by
      rw [RingHom.map_det, ← vand a ha]
      congr 1
      ext l i
      simp [Function.update_apply, apply_ite (MvPolynomial.eval (a z))]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, h1, eval_mul, eval_C, ← mul_assoc, ← sum_mul]
    rw [mul_comm (Matrix.det _), mul_left_inj' (Matrix.det_vandermonde_ne_zero_iff.2 (ha z)), eq_comm]
  · refine le_trans (card_le_card_of_injOn Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn)
      (hs z z.2)
    simpa using hy

include ha hb in
/-- **The round of zeta.** A short list of triples (T, Δ, P) fixed by W; for every check Ψ, h, off few z
every polynomial that passes on all but r points and meets the check has Δ h = Ψ P for its set. -/
theorem zeta_round (hk : 1 ≤ k) (hS : k + 2 * r ≤ #S) (hσ : σ.natDegree ≤ μ)
    (hT : k + n * n * μ + r ≤ #S) : ∃ L : Finset (Finset F × F[X] × F[X]),
    #L ≤ ((#S - r) * r * (n + 1).choose 2 + (n + 1)).choose (n + 1) ∧
    (∀ t ∈ L, t.2.1 ≠ 0 ∧ t.2.1.natDegree ≤ n * n ∧ t.2.2.natDegree < k + n * n * μ ∧
      ∀ x ∈ t.1, t.2.1.eval (σ.eval x) * W 0 x = t.2.2.eval x) ∧
    ∀ (Ψ : F[X] →ₗ[F] F[X]) (h : F[X]) (s : ℕ), (∀ p, Ψ (σ * p) = X * Ψ p) → n * n ≤ s →
      (∀ t ∈ L, (t.2.1 * h - Ψ t.2.2).natDegree ≤ s) → ∃ bad : Finset ι,
      #bad ≤ ((#S - r) * r * (n + 1).choose 2 + (s - 1) + (n + 1)).choose (n + 1) ∧
      ∀ z ∉ bad, ∀ g : F[X], g.natDegree < k → #S ≤ #(pass a σ S W z g) + r →
        (Ψ g).eval (a z 0) = h.eval (a z 0) →
        ∃ t ∈ L, t.1 = pass a σ S W z g ∧ t.2.1 * h = Ψ t.2.2 := by
  let Cl : Finset ι := {z | ∃ g : F[X], g.natDegree < k ∧ #S ≤ #(pass a σ S W z g) + r}
  have hex : ∀ z, ∃ g : F[X], z ∈ Cl → g.natDegree < k ∧ #S ≤ #(pass a σ S W z g) + r := fun z => by
    by_cases h : z ∈ Cl
    · obtain ⟨g, hg⟩ := (mem_filter.1 h).2; exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using hex
  let T : ι → Finset F := fun z => pass a σ S W z (G z)
  let cls : Finset F → Finset ι := fun U => {z ∈ Cl | T z = U}
  have hfr : ∀ U, ∃ Δ P : F[X], n * n < #(cls U) → Δ ≠ 0 ∧ Δ.natDegree ≤ n * n ∧
      P.natDegree < k + n * n * μ ∧ (∀ x ∈ U, Δ.eval (σ.eval x) * W 0 x = P.eval x) ∧
      ∀ z : cls U, σ - C (a z 0) ∣ C (Δ.eval (a z 0)) * G z - P := fun U => by
    by_cases h : n * n < #(cls U)
    · obtain ⟨z, hz⟩ := card_pos.1 (Nat.zero_lt_of_lt h)
      have h1 := (hG z (mem_filter.1 hz).1).2
      have h2 : pass a σ S W z (G z) = U := (mem_filter.1 hz).2
      obtain ⟨Δ, P, h3⟩ := fraction (ι := cls U) (fun z => a z) (fun z => ha z)
        (fun j => (hb j).comp Subtype.val_injective) (by simpa using h) σ hσ U
        (by rw [h2] at h1; omega) hk W (fun z => G z) (fun z => (hG z (mem_filter.1 z.2).1).1)
        fun z x hx => (mem_filter.1 (show x ∈ T z by rw [(mem_filter.1 z.2).2]; exact hx)).2
      exact ⟨Δ, P, fun _ => h3⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose Δ P hΔ using hfr
  refine ⟨((Cl.image T).filter fun U => n * n < #(cls U)).image fun U => (U, Δ U, P U), ?_, ?_, ?_⟩
  · obtain ⟨Z, hZ, hi, he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := T) (Cl : Set ι)
      (Cl.image T) (by simp [Set.SurjOn])
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    rw [← he]
    have := count a ha hb σ S W hk hS (s := 1) Z G (fun z hz => hG z (hZ hz))
      fun z hz => card_le_one.2 fun x hx y hy => hi (mem_filter.1 hx).1 (mem_filter.1 hy).1
        ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
    rw [Nat.sub_self, add_zero] at this
    exact card_image_le.trans this
  · intro t ht
    obtain ⟨U, hU, rfl⟩ := mem_image.1 ht
    obtain ⟨h1, h2, h3, h4, -⟩ := hΔ U (mem_filter.1 hU).2
    dsimp only
    exact ⟨h1, h2, h3, h4⟩
  intro Ψ h s hΨ hs hdeg
  have hmem : ∀ z ∈ Cl, n * n < #(cls (T z)) → (T z, Δ (T z), P (T z)) ∈ ((Cl.image T).filter
      fun U => n * n < #(cls U)).image fun U => (U, Δ U, P U) := fun z hz hn =>
    mem_image_of_mem _ (mem_filter.2 ⟨mem_image_of_mem _ hz, hn⟩)
  have hdeg' : ∀ z ∈ Cl, n * n < #(cls (T z)) → (Δ (T z) * h - Ψ (P (T z))).natDegree ≤ s :=
    fun z hz hn => by simpa only using hdeg _ (hmem z hz hn)
  have hcls : ∀ y U, y ∈ cls U ↔ y ∈ Cl ∧ T y = U := fun y U => mem_filter
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset ι, ∀ z, z ∈ bad ↔ z ∈ Cl ∧ (n * n < #(cls (T z)) →
      Δ (T z) * h - Ψ (P (T z)) ≠ 0 ∧ (Δ (T z) * h - Ψ (P (T z))).eval (a z 0) = 0) :=
    ⟨Cl.filter _, fun z => mem_filter⟩
  refine ⟨bad, count a ha hb σ S W hk hS bad G
      (fun z hz => hG z ((hbad z).1 hz).1) fun z hz => ?_, fun z hz g hg hc hchk => ?_⟩
  · have hz' := (hbad z).1 hz
    show #{y ∈ bad | T y = T z} ≤ s
    clear_value T cls
    by_cases hn : n * n < #(cls (T z))
    · have h0 := (hz'.2 hn).1
      refine le_trans (card_le_card_of_injOn (t := (Δ (T z) * h - Ψ (P (T z))).roots.toFinset)
        (fun y => a y 0) (fun y hy => ?_) (hb 0).injOn) ((Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans (hdeg' z hz'.1 hn)))
      obtain ⟨h2, h1⟩ := mem_filter.1 (mem_coe.1 hy)
      have h2 := ((hbad y).1 h2).2
      rw [h1] at h2
      exact mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots h0).2 (h2 hn).2))
    · exact (card_le_card fun y hy => (hcls _ _).2 ⟨((hbad y).1 (mem_filter.1 hy).1).1,
        (mem_filter.1 hy).2⟩).trans ((not_lt.1 hn).trans hs)
  · have hz1 : z ∈ Cl := mem_filter.2 ⟨mem_univ _, g, hg, hc⟩
    have hTz : T z = pass a σ S W z (G z) := rfl
    clear_value T cls Cl
    have hgG : g = G z := by
      have h1 := card_union_add_card_inter (pass a σ S W z g) (pass a σ S W z (G z))
      have h2 : #(pass a σ S W z g ∪ pass a σ S W z (G z)) ≤ #S :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have h3 := (hG z hz1).2
      have h4 := (hG z hz1).1
      refine sub_eq_zero.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (pass a σ S W z g ∩ pass a σ S W z (G z))
        (fun x hx => ?_) ((natDegree_sub_le _ _).trans_lt (by omega)))
      rw [eval_sub, (mem_filter.1 (mem_inter.1 hx).1).2, (mem_filter.1 (mem_inter.1 hx).2).2, sub_self]
    have hz2 := mt (fun h => (hbad z).2 ⟨hz1, h⟩) hz
    push Not at hz2
    obtain ⟨hn, hz2⟩ := hz2
    refine ⟨_, hmem z hz1 hn, hTz.trans (by rw [hgG]), ?_⟩
    dsimp only
    refine sub_eq_zero.1 (by_contra fun h0 => hz2 h0 ?_)
    obtain ⟨q, hq⟩ := (hΔ _ hn).2.2.2.2 ⟨z, (hcls _ _).2 ⟨hz1, rfl⟩⟩
    have h1 := congrArg (fun p => (Ψ p).eval (a z 0)) hq
    simp only [sub_mul, C_mul', map_sub, map_smul, hΨ, eval_sub, eval_smul, eval_mul, eval_X,
      smul_eq_mul, sub_self, ← hgG, hchk] at h1
    rw [eval_sub, eval_mul, h1]
#print axioms zeta_round
end ShortAgreementSets
