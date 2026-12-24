import LayoutProtocol.ModulusForm
/-! The seeded combination of a nonzero vector rarely vanishes (dot_root_le). -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
section
variable {K : Type} [Field K] [Fintype K]
lemma sz {V : Type} [Fintype V] {p : MvPolynomial V K} (hp : p ≠ 0) {dd : ℕ} (hd : p.totalDegree ≤ dd) :
    Pr (fun a : V → K => MvPolynomial.eval a p = 0) ≤ dd / Fintype.card K := by
  let e := Fintype.equivFin V
  have h := MvPolynomial.schwartz_zippel_totalDegree (p := MvPolynomial.rename e p)
    (fun h => hp (MvPolynomial.rename_injective _ e.injective (by simpa using h))) univ
  have h2 := (MvPolynomial.totalDegree_rename_le e p).trans hd
  rw [← Pr_equiv (e.symm.arrowCongr (Equiv.refl K))]
  have h3 := (NNRat.cast_le (K := ℝ)).2 h
  push_cast at h3
  refine le_trans (le_of_eq ?_) (h3.trans (by rw [card_univ]; gcongr))
  unfold Pr
  simp only [Fintype.piFinset_univ, card_univ, Fintype.card_pi, prod_const, Fintype.card_fin, Nat.cast_pow,
    MvPolynomial.eval_rename]
  congr

lemma tri {A : Type} [Fintype A] (Y : A → K[X]) {h : ℕ} (hY : ∀ a, (Y a).natDegree ≤ h) {p : ℝ} (h0 : 0 ≤ p)
    (hp : ∀ c, Pr (fun a => (Y a).coeff h = c) ≤ p) : ∀ (s : ℕ) (Xb : Fin s → K[X]),
    (∀ j, (Xb j).degree = (j : ℕ)) → ∀ H : K[X], Pr (fun α : Fin s → A => H + ∑ j, Xb j * Y (α j) = 0) ≤ p ^ s
  | 0, _, _, _ => (Pr_le_one _).trans_eq (pow_zero p).symm
  | s + 1, Xb, hX, H => by
    rw [← Pr_equiv (Fin.snocEquiv fun _ => A)]
    have d : (Xb (Fin.last s)).natDegree = s := natDegree_eq_of_degree_eq_some (hX _)
    have l0 : (Xb (Fin.last s)).coeff s ≠ 0 := coeff_ne_zero_of_eq_degree (hX _)
    refine (Pr_prod_le (Bad := fun a => (Y a).coeff h = - H.coeff (s + h) / (Xb (Fin.last s)).coeff s)
      (p := p ^ s) (q := 0) (by positivity) le_rfl (fun a _ => ?_) fun a ha => (Pr_false fun α e => ha ?_).le).trans ?_
    · refine le_trans (Pr_mono fun α e => ?_)
        (tri Y hY h0 hp s (fun j => Xb j.castSucc) (fun j => hX _) (H + Xb (Fin.last s) * Y a))
      simp only [Fin.sum_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last] at e
      linear_combination e
    · simp only [Fin.sum_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last] at e
      have := congrArg (coeff · (s + h)) e
      simp only [coeff_add, coeff_zero, coeff_mul_add_eq_of_natDegree_le d.le (hY a)] at this
      rw [coeff_eq_zero_of_degree_lt (deg_sum_lt univ fun j _ => by
        rw [mul_comm]
        exact deg_mul_lt (n := s) (hY _) (by rw [hX]; exact_mod_cast j.2) le_rfl)] at this
      field_simp
      linear_combination this
    · rw [add_zero, pow_succ']
      exact mul_le_mul_of_nonneg_right (hp _) (by positivity)

lemma divisors {H : K[X]} (h0 : H ≠ 0) {n s : ℕ} (hn : H.natDegree ≤ n) :
    Pr (fun c : Fin s → K => Mod c ∣ H) ≤ n.choose s / (Fintype.card K : ℝ) ^ s := by
  let φ := algebraMap K (AlgebraicClosure K)
  refine (Pr_le_of_card (n := n.choose s) ?_).trans_eq (by simp)
  have hm : ∀ c : Fin s → K, ((Mod c).map φ).Monic := fun c => (Mod_monic c).map φ
  have hc : ∀ c : Fin s → K, Multiset.card ((Mod c).map φ).roots = ((Mod c).map φ).natDegree :=
    fun c => IsAlgClosed.card_roots_eq_natDegree
  refine (card_le_card_of_injOn (t := (Multiset.powersetCard s (H.map φ).roots).toFinset)
    (fun c => ((Mod c).map φ).roots) (fun c h => ?_) fun a _ b _ e => ?_).trans ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h
    simp only [mem_coe, Multiset.mem_toFinset, Multiset.mem_powersetCard]
    exact ⟨roots.le_of_dvd (Polynomial.map_ne_zero h0) (Polynomial.map_dvd φ h),
      by rw [hc, (Mod_monic c).natDegree_map, Mod_deg]⟩
  · refine Mod_inj (Polynomial.map_injective φ φ.injective ?_)
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hm a) (hc a),
      ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hm b) (hc b)]
    exact congrArg (fun r : Multiset _ => (r.map fun a => X - C a).prod) e
  · refine (Multiset.toFinset_card_le _).trans ?_
    rw [Multiset.card_powersetCard]
    exact Nat.choose_le_choose _ ((card_roots' _).trans (natDegree_map_le.trans hn))
end
section
variable {B K W L G V : Type} [Field B] [Field K] [Algebra B K] [Fintype B] [Fintype K] [Fintype W]
  [Fintype L] [Fintype V] {s dd : ℕ}

lemma eval_mono (e : V →₀ ℕ) (c : K) (a : V → K) :
    MvPolynomial.eval a (MvPolynomial.monomial e c) = monv e a * c := by
  rw [MvPolynomial.eval_monomial, monv, mul_comm]

lemma mono_deg {mon : G → V →₀ ℕ} (h : Monos mon dd) (g : G) (c : K) :
    (MvPolynomial.monomial (mon g) c).totalDegree ≤ dd := (MvPolynomial.totalDegree_monomial_le _ _).trans (h.deg g)

theorem monos_root [Fintype G] {mon : G → V →₀ ℕ} (h : Monos mon dd) (c₀ : K) {c : G → K} (hc : c ≠ 0) :
    Pr (fun a : V → K => c₀ + ∑ g, monv (mon g) a * c g = 0) ≤ dd / Fintype.card K := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hc
  refine le_trans (le_of_eq (Pr_congr fun a => ?_))
    (sz (p := MvPolynomial.C c₀ + ∑ g, MvPolynomial.monomial (mon g) (c g)) (fun e => hg ?_) ?_)
  · simp only [map_add, map_sum, MvPolynomial.eval_C, eval_mono]
  · simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C, (h.ne g).symm, h.inj.eq_iff]
      using congrArg (fun p : MvPolynomial V K => p.coeff (mon g)) e
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (MvPolynomial.totalDegree_finsetSum_le fun g _ => mono_deg h g _))

lemma group_indep (x : First B K W L G V s dd) (u : W → B) (i₀ : W)
    (h : ∑ i, (if (x.num i).1 = (x.num i₀).1 then x.κ (x.num i).2 * algebraMap B K (u i) else 0) = 0) :
    u i₀ = 0 := by
  have := congrArg (x.κ.coord (x.num i₀).2) h
  rw [map_sum, sum_eq_single i₀] at this
  · simpa [mul_comm (x.κ _), ← Algebra.smul_def] using this
  · intro i _ hi
    split_ifs with e
    · have : (x.num i).2 ≠ (x.num i₀).2 := fun e' => hi (x.num.injective (Prod.ext e e'))
      simp [mul_comm (x.κ _), ← Algebra.smul_def, Finsupp.single_apply, this]
    · simp
  · simp

theorem dot_root_le (x : First B K W L G V s dd) {J : ℕ} (N : W → B[X]) (h0 : N ≠ 0) (hN : ∀ i, (N i).natDegree ≤ J) :
    Pr (fun o : Coin1 K V s => dot (AdjoinRoot.root _) (x.ψ o) N = 0) ≤ colN (Fintype.card K) dd s J := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact (Pr_le_one _).trans (by simp [colN])
  let T : W → K[X] := fun i => C (x.κ (x.num i).2) * (N i).map (algebraMap B K)
  have dT : ∀ i, (T i).natDegree ≤ (N i).natDegree := fun i => (natDegree_C_mul_le _ _).trans natDegree_map_le
  let H0 : K[X] := ∑ i, (x.num i).1.elim (T i) fun _ => 0
  let Y : (V → K) → K[X] := fun β => ∑ i, (x.num i).1.elim 0 fun a => C (monv (x.mon a) β) * T i
  have dY : ∀ h, (∀ i, (x.num i).1 ≠ none → (N i).natDegree ≤ h) → ∀ β, (Y β).natDegree ≤ h := fun h hh β =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => by
      rcases e : (x.num i).1 with _ | a
      · simp
      · exact (natDegree_C_mul_le _ _).trans ((dT i).trans (hh i (by simp [e])))
  let H : (Fin s → V → K) → K[X] := fun α => H0 + ∑ j, (x.Xb j).map (algebraMap B K) * Y (α j)
  have key : ∀ o : Coin1 K V s, dot (AdjoinRoot.root _) (x.ψ o) N = AdjoinRoot.mk _ (H o.2) := fun o => by
    simp only [dot, First.ψ, aeval_mk, ← map_mul, ← map_sum, H, H0, Y, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rcases e : (x.num i).1 with _ | a
    · simp [T]
    · simp only [Option.elim, T, zero_add, mul_sum, sum_mul]
      exact sum_congr rfl fun j _ => by ring
  have dH : ∀ α, (H α).natDegree ≤ J + s - 1 := fun α => by
    refine natDegree_add_le_of_degree_le (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
      (natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans ?_)
    · rcases e : (x.num i).1 with _ | a
      · exact (dT i).trans ((hN i).trans (by omega))
      · simp
    · have := dY J (fun i _ => hN i) (α j)
      rw [natDegree_map, natDegree_eq_of_degree_eq_some (x.Xb_deg j)]
      omega
  have z : Pr (fun α => H α = 0) ≤ (dd / Fintype.card K : ℝ) ^ s := by
    rcases ({i | (x.num i).1 ≠ none ∧ N i ≠ 0} : Finset W).eq_empty_or_nonempty with e | e
    · have e' : ∀ i, (x.num i).1 ≠ none → N i = 0 := fun i hi => by
        by_contra h
        exact notMem_empty i (e ▸ mem_filter.2 ⟨mem_univ _, hi, h⟩)
      rw [Pr_false fun α hα => h0 (funext fun i₀ => ?_)]
      · positivity
      by_cases hi : (x.num i₀).1 = none
      swap
      · exact e' _ hi
      have y0 : ∀ β, Y β = 0 := fun β => sum_eq_zero fun i _ => by
        rcases e : (x.num i).1 with _ | a
        · rfl
        · simp [T, e' i (by simp [e])]
      ext n
      refine group_indep x (fun i => (N i).coeff n) i₀ ?_
      have := congrArg (coeff · n) hα
      simp only [H, y0, mul_zero, sum_const_zero, add_zero, H0, finsetSum_coeff, coeff_zero] at this
      rw [← this, hi]
      refine sum_congr rfl fun i _ => ?_
      rcases e : (x.num i).1 with _ | a
      · simp [T]
      · simp [this]
    · obtain ⟨i₀, h1, h2⟩ := exists_max_image _ (fun i => (N i).natDegree) e
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      obtain ⟨a₀, ha⟩ := Option.ne_none_iff_exists'.1 h1.1
      refine tri Y (dY (N i₀).natDegree fun i hi => ?_) (by positivity) (fun c => ?_) s _
        (fun j => by rw [degree_map, x.Xb_deg]) H0
      · by_cases h : N i = 0
        · simp [h]
        · exact h2 i ⟨hi, h⟩
      refine le_trans (le_of_eq (Pr_congr fun β => ?_)) (sz (p := ∑ i, (x.num i).1.elim 0 (fun a =>
        MvPolynomial.monomial (x.mon a) ((T i).coeff (N i₀).natDegree)) - MvPolynomial.C c) (fun e => ?_) ?_)
      · rw [map_sub, MvPolynomial.eval_C, sub_eq_zero, map_sum, finsetSum_coeff]
        refine iff_of_eq (congrArg (· = c) (sum_congr rfl fun i _ => ?_))
        rcases e : (x.num i).1 with _ | a
        · simp
        · simp only [Option.elim, eval_mono, coeff_C_mul]
      · refine leadingCoeff_ne_zero.2 h1.2 (group_indep x (fun i => (N i).coeff (N i₀).natDegree) i₀ ?_)
        have := congrArg (fun p : MvPolynomial V K => p.coeff (x.mon a₀)) (sub_eq_zero.1 e)
        simp only [MvPolynomial.coeff_C_of_ne_zero (x.monos.ne a₀), MvPolynomial.coeff_sum] at this
        refine Eq.trans (sum_congr rfl fun i _ => ?_) this
        rw [ha]
        rcases e : (x.num i).1 with _ | a
        · simp
        · simp [T, MvPolynomial.coeff_monomial, x.monos.inj.eq_iff]
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
          (MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_) (by simp))
        rcases e : (x.num i).1 with _ | a
        · simp
        · exact mono_deg x.monos a _
  rw [← Pr_equiv (Equiv.prodComm _ _)]
  refine (Pr_prod_le (Bad := fun α => H α = 0) (p := 1) (q := (J + s - 1).choose s / (Fintype.card K : ℝ) ^ s)
    zero_le_one (by positivity) (fun _ _ => Pr_le_one _) fun α hα => ?_).trans (by rw [mul_one, colN]; gcongr)
  refine le_trans (Pr_mono fun c e => ?_) (divisors hα (dH α))
  rw [key] at e
  exact AdjoinRoot.mk_eq_zero.1 e
end
end ClaimLayer.LayerProofs
