import Vrf.Select.Proof.Freeze
/-! # Equal digests in the database -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X : Type} {V : X → Type} [Fintype X] [∀ x, Fintype (V x)] {ν : (x : X) → PMF (V x)} {q d h : ℕ}
set_option linter.unusedSectionVars false
attribute [local irreducible] nsq tables
attribute [-instance] instDecidableEqSum

theorem ind_imp {p q : Prop} (h : p → q) : ind p ≤ ind q := by unfold ind; split_ifs <;> simp_all
theorem Holds.sum {ι : Type} (s : Finset ι) (c κ : ι → ℝ≥0∞) (Γ : ι → Db V → ℝ≥0∞) (H : ∀ i ∈ s, Holds ν (Γ i) (κ i) q d h) :
    Holds ν (fun T => ∑ i ∈ s, c i * Γ i T) (∑ i ∈ s, c i * κ i) q d h := fun α B _ T P ψ cp ok => by
  simp only [db, dbOn_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by rw [ENNReal.tsum_mul_left, mul_assoc]; exact mul_le_mul_right (H i hi α B T P ψ cp ok) _
theorem Holds.mono {Γ Γ' : Db V → ℝ≥0∞} {κ κ'} (H : Holds ν Γ κ q d h) (a : ∀ T, Γ' T ≤ Γ T) (b : κ ≤ κ') : Holds ν Γ' κ' q d h :=
  fun α B _ T P ψ cp ok => ((ENNReal.tsum_le_tsum fun _ => db_mono ν a _).trans (H α B T P ψ cp ok)).trans (mul_le_mul_left b _)
theorem holds_tuples {ι Y : Type} [Fintype ι] (fits : ι → X → Prop) (read : ι → (x : X) → V x → Y) (μ : ι → PMF Y)
    (law : ∀ i x, fits i x → (ν x).map (read i x) = μ i) (F : (ι → Y) → ℝ≥0∞) :
    Holds ν (fun T => ∑ z : ι → X, ind (Injective z ∧ ∀ i, fits i (z i)) *
      (ind (∀ i, T (z i) ≠ none) * F fun i => read i (z i) (fill ν T (z i))))
      ((4 * wk q d h) ^ Fintype.card ι * ∑' y : ι → Y, (∏ i, μ i (y i)) * F y) q d h := fun α B _ T P ψ cp ok => by
  let e := (Fintype.equivFin ι).symm
  have := tuples_le ν true T cp _ ⟨fun i => fits (e i), fun i => read (e i), fun i => μ (e i)⟩
    (fun i x hx => ⟨rfl, fun y => (congrArg (· y) (law _ x hx)).le⟩) (fun i y => PMF.apply_ne_top _ _) (fun y => F (y ∘ e.symm))
    (fun _ z => ind (Injective z ∧ ∀ i, fits (e i) (z i))) (fun π z hz => by by_contra k; exact hz (if_neg k))
    (fun π z => Common.ind_le_one _) B P ok ψ
  refine le_trans (le_of_eq (tsum_congr fun π => ?_)) (this.trans (le_of_eq ?_))
  · rw [db, dbOn_sum, ← (e.arrowCongr (Equiv.refl X)).sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have ez : ∀ i, (e.arrowCongr (Equiv.refl X)) z i = z (e.symm i) := fun i => rfl
    have : (Injective ((e.arrowCongr (Equiv.refl X)) z) ∧ ∀ i, fits i ((e.arrowCongr (Equiv.refl X)) z i)) ↔
        Injective z ∧ ∀ i, fits (e i) (z i) := and_congr (e.symm.injective_comp z) (e.forall_congr_left.trans (by simp [ez])).symm
    rw [this]
    by_cases k : Injective z ∧ ∀ i, fits (e i) (z i)
    swap; · simp [ind, k]
    rw [cuts_ofFn, ← marginal ν (List.nodup_ofFn.2 k.1) (fun g => F ((fun i => read (e i) (z i) (g (z i))) ∘ e.symm))
      fun g g' hg => by simp only [fun i => hg (z i) (List.mem_ofFn.2 ⟨i, rfl⟩)], db]
    congr 2; funext T
    congr 2
    · simp only [List.forall_mem_ofFn_iff, ez]; exact propext (e.symm.forall_congr_right (q := fun i => T (z i) ≠ none))
    · funext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]; rfl
  · rw [if_pos rfl, ← (e.arrowCongr (Equiv.refl Y)).tsum_eq]
    congr 2; congr 1; funext y
    rw [← e.prod_comp]; simp [Equiv.arrowCongr]

variable {J : ℕ} {D : Fin J → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (C : Links V D) (ν)
/-- The database holds x with a digest for place i. -/
def Links.Has (T : Db V) (i : Fin J) (x : X) (y : D i) : Prop := C.kind x i ∧ T x ≠ none ∧ C.digest i x (fill ν T x) = y
/-- The number of tuples of distinct points in which each point of N has the digest of its parent in R. -/
def Links.star {R N : Type} [Fintype R] [Fintype N] (lv : R → Fin J) (up : N → R) (T : Db V) : ℝ≥0∞ :=
  ∑ z : R ⊕ N → X, ind (Injective z ∧ ∃ y : (r : R) → D (lv r),
    (∀ r, C.Has ν T (lv r) (z (.inl r)) (y r)) ∧ ∀ n, C.Has ν T (lv (up n)) (z (.inr n)) (y (up n)))
variable {ν}
theorem holds_star {R N : Type} [Fintype R] [Fintype N] (lv : R → Fin J) (up : N → R) {γ : ℝ≥0∞}
    (hγ : ∀ i, (Fintype.card (D i) : ℝ≥0∞)⁻¹ ≤ γ) (law : ∀ x i, C.kind x i → (ν x).map (C.digest i x) = unif (D i)) :
    Holds ν (C.star ν lv up) ((4 * wk q d h) ^ (Fintype.card R + Fintype.card N) * γ ^ Fintype.card N) q d h := by
  let l : R ⊕ N → Fin J := Sum.elim lv (lv ∘ up)
  let μ (i : Fin J) : PMF (Σ i, D i) := (unif (D i)).map (Sigma.mk i)
  refine (holds_tuples (fun j x => C.kind x (l j)) (fun j x v => (⟨l j, C.digest (l j) x v⟩ : Σ i, D i)) (fun j => μ (l j))
    (fun j x hx => by simp only [μ]; rw [← law x _ hx, PMF.map_comp]; rfl)
    fun y => ind (∀ n, y (.inr n) = y (.inl (up n)))).mono (fun T => Finset.sum_le_sum fun z _ => ?_) ?_
  · rw [← ind_and, ← ind_and]
    refine ind_imp fun ⟨inj, y, hr, hn⟩ => ⟨⟨inj, fun | .inl r => (hr r).1 | .inr n => (hn n).1⟩,
      fun | .inl r => (hr r).2.1 | .inr n => (hn n).2.1, fun n => congrArg (Sigma.mk _) ((hn n).2.2.trans (hr _).2.2.symm)⟩
  · rw [Fintype.card_sum]
    refine mul_le_mul_right ?_ _
    have small : ∀ i y, μ i y ≤ γ := fun i y => by
      simp only [μ, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
      refine le_trans ?_ (hγ i)
      calc _ = ∑ a : D i, ind (y = ⟨i, a⟩) * (Fintype.card (D i) : ℝ≥0∞)⁻¹ :=
            Finset.sum_congr rfl fun a _ => by unfold ind; split_ifs <;> simp
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left' (sum_ind_le_one fun a b ha hb => sigma_mk_injective (ha.symm.trans hb))
    rw [← (Equiv.sumArrowEquivProdArrow R N (Σ i, D i)).symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
    calc _ ≤ ∑ a : R → Σ i, D i, (∏ r, μ (lv r) (a r)) * γ ^ Fintype.card N := Finset.sum_le_sum fun a _ => by
          rw [Finset.sum_eq_single (a ∘ up) (fun b _ hb =>
            mul_eq_zero_of_right _ (if_neg fun k => hb (funext k))) (by simp), Fintype.prod_sum_type]
          exact (mul_le_of_le_one_right' (Common.ind_le_one _)).trans (mul_le_mul_right
            ((Finset.prod_le_pow_card _ _ γ fun n _ => small _ _).trans_eq (by simp)) _)
      _ = _ := by
          rw [← Finset.sum_mul, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun r y => μ (lv r) y]
          simp [sum_pmf]

theorem sum_ind_inj {A A' : Type} [Fintype A] [Fintype A'] {p : A → Prop} {p' : A' → Prop} (φ : A → A')
    (maps : ∀ a, p a → p' (φ a)) (inj : ∀ a b, p a → p b → φ a = φ b → a = b) : ∑ a, ind (p a) ≤ ∑ a, ind (p' a) := by
  rw [sum_ind, sum_ind]
  exact_mod_cast Finset.card_le_card_of_injOn φ (fun a ha => by simpa using maps a (by simpa using ha))
    fun a ha b hb => inj a b (by simpa using ha) (by simpa using hb)
theorem Links.le_star {R N A : Type} [Fintype R] [Fintype N] [Fintype A] (lv : R → Fin J) (up : N → R) (T : Db V) {p : A → Prop}
    (φ : A → R ⊕ N → X) (maps : ∀ a, p a → Injective (φ a) ∧ ∃ y : (r : R) → D (lv r),
      (∀ r, C.Has ν T (lv r) (φ a (.inl r)) (y r)) ∧ ∀ n, C.Has ν T (lv (up n)) (φ a (.inr n)) (y (up n)))
    (inj : ∀ a b, p a → p b → φ a = φ b → a = b) : ∑ a, ind (p a) ≤ C.star ν lv up T := sum_ind_inj φ maps inj
theorem prod_sum_ind {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (p : ι → A → Prop) :
    ∏ i, ∑ a, ind (p i a) ≤ ∑ f : ι → A, ind (∀ i, p i (f i)) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases k : ∀ i, p i (f i)
  · simp [ind, k]
  · obtain ⟨i, hi⟩ := not_forall.1 k
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).trans_le zero_le
/-- If at most c i points of the database have one digest for place i, at most the product of the c i transcripts end in z. -/
theorem Links.few_of {Γ : Db V → ℝ≥0∞} (c : Db V → Fin J → ℝ≥0∞) (one : ∀ T i, 1 ≤ c T i)
    (fib : ∀ T i y, ∑ x, ind (C.Has ν T i x y) ≤ c T i) (le : ∀ T, ∏ i, c T i ≤ Γ T) : C.Few ν Γ := fun z k T => by
  simp only [← ind_and]
  refine le_trans ?_ ((Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset (fun i : Fin J => J ≤ i + k) _)
    fun i _ _ => one T i).trans (le T))
  induction k with
  | zero =>
    rw [Finset.filter_false_of_mem (by simp), Finset.prod_empty]
    exact sum_ind_le_one fun m m' a b => by rw [← a.1, ← b.1]; funext i; simp [trunc, i.2.not_ge]
  | succ k ih =>
    have low : ∀ m : Script X J, (trunc m (k + 1) = m ∧ (∀ x ∈ pts m (k + 1), T x ≠ none) ∧ C.Ch (fill ν T) m z (k + 1)) →
        trunc (trunc m k) k = trunc m k ∧ (∀ x ∈ pts (trunc m k) k, T x ≠ none) ∧ C.Ch (fill ν T) (trunc m k) z k := fun m a =>
      ⟨trunc_trunc m k, fun x hx => by
        rw [pts_trunc m le_rfl, mem_pts] at hx
        obtain ⟨i, l, e⟩ := hx
        exact a.2.1 x ((mem_pts _ _ _).2 ⟨i, by omega, e⟩), Links.Ch.cut C a.2.2 k.le_succ⟩
    by_cases l : k < J
    swap
    · rw [Finset.filter_congr (q := fun i : Fin J => J ≤ i + k) fun i _ => by omega]
      exact (sum_ind_inj (trunc · k) low fun m m' _ _ e => funext fun i => by
        simpa [trunc, show J ≤ i + k by omega] using congrFun e i).trans ih
    let i := Fin.rev ⟨k, l⟩
    have hi : (i : ℕ) = J - (k + 1) := rfl
    rw [show Finset.univ.filter (fun j : Fin J => J ≤ j + (k + 1)) = insert i (Finset.univ.filter fun j : Fin J => J ≤ j + k) from
      Finset.ext fun j => by simp [Fin.ext_iff, hi]; omega, Finset.prod_insert (by simp [hi]; omega)]
    let b (m : Script X J) (o : Option X) := if C.uses z i then ∃ x, o = some x ∧ C.Has ν T i x (C.want i m z) else o = none
    refine (sum_ind_inj (p' := fun p : Script X J × Option X => (trunc p.1 k = p.1 ∧ (∀ x ∈ pts p.1 k, T x ≠ none) ∧
      C.Ch (fill ν T) p.1 z k) ∧ b p.1 p.2) (fun m => (trunc m k, m i)) (fun m a => ⟨low m a, ?_⟩) fun m m' a a' e => ?_).trans ?_
    · have := a.2.2 i (by omega)
      simp only [b]; split_ifs at this ⊢
      · obtain ⟨x, e, k', g⟩ := this
        exact ⟨x, e, k', a.2.1 x ((mem_pts _ _ _).2 ⟨i, by omega, e⟩), g.trans (C.want_trunc m z (by omega)).symm⟩
      · exact this
    · rw [← a.1, ← a'.1]; funext j
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      unfold trunc; split_ifs with c'
      · by_cases c'' : J ≤ j + k
        · simpa [trunc, c''] using congrFun e₁ j
        · obtain rfl : j = i := Fin.ext (by omega)
          exact e₂
      · rfl
    · simp only [Fintype.sum_prod_type, ind_and (_ ∧ _), ← Finset.mul_sum]
      rw [mul_comm]
      refine le_trans (Finset.sum_le_sum fun m _ => mul_le_mul_right (c := c T i) ?_ _) (by rw [← Finset.sum_mul]; exact mul_le_mul_left ih _)
      simp only [b]; split_ifs
      · rw [Fintype.sum_option]; simpa [ind] using fib T i _
      · exact (sum_ind_le_one fun a b ha hb => ha.trans hb.symm).trans (one T i)
end Vrf.Select
