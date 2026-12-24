import Vrf.Select.Proof.Star
/-! # The two bounds on the number of transcripts, and the chain lemma on processes -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X : Type} {V : X → Type} [Fintype X] [∀ x, Fintype (V x)] {ν : (x : X) → PMF (V x)} {q d h : ℕ}
  {J : ℕ} {D : Fin J → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (C : Links V D) {M : ℝ}
set_option linter.unusedSectionVars false
attribute [local irreducible] nsq tables
attribute [-instance] instDecidableEqSum

theorem star_ofReal (hM : 0 < M) (hD : ∀ i, M ≤ Fintype.card (D i)) (law : ∀ x i, C.kind x i → (ν x).map (C.digest i x) = unif (D i))
    {R N : Type} [Fintype R] [Fintype N] (lv : R → Fin J) (up : N → R) : Holds ν (C.star ν lv up)
      (.ofReal ((4 * Core.work q d (h + 1)) ^ (Fintype.card R + Fintype.card N) / M ^ Fintype.card N)) q d h := by
  have w : 0 ≤ Core.work q d (h + 1) := sq_nonneg _
  refine (holds_star C lv up (γ := .ofReal M⁻¹) (fun i => ?_) law).mono (fun _ => le_rfl) (le_of_eq ?_)
  · rw [ENNReal.ofReal_inv_of_pos hM, ← ENNReal.ofReal_natCast]; exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hD i))
  · rw [div_eq_mul_inv, ← inv_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num), wk]; simp
theorem fiber_star (T : Db V) (i : Fin J) (y : D i) (r : ℕ) :
    ((Finset.univ.filter fun x => C.Has ν T i x y).card.descFactorial (1 + r) : ℝ≥0∞) ≤
      C.star ν (fun _ : Unit => i) (fun _ : Fin r => ()) T := by
  have := C.le_star (ν := ν) (fun _ : Unit => i) (fun _ : Fin r => ()) T
    (p := fun _ : Unit ⊕ Fin r ↪ {x // C.Has ν T i x y} => True) (fun e j => (e j).1)
    (fun e _ => ⟨Subtype.val_injective.comp e.2, fun _ => y, fun _ => (e _).2, fun _ => (e _).2⟩)
    fun e e' _ _ k => DFunLike.ext _ _ fun j => Subtype.ext (congrFun k j)
  refine le_trans (le_of_eq ?_) this
  simp [ind, Fintype.card_embedding_eq, Fintype.card_subtype]
theorem pow_le_desc {n r J : ℕ} (a : r ≤ n) (b : r = n ∨ J ≤ r) (c : r = n ∨ 0 < r) : n ^ J * r.factorial ≤ r ^ J * n.descFactorial r := by
  by_cases e : r = n
  · subst e; rw [Nat.descFactorial_self]
  have b := b.resolve_left e; have c := c.resolve_left e
  have full : n ^ r * r.factorial ≤ r ^ r * n.descFactorial r := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      ← Finset.card_range r, ← Finset.prod_const, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun i _ => by
      rw [Nat.mul_sub, Nat.mul_sub, mul_comm n r]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ a) _
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos c (r - J))
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel b]
  refine le_trans (Nat.mul_le_mul_right _ ?_) full
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a _)).trans (by rw [← pow_add, Nat.sub_add_cancel b])
theorem holds_one : Holds ν (fun _ => 1) 1 q d h := fun α B _ T P ψ _ ok => by
  simp only [db, dbOn_const, one_mul, energy]
  exact (weighted_fin_le T P ok _ fun _ => ψ).trans_eq (by rw [← Finset.sum_mul, sum_pmf, one_mul])
theorem Holds.add {Γ Γ' : Db V → ℝ≥0∞} {κ κ'} (H : Holds ν Γ κ q d h) (H' : Holds ν Γ' κ' q d h) :
    Holds ν (fun T => Γ T + Γ' T) (κ + κ') q d h := by
  simpa using Holds.sum Finset.univ (fun _ => 1) (fun b : Bool => bif b then κ else κ') (fun b => bif b then Γ else Γ')
    fun | true, _ => H | false, _ => H'

theorem shared_count (hM : 0 < M) (hD : ∀ i, M ≤ Fintype.card (D i)) (law : ∀ x i, C.kind x i → (ν x).map (C.digest i x) = unif (D i)) :
    ∃ Γ, C.Few ν Γ ∧ Holds ν Γ (.ofReal (1 + J * ∑ r ∈ Finset.Icc 2 (max J 2), (r : ℝ) ^ J / r.factorial *
      ((4 * Core.work q d (h + 1)) ^ r / M ^ (r - 1)))) q d h := by
  have w : 0 ≤ Core.work q d (h + 1) := sq_nonneg _
  let s (i : Fin J) (r : ℕ) := C.star ν (fun _ : Unit => i) fun _ : Fin (r - 1) => ()
  let n (T : Db V) (p : Σ i, D i) := (Finset.univ.filter fun x => C.Has ν T p.1 x p.2).card
  refine ⟨fun T => 1 + ∑ i, 1 * ∑ r ∈ Finset.Icc 2 (max J 2), .ofReal ((r : ℝ) ^ J / r.factorial) * s i r T,
    C.few_of (fun T _ => (max 1 (Finset.univ.sup (n T)) : ℕ)) (fun T i => by simp) (fun T i y => ?_) fun T => ?_,
    (holds_one.add (Holds.sum _ _ _ _ fun i _ => Holds.sum _ _ _ _ fun r _ => star_ofReal C hM hD law _ _)).mono
      (fun _ => le_rfl) (le_of_eq ?_)⟩
  · rw [sum_ind]; exact_mod_cast le_max_of_le_right (Finset.le_sup (f := n T) (Finset.mem_univ (⟨i, y⟩ : Σ i, D i)))
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases k : Finset.univ.sup (n T) ≤ 1
    · simp [max_eq_left k]
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ (by
      by_contra e; rw [Finset.not_nonempty_iff_eq_empty] at e; simp [e] at k) (n T)
    rw [hp] at k ⊢
    rw [max_eq_right (by omega)]
    let r := min (n T p) (max J 2)
    refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p.1)))
    rw [one_mul]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (show r ∈ _ by simp [r]; omega))
    refine le_trans ?_ (mul_le_mul_right (fiber_star C T p.1 p.2 (r - 1)) _)
    rw [show 1 + (r - 1) = r by omega, ← Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 ?_)
    exact_mod_cast pow_le_desc (n := n T p) (r := r) (J := J) (by omega) (by omega) (by omega)
  · rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_one, Fintype.card_unit]
    congr 2
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [ENNReal.ofReal_mul (by positivity), show 1 + (r - 1) = r by have := (Finset.mem_Icc.1 hr).1; omega]

theorem apart_count (hM : 0 < M) (hD : ∀ i, M ≤ Fintype.card (D i)) (law : ∀ x i, C.kind x i → (ν x).map (C.digest i x) = unif (D i))
    (apart : ∀ x i i', C.kind x i → C.kind x i' → i = i') :
    ∃ Γ, C.Few ν Γ ∧ Holds ν Γ (.ofReal ((1 + 8 * Core.work q d (h + 1) ^ 2 / M) ^ J)) q d h := by
  have w : 0 ≤ Core.work q d (h + 1) := sq_nonneg _
  let pair (T : Db V) (i : Fin J) (p : X × X) := p.1 ≠ p.2 ∧ ∃ y, C.Has ν T i p.1 y ∧ C.Has ν T i p.2 y
  refine ⟨fun T => ∑ A ∈ (Finset.univ : Finset (Fin J)).powerset, 2⁻¹ ^ A.card * C.star ν (fun i : A => i.1) id T,
    C.few_of (fun T i => 1 + 2⁻¹ * ∑ p, ind (pair T i p)) (fun T i => le_self_add) (fun T i y => ?_) fun T => ?_,
    (Holds.sum _ _ _ _ fun A _ => star_ofReal C hM hD law _ _).mono (fun _ => le_rfl) (le_of_eq ?_)⟩
  · let s := Finset.univ.filter fun x => C.Has ν T i x y
    have : (s.offDiag.card : ℝ≥0∞) ≤ ∑ p, ind (pair T i p) := by
      rw [sum_ind]
      exact_mod_cast Finset.card_le_card fun p hp => by
        simp only [s, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.2, y, hp.1, hp.2.1⟩
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right this _) _)
    rw [sum_ind, Finset.offDiag_card, ← ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp), mul_add, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, mul_one]
    have : 2 * s.card ≤ 2 + (s.card * s.card - s.card) := by
      rcases s.card with _ | _ | n
      · simp
      · simp
      · rw [← Nat.add_sub_assoc (Nat.le_mul_self _)]; exact Nat.le_sub_of_add_le (by nlinarith)
    exact_mod_cast this
  · rw [Finset.prod_one_add]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_coe_sort A]
    refine mul_le_mul_right (le_trans (prod_sum_ind fun i : A => pair T i)
      (C.le_star _ _ T (fun f => Sum.elim (fun i => (f i).1) fun i => (f i).2) (fun f k => ?_) fun f f' _ _ e =>
        funext fun i => Prod.ext (congrFun e (.inl i)) (congrFun e (.inr i)))) _
    · choose ne y a b using k
      refine ⟨?_, y, a, b⟩
      rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
      · rw [Subtype.ext (apart _ _ _ (a i).1 (e ▸ (a j).1))]
      · obtain rfl := Subtype.ext (apart _ _ _ (a i).1 (e ▸ (b j).1)); exact (ne i e).elim
      · obtain rfl := Subtype.ext (apart _ _ _ (b i).1 (e ▸ (a j).1)); exact (ne i e.symm).elim
      · rw [Subtype.ext (apart _ _ _ (b i).1 (e ▸ (b j).1))]
  · rw [show ∀ x : ℝ, x ^ J = ∏ _i : Fin J, x from fun x => by simp, Finset.prod_one_add,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [show (2⁻¹ : ℝ≥0∞) = .ofReal 2⁻¹ by simp [ENNReal.ofReal_inv_of_pos], ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), Finset.prod_const, Fintype.card_coe, pow_add, ← mul_pow, ← div_pow, ← mul_pow]
    congr 2; ring

theorem coreDigests_of {apart : Prop} {κ : (W M : ℝ) → ℕ → ℝ} (pos : ∀ W M J, 0 ≤ W → 0 < M → 0 ≤ κ W M J)
    (count : ∀ (X : Type) (V : X → Type) [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x)) (q d h J : ℕ) (D : Fin J → Type)
      [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (C : Links V D) (M : ℝ), 0 < M → (∀ i, M ≤ Fintype.card (D i)) →
      (∀ x i, C.kind x i → (ν x).map (C.digest i x) = unif (D i)) → (apart → ∀ x i i', C.kind x i → C.kind x i' → i = i') →
      ∃ Γ, C.Few ν Γ ∧ Holds ν Γ (.ofReal (κ (Core.work q d (h + 1)) M J)) q d h) :
    CoreDigests apart fun W ε M J => κ W M J * W * (√ε + J * √W / √M) ^ 2 := by
  intro X B α V _ _ _ J D _ _ ν uses kind digest want lucky T P ψ script q d h ε M h0 hM hD ap law later ne rare c ok one
  let C : Links V D := ⟨uses, kind, digest, want, later⟩
  obtain ⟨Γ, few, H⟩ := count X V ν q d h J D C M hM hD law ap
  have w : 0 ≤ Core.work q d (h + 1) := sq_nonneg _
  set W := Core.work q d (h + 1) with hW
  have A : After ν B Γ (.ofReal ((√ε + J * √W / √M) ^ 2))
      (fun g y z v => tables ν g * ν z v * ind (Win C lucky script (update g z v) y z)) q d h := fun T c z P ok χ => by
    refine le_of_rt ((after (μ := .ofReal M⁻¹) (ε := .ofReal ε) few ENNReal.ofReal_ne_top (by simpa using hM) (fun x i k y => ?_) ne
      (fun g m z => by simpa only [Common.mean, tsum_fintype] using rare g m z) script T c z P ok χ).trans (le_of_eq ?_))
    · rw [law x i k, PMF.uniformOfFintype_apply, ENNReal.ofReal_inv_of_pos hM, ← ENNReal.ofReal_natCast]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hD i))
    · rw [rt_mul _ (db ν Γ χ), rt_sq (by positivity), wk, ← hW, ← ENNReal.ofReal_mul (by positivity), rt_ofReal h0,
        rt_ofReal (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv]
      congr 2; ring
  have := whole_le ν A H (fun y => (script y).map Prod.snd) (fun g y z v k => by
    obtain ⟨m, e, -⟩ : Win C lucky script (update g z v) y z := by by_contra n; simp [ind, n] at k
    simp [e]) T P c ok ψ
  refine le_trans ?_ (this.trans ?_)
  · simp only [Skel.score, Common.mean, tsum_fintype (β := Table V), ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine ENNReal.tsum_le_tsum fun π => ?_
    calc _ ≤ ∑ z, ∑ g, tables ν g * (ind (Win C lucky script g (T.out π) z) * nsq (T.fin P g π ψ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun g _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          unfold ind; split_ifs with k
          · obtain ⟨m, z, e, l, ch⟩ := k
            exact le_trans (if_pos ⟨m, e, l, fun i _ => ch i⟩).ge (Finset.single_le_sum (f := fun z =>
              ind (Win C lucky script g (T.out π) z)) (fun _ _ => zero_le) (Finset.mem_univ z))
          · exact zero_le
      _ = _ := Finset.sum_congr rfl fun z _ => by rw [redraw ν z]; simp only [Finset.mul_sum, mul_assoc]
  · rw [wk, ← hW, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul w]
    exact (mul_le_of_le_one_right' one).trans (le_of_eq (by congr 1; ring))
theorem coreApart : CoreDigests True chainBound :=
  coreDigests_of (κ := fun W M J => (1 + 8 * W ^ 2 / M) ^ J) (fun _ _ _ _ _ => by positivity)
    fun _ _ _ _ _ _ _ _ _ _ _ _ C _ hM hD law ap => apart_count C hM hD law (ap trivial)
theorem coreShared : CoreDigests False sharedBound :=
  coreDigests_of (κ := fun W M J => 1 + J * ∑ r ∈ Finset.Icc 2 (max J 2), (r : ℝ) ^ J / r.factorial * ((4 * W) ^ r / M ^ (r - 1)))
    (fun _ _ _ _ _ => by positivity) fun _ _ _ _ _ _ _ _ _ _ _ _ C _ hM hD law _ => shared_count C hM hD law
end Vrf.Select
