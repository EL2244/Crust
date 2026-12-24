import PrivacyLifting.ComposedSearchStatements
import PrivacyLifting.SpreadWordBound
import PrivacyLifting.ReopenDerivation
open Finset Classical
noncomputable section
namespace SearchSampler
variable {X Y V Ω U : Type}

theorem pr_or [Fintype X] {p : X → ℝ} (hp : IsLaw p) (E F : X → Prop) : pr p (fun x => E x ∨ F x) ≤ pr p E + pr p F := by
  simp only [pr_eq, ← sum_add_distrib, ← mul_add]
  refine avg_le hp fun x => ?_
  by_cases e : E x
  · rw [ind_pos e, ind_pos (Or.inl e)]; linarith [ind_nonneg (F x)]
  · by_cases f : F x
    · rw [ind_pos f, ind_pos (Or.inr f), ind_neg e]; norm_num
    · rw [ind_neg e, ind_neg f, ind_neg (not_or.mpr ⟨e, f⟩)]; norm_num
theorem pr_snd [Fintype X] [Fintype Y] {p : X → ℝ} (hp : IsLaw p) (q : Y → ℝ) (E : Y → Prop) :
    pr (both p q) (fun z => E z.2) = pr q E := by
  rw [pr_both]
  show ∑ x, p x * pr q E = _
  rw [← sum_mul, hp.2, one_mul]
theorem pr_fst [Fintype X] [Fintype Y] (p : X → ℝ) {q : Y → ℝ} (hq : IsLaw q) (E : X → Prop) :
    pr (both p q) (fun z => E z.1) = pr p E := by
  rw [pr_both, pr_eq p E]
  refine sum_congr rfl fun x _ => ?_
  rw [pr_eq]
  show p x * ∑ y, q y * ind (E x) = _
  rw [← sum_mul, hq.2, one_mul]
theorem avg_const [Fintype X] {p : X → ℝ} (hp : IsLaw p) {f : X → ℝ} {B : ℝ} (h : ∀ x, f x ≤ B) : ∑ x, p x * f x ≤ B :=
  (avg_le hp h).trans (by rw [← sum_mul, hp.2, one_mul])
theorem pr_none [Fintype X] (p : X → ℝ) {E : X → Prop} (h : ∀ x, ¬ E x) : pr p E = 0 := by simp [pr, h]
theorem pr_all [Fintype X] {p : X → ℝ} (hp : IsLaw p) {E : X → Prop} (h : ∀ x, E x) : pr p E = 1 := by simp [pr, h, hp.2]

theorem few [Fintype U] {Q : U → ℝ} (hQ : IsLaw Q) (f : U → X) (k n : ℕ) (hn : 2 * √k + 1 ≤ n) :
    pr (iid Q k) (fun b => ¬ Many fun i => f (b i)) ≤ 5 * pr (iid Q n) (fun b => Rep fun i => f (b i)) := by
  refine le_trans (le_min (pr_le_one (law_iid hQ k) _) ?_) (rep U X Q f k n hQ hn)
  have g0 := pr_nonneg (law_both hQ hQ) (fun z => f z.1 = f z.2)
  have l2 := dup_avg (iid Q k) (fun a i => f (a i)) g0 (fun i j hij => (pair_iid hQ f i j hij).le)
  generalize pr (both Q Q) (fun z => f z.1 = f z.2) = γ at l2 g0 ⊢
  have pt : ∀ b : Fin k → U, ind (¬ Many fun i => f (b i)) ≤ 2 / k * dup (fun i => f (b i)) := fun b => by
    have d0 := dup_nonneg (fun i => f (b i))
    by_cases h : Many fun i => f (b i)
    · rw [ind_neg (not_not.mpr h)]; positivity
    rw [ind_pos h]
    obtain ⟨G, hG, hc⟩ := distinct (fun i => f (b i)) (fun _ => False)
    have sub : G.card ≤ (univ.image fun i => f (b i)).card := card_le_card fun v hv => by simpa using (hG v hv).1
    unfold Many at h
    have h1 : 2 * G.card < k := by omega
    have h2 : 2 * (G.card : ℝ) < k := by exact_mod_cast h1
    have h3 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) h2
    simp only [ind_neg not_false, sum_const_zero] at hc
    rw [div_mul_eq_mul_div, le_div_iff₀ h3]; linarith
  rw [pr_eq]
  refine (avg_le (law_iid hQ k) pt).trans ?_
  have e : ∑ b, iid Q k b * (2 / k * dup (fun i => f (b i))) = 2 / k * ∑ b, iid Q k b * dup (fun i => f (b i)) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e]
  rcases Nat.eq_zero_or_pos k with rfl | hN
  · simp
  have h3 : (0 : ℝ) < k := by exact_mod_cast hN
  have := mul_le_mul_of_nonneg_left l2 (show (0 : ℝ) ≤ 2 / k by positivity)
  have e : 2 / (k : ℝ) * (k * k * γ / 2) = k * γ := by field_simp
  have : 0 ≤ (k : ℝ) * γ := by positivity
  linarith

theorem searchComposed : SearchComposed := by
  intro W X V Ω _ _ f g T Q μ N N' n n' ρ w ε' ε'' εg hT hQ hμ hn hn' ν h1 h2 h3
  have hν : IsLaw ν := law_both hT (law_both hT hT)
  have hL := law_both (law_iid (law_iid hQ N') ρ) (law_iid hν N)
  have hM := law_both (law_iid hQ N') (law_iid hν N)
  have pt : ∀ ω, pr (both (iid (iid Q N') ρ) (iid ν N))
      (fun z => ∃ r, Miss (fun i => g ω (f (w ω r, z.1 r i))) (fun j => g ω (f (z.2 j)))) ≤
      5 * ε'' + ∑ r, (5 * pr (iid Q n') (fun b => Rep fun i => f (w ω r, b i)) +
        pr (both (iid Q N') (iid ν N)) (fun z => Game (g ω) (fun i => f (w ω r, z.1 i)) (fun j => f (z.2 j)))) := fun ω => by
    refine (pr_mono hL (F := fun z => (¬ Many fun j => f (z.2 j)) ∨ ∃ r, (¬ Many fun i => f (w ω r, z.1 r i)) ∨
      Game (g ω) (fun i => f (w ω r, z.1 r i)) (fun j => f (z.2 j))) ?_).trans ((pr_or hL _ _).trans (add_le_add ?_ ?_))
    · rintro z ⟨r, hr⟩
      by_cases a : Many fun j => f (z.2 j)
      · by_cases b : Many fun i => f (w ω r, z.1 r i)
        · exact Or.inr ⟨r, Or.inr ⟨hr, b, a⟩⟩
        · exact Or.inr ⟨r, Or.inl b⟩
      · exact Or.inl a
    · refine (pr_snd (law_iid (law_iid hQ N') ρ) (iid ν N) (fun b => ¬ Many fun j => f (b j))).le.trans ((few hν f N n hn).trans ?_)
      linarith
    · refine (pr_union hL (fun r z => (¬ Many fun i => f (w ω r, z.1 r i)) ∨
        Game (g ω) (fun i => f (w ω r, z.1 r i)) (fun j => f (z.2 j)))).trans (sum_le_sum fun r _ => ?_)
      refine le_trans (le_of_eq ?_) ((pr_or hM (fun z => ¬ Many fun i => f (w ω r, z.1 i))
        (fun z => Game (g ω) (fun i => f (w ω r, z.1 i)) (fun j => f (z.2 j)))).trans (add_le_add ?_ le_rfl))
      · rw [pr_both, pr_both]
        exact marg1 (law_iid hQ N') r (fun a => pr (iid ν N) (fun y => (¬ Many fun i => f (w ω r, a i)) ∨
          Game (g ω) (fun i => f (w ω r, a i)) (fun j => f (y j))))
      · exact (pr_fst (iid Q N') (law_iid hν N) (fun a => ¬ Many fun i => f (w ω r, a i))).le.trans
          (few hQ (fun u => f (w ω r, u)) N' n' hn')
  rw [pr_both]
  refine (avg_le hμ pt).trans ?_
  simp only [mul_add (μ _) (5 * ε''), sum_add_distrib (f := fun ω => μ ω * (5 * ε''))]
  refine add_le_add (by rw [← sum_mul, hμ.2, one_mul]) ?_
  simp only [mul_sum]
  rw [sum_comm]
  calc _ ≤ ∑ _r : Fin ρ, (5 * ε' + εg) := sum_le_sum fun r _ => by
        have a := h1 r
        have b := h3 r
        rw [pr_both] at a b
        simp only [mul_add, sum_add_distrib, mul_left_comm (μ _) 5, ← mul_sum]
        exact add_le_add (by linarith) b
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem split1 {R : Type} [Fintype R] [Fintype X] [Fintype V] {l : ℕ} (σ : R ⊕ Fin l ≃ X) (q : V → ℝ) (E : (X → V) → Prop) :
    pr (fun g : X → V => ∏ x, q (g x)) E =
      pr (both (fun c : R → V => ∏ x, q (c x)) (iid q l)) (fun z => E (fun x => Sum.elim z.1 z.2 (σ.symm x))) := by
  rw [pr_eq, pr_eq]
  refine (Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow R (Fin l) V).symm.trans (Equiv.arrowCongr σ (Equiv.refl V))) _ _ fun z => ?_).symm
  have : ((Equiv.sumArrowEquivProdArrow R (Fin l) V).symm.trans (Equiv.arrowCongr σ (Equiv.refl V))) z =
    fun x => Sum.elim z.1 z.2 (σ.symm x) := rfl
  rw [this, Equiv.prod_comp σ.symm (fun y => q (Sum.elim z.1 z.2 y)), Fintype.prod_sum_type]
  rfl

theorem pick {n k : ℕ} (s : Fin n → X) (A : Finset X) (hs : Many s) (hA : 4 * A.card ≤ n) (hk : n = 4 * k) :
    ∃ a : Fin k → X, Function.Injective a ∧ ∀ i, (∃ j, s j = a i) ∧ a i ∉ A := by
  have := le_card_sdiff A (univ.image s)
  unfold Many at hs
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (s := univ.image s \ A) (n := k) (by omega)
  refine ⟨fun i => ((equivFinOfCardEq hc).symm i).1, fun i j e => (equivFinOfCardEq hc).symm.injective (Subtype.ext e), fun i => ?_⟩
  simpa using hB ((equivFinOfCardEq hc).symm i).2

theorem law_unif [Fintype Y] [Nonempty Y] : IsLaw (unif Y) := ⟨fun _ => by unfold unif; positivity, by simp [unif]⟩

theorem randG : RandG := by
  intro X V _ _ _ N N' s t A g₀ hs ht hA ⟨k, hk⟩ ⟨l, hl⟩ δ
  have hδ : 0 ≤ δ := by positivity
  by_cases d : ∃ i j, t i = s j
  · obtain ⟨i, j, e⟩ := d
    rw [pr_none _ fun g h => h i j (congrArg (A.piecewise g₀ g) e)]; positivity
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · subst hk
    simpa using pr_le_one law_unif _
  obtain ⟨a, ai, ha⟩ := pick s A hs (by omega) hk
  obtain ⟨b, bi, hb⟩ := pick t A ht (by omega) hl
  obtain ⟨R, _, σ, hσ⟩ : ∃ (R : Type) (_ : Fintype R) (σ : R ⊕ Fin l ≃ X), ∀ j, σ (Sum.inr j) = b j :=
    ⟨{x // ¬ x ∈ Set.range b}, inferInstance, (Equiv.sumComm _ _).trans
      ((Equiv.sumCongr (Equiv.ofInjective b bi) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range b))), fun j => rfl⟩
  have ex : ∀ i, ∃ r, σ (Sum.inl r) = a i := fun i => by
    obtain ⟨r | j, e⟩ := σ.surjective (a i)
    · exact ⟨r, e⟩
    · obtain ⟨x, hx⟩ := (ha i).1
      obtain ⟨y, hy⟩ := (hb j).1
      exact absurd ⟨y, x, by rw [hx, hy, ← hσ, e]⟩ d
  choose a' ha' using ex
  have hq : IsLaw (unif V) := law_unif
  have eu : unif (X → V) = fun g : X → V => ∏ x, unif V (g x) := by funext g; simp [unif]
  have hμ : IsLaw (fun c : R → V => ∏ x, unif V (c x)) := by
    have : (fun c : R → V => ∏ x, unif V (c x)) = unif (R → V) := by funext g; simp [unif]
    rw [this]; exact law_unif
  have := core hq hμ (fun x => x) l (fun c i => c (a' i)) (t := δ) (lam := 0) (γ := δ) (B := Real.exp (-δ * N * N' / 32)) k0 hδ hδ
    (Real.exp_pos _).le (fun m m0 m1 => (pow_le_exp l m0 m1).trans (le_of_eq (by subst hk hl; congr 1; push_cast; ring)))
    (fun i => (pr_none _ fun c => by rw [pr_point]; exact lt_irrefl _).le)
    (fun i j hij => by
      rw [pr_eq]
      refine (marg2 hq (a' i) (a' j) (fun e => hij (ai (by rw [← ha', ← ha', e]))) (fun u u' => ind (u = u'))).le.trans
        (avg_const hq fun u => ?_)
      have := pr_point (unif V) u
      rw [pr_eq] at this
      simp only [eq_comm (a := u)]
      exact this.le)
  rw [eu, split1 σ]
  refine (pr_mono (law_both hμ (law_iid hq l)) fun z h i j e => ?_).trans (this.trans ?_)
  · obtain ⟨x, hx⟩ := (ha i).1
    obtain ⟨y, hy⟩ := (hb j).1
    refine h y x ?_
    simp only [Function.comp]
    rw [hx, hy, piecewise_eq_of_notMem _ _ _ (ha i).2, piecewise_eq_of_notMem _ _ _ (hb j).2]
    rw [← hσ, ← ha', σ.symm_apply_apply, σ.symm_apply_apply]
    exact e.symm
  · have : 0 ≤ (k : ℝ) * δ := by positivity
    subst hk; push_cast; linarith

/-- Resampling outside the asked set keeps the uniform law. -/
theorem resample [Fintype X] [Fintype V] [Nonempty V] (A : (X → V) → Finset X) (hA : ∀ g g', (∀ x ∈ A g, g' x = g x) → A g' = A g)
    (F : (X → V) → ℝ) : ∑ g, unif (X → V) g * F g = ∑ g, unif (X → V) g * ∑ g', unif (X → V) g' * F ((A g).piecewise g g') := by
  have inv : Function.Involutive (fun z : (X → V) × (X → V) => ((A z.1).piecewise z.1 z.2, (A z.1).piecewise z.2 z.1)) := fun z => by
    have e := hA z.1 ((A z.1).piecewise z.1 z.2) fun x hx => piecewise_eq_of_mem _ _ _ hx
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> by_cases hx : x ∈ A z.1 <;> simp [piecewise, e, hx]
  have := Equiv.sum_comp inv.toPerm (fun z => unif (X → V) z.1 * (unif (X → V) z.2 * F z.1))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  simp only [mul_sum]
  refine Eq.trans ?_ this.symm
  refine sum_congr rfl fun g _ => ?_
  show _ = ∑ y, unif (X → V) g * (unif (X → V) y * F g)
  rw [← mul_sum, ← sum_mul, (law_unif (Y := X → V)).2, one_mul]

theorem asked : Asked := by
  intro C Z W X V _ _ _ _ _ κ ξ N N' s t A w hκ hξ hA h4 h4' hq δ
  rw [pr_both, Fintype.sum_prod_type]
  simp only [both, mul_assoc, ← mul_sum]
  refine avg_const hκ fun c => ?_
  rw [resample (fun g => A (c, g)) (fun g g' h => (hq c g g' h).1)]
  refine avg_const law_unif fun g => ?_
  have e : ∀ g', w (c, (A (c, g)).piecewise g g') = w (c, g) := fun g' => (hq c g _ fun x hx => piecewise_eq_of_mem _ _ _ hx).2
  simp only [e, pr_eq, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm _ (ξ _), ← mul_sum]
  refine avg_const hξ fun z => ?_
  rw [← pr_eq]
  by_cases m : Many (t (w (c, g)) z) ∧ Many (s z)
  · refine (pr_mono law_unif fun g' h => h.1).trans ((randG X V N N' (s z) _ (A (c, g)) g m.2 m.1 (hA _) h4 h4').trans (le_of_eq ?_))
    simp only [δ, mul_assoc]
  · rw [pr_none _ fun g' h => m h.2]; positivity

theorem lower {W : Type} [Zero W] (H : Hs W) (P : W → Prop) (n : W) (m : Multiset W) (h0 : ∃ x, P x) (ho : Opens H n m)
    (h : ∀ w ∈ m, Stamp H P (L H [w])) : Stamp H P n := by
  have := wanted W H (fun w => Stamp H P (L H [w])) n m (h0.imp fun _ => Stamp.close) ho
    (fun w hw => ⟨w, w, w, w, w, h w hw, h w hw, h w hw, rfl⟩)
  clear ho h
  induction this with
  | close hx => exact hx
  | one _ g ih => exact Stamp.one ih g
  | two _ _ g i1 i2 => exact Stamp.two i1 i2 g

theorem heads : Heads := by
  intro W _ H P
  have a : ∀ x y z w u v, L H [x, y, z] = L H [w, u, v] → Gather H (L H [x, y, z]) (L H []) (L H [w]) := fun x y z w u v e => by
    rw [e]; exact (reopen W H (fun _ => True) w u v trivial trivial trivial).2 w u v rfl
  refine ⟨a, fun n m h0 ho h => lower H P n m h0 ho fun w hw => ?_⟩
  obtain ⟨x, y, z, u, v, hx, hy, hz, e⟩ := h w hw
  exact Stamp.one (reopen W H P x y z hx hy hz).1 (a x y z w u v e)
end SearchSampler
