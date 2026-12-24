import LayoutProtocol.ModulusForm
/-! Coefficientwise forms, quotients by X - t, Bezout with degrees. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
section
variable {B R : Type} [Field B] [CommRing R] [Algebra B R] (π : R →ₗ[B] B)
lemma hX_coeff (H : R[X]) (n : ℕ) : (piX π H).coeff n = π (H.coeff n) := by
  simp only [piX, Polynomial.sum, finsetSum_coeff, coeff_monomial, sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
lemma hX_add (H H' : R[X]) : piX π (H + H') = piX π H + piX π H' := by ext; simp [hX_coeff]
lemma hX_sub (H H' : R[X]) : piX π (H - H') = piX π H - piX π H' := by ext; simp [hX_coeff]
lemma hX_zero : piX π 0 = 0 := by ext; simp [hX_coeff]
lemma hX_C (a : R) : piX π (C a) = C (π a) := by
  ext n; simp only [hX_coeff, coeff_C]; split_ifs <;> simp
lemma hX_sum {ι : Type} (T : Finset ι) (H : ι → R[X]) : piX π (∑ i ∈ T, H i) = ∑ i ∈ T, piX π (H i) := by
  ext; simp [hX_coeff]
lemma hX_mul (f : B[X]) (H : R[X]) : piX π (f.map (algebraMap B R) * H) = f * piX π H := by
  ext n
  simp only [hX_coeff, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul]
lemma hX_X (H : R[X]) : piX π (X * H) = X * piX π H := by
  rw [← hX_mul, map_X]
lemma hX_deg {H : R[X]} {n : ℕ} (h : H.degree < n) : (piX π H).degree < n := by
  rw [degree_lt_iff_coeff_zero] at *
  intro m hm
  rw [hX_coeff, h m hm, map_zero]
lemma hX_eval (H : R[X]) (x : B) : (piX π H).eval x = π (H.eval (algebraMap B R x)) := by
  induction H using Polynomial.induction_on' with
  | add a b ha hb => simp [hX_add, ha, hb]
  | monomial n a =>
    have : (monomial n a : R[X]) = (X ^ n : B[X]).map (algebraMap B R) * C a := by
      rw [Polynomial.map_pow, map_X, mul_comm, C_mul_X_pow_eq_monomial]
    rw [eval_monomial, this, hX_mul, hX_C, ← map_pow, mul_comm a, ← Algebra.smul_def, map_smul, eval_mul,
      eval_pow, eval_X, eval_C, smul_eq_mul]

lemma quo_mul (t : R) (H : R[X]) : (X - C t) * (H /ₘ (X - C t)) = H - C (H.eval t) := by
  have := modByMonic_add_div H (X - C t)
  rw [modByMonic_X_sub_C_eq_C_eval] at this
  linear_combination this
lemma quo_eq {t : R} {H q : R[X]} (h : (X - C t) * q = H - C (H.eval t)) : H /ₘ (X - C t) = q :=
  (monic_X_sub_C t).isRegular.left (show (X - C t) * _ = (X - C t) * _ by rw [quo_mul, h])

variable {W : Type} [Fintype W] (t : R) (ψ : W → R)
noncomputable def numer (f : W → B[X]) : R[X] := ∑ i, C (ψ i) * (f i).map (algebraMap B R)
lemma numer_eval (f : W → B[X]) : (numer ψ f).eval t = dot t ψ f := by
  simp [numer, dot, eval_finsetSum, eval_map_algebraMap]
lemma Xi_one (η : R) (f : W → B[X]) : Xi t ψ η (1, f) = numer ψ f /ₘ (X - C t) := by
  refine quo_eq ?_
  rw [quo_mul]
  simp [numer]
lemma numer_deg {f : W → B[X]} {k : ℕ} (h : ∀ i, (f i).degree < k) : (numer ψ f).degree < k := by
  simp only [degree_lt_iff_coeff_zero] at *
  intro m hm
  simp [numer, h _ m hm]
lemma Xi_deg (η : R) {f : W → B[X]} {k : ℕ} (h : ∀ i, (f i).degree < k) : (Xi t ψ η (1, f)).degree < k := by
  rw [Xi_one]; exact (degree_divByMonic_le _ _).trans_lt (numer_deg ψ h)
lemma Xi_ev (f : W → B[X]) {x : B} (hx : Free t x) (η : R) :
    (Xi t ψ η (1, f)).eval (algebraMap B R x) = qu t ψ (dot t ψ f) x fun i => (f i).eval x := by
  have := congrArg (eval (algebraMap B R x)) (quo_mul t (numer ψ f))
  rw [numer_eval, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, numer_eval] at this
  rw [Xi_one, qu, ← Ring.inverse_mul_cancel_left _ (eval _ _) hx, this, dot]
  congr 2
  exact sum_congr rfl fun i _ => by rw [aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.smul_def, mul_comm]
lemma view_add (m : B[X]) (R' : W → B[X]) (T : Finset B) (f g : W → B[X]) :
    view t ψ m R' π T (f + g) = view t ψ m R' π T f + view t ψ m R' π T g := by
  have e : numer ψ (f + g) = numer ψ f + numer ψ g := by simp [numer, mul_add, sum_add_distrib]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [view, dot, mul_add, sum_add_distrib]
  · simp only [view, zOf, Xi_one, e, add_divByMonic, hX_add, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add,
      sum_add_distrib]
    ring
  · ext; simp [view]
end

section
variable {B : Type} [Field B]
lemma deg_of_mul {p h : B[X]} (hp : p ≠ 0) {n : ℕ} (e : (p * h).degree < (n + p.natDegree : ℕ)) :
    h.degree < n := by
  rw [deg_lt_iff] at *
  by_cases h0 : h = 0
  · exact .inl h0
  · have := e.resolve_left (mul_ne_zero hp h0)
    rw [natDegree_mul hp h0] at this
    exact .inr (by omega)

lemma bezout_deg {L : Type} [Fintype L] (P : L → B[X]) (l₀ : L) {s n : ℕ} (h1 : (P l₀).Monic)
    (h2 : (P l₀).natDegree = s) (h3 : ∀ l, (P l).natDegree ≤ s) (hc : ∀ p, (∀ l, p ∣ P l) → IsUnit p)
    (hn : s ≤ n) {y : B[X]} (hy : y.degree < (n + s : ℕ)) :
    ∃ h : L → B[X], (∀ l, (h l).degree < n) ∧ ∑ l, h l * P l = y := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range P))).principal
  have u : IsUnit d := hc d fun o => Ideal.mem_span_singleton.1 (by
    change P o ∈ Submodule.span _ _; rw [← hd]; exact Ideal.subset_span ⟨o, rfl⟩)
  have : y ∈ Ideal.span (Set.range P) := by rw [hd]; exact Ideal.mem_span_singleton.2 u.dvd
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
  have r : ∀ l, (c l %ₘ P l₀).degree < n := fun l => by
    have := degree_modByMonic_lt (c l) h1
    rw [degree_eq_natDegree h1.ne_zero, h2] at this
    exact deg_lt_mono this hn
  set q := ∑ l, (c l /ₘ P l₀) * P l
  have e : P l₀ * q = y - ∑ l, (c l %ₘ P l₀) * P l := by
    rw [← hc, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun l _ => by linear_combination P l * modByMonic_add_div (c l) (P l₀)
  have hq : q.degree < n := deg_of_mul h1.ne_zero (by
    rw [e, h2]
    exact deg_sub_lt hy (deg_sum_lt _ fun l _ => by rw [mul_comm]; exact deg_mul_lt (h3 l) (r l) le_rfl))
  refine ⟨fun l => c l %ₘ P l₀ + if l = l₀ then q else 0, fun l => deg_add_lt (r l) ?_, ?_⟩
  · split_ifs
    · exact hq
    · simp
  · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    linear_combination e

lemma div_step {s : ℕ} {M : B[X]} (h1 : M.Monic) (h2 : M.natDegree = s) (H : B[X]) :
    (H * X) /ₘ M = X * (H /ₘ M) + C ((H %ₘ M).coeff (s - 1)) := by
  have e : M.degree = s := by rw [degree_eq_natDegree h1.ne_zero, h2]
  refine (div_modByMonic_unique _ (X * (H %ₘ M) - C ((H %ₘ M).coeff (s - 1)) * M) h1 ⟨?_, ?_⟩).1
  · linear_combination X * modByMonic_add_div H M
  · have r := degree_modByMonic_lt H h1
    rw [e, degree_lt_iff_coeff_zero] at *
    intro n hn
    rw [coeff_sub, coeff_C_mul]
    rcases n with _ | n
    · rw [r (s - 1) (by omega)]; simp
    · rw [coeff_X_mul]
      rcases hn.eq_or_lt with rfl | hn
      · rw [← h2, h1.coeff_natDegree, h2]; simp
      · rw [r n (by omega), coeff_eq_zero_of_natDegree_lt (p := M) (by omega)]; simp

lemma dvd_pr [Fintype B] {s : ℕ} {p : B[X]} (hp : p.Monic) (hs : p.natDegree ≤ s) (A : B[X]) :
    Pr (fun c : Fin s → B => p ∣ A + pol c) ≤ 1 / (Fintype.card B : ℝ) ^ p.natDegree := by
  have q := Q_gt (B := B)
  by_cases h : ∃ c : Fin s → B, p ∣ A + pol c
  swap
  · rw [Pr_false (not_exists.1 h)]; positivity
  obtain ⟨c₀, h0⟩ := h
  have : ∀ c : Fin s → B, p ∣ A + pol c → ∃ e : Fin (s - p.natDegree) → B, pol c - pol c₀ = p * pol e :=
    fun c hc => by
      obtain ⟨g, hg⟩ := dvd_sub hc h0
      rw [add_sub_add_left_eq_sub] at hg
      obtain ⟨e, rfl⟩ := pol_surj (deg_of_mul (h := g) (n := s - p.natDegree) hp.ne_zero (by
        rw [← hg, Nat.sub_add_cancel hs]; exact deg_sub_lt (pol_deg _) (pol_deg _)))
      exact ⟨e, hg⟩
  choose! e he using this
  refine (Pr_le_of_card (n := Fintype.card B ^ (s - p.natDegree)) ?_).trans_eq ?_
  · have := card_le_card_of_injOn (s := {c : Fin s → B | p ∣ A + pol c}) (t := univ) e (fun _ _ => by simp)
      fun a ha b hb hab => pol_inj (by
        have h1 := he a (by simpa using ha)
        have h2 := he b (by simpa using hb)
        rw [hab] at h1
        linear_combination h1 - h2)
    simpa using this
  · simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, Nat.sub_add_cancel hs, one_mul]
end

section
variable {B K W L G V : Type} [Field B] [Field K] [Algebra B K] [Fintype B] [Fintype K] [Fintype W]
  [Fintype L] [Fintype V] {s dd : ℕ}

lemma quo_pi (τ : K →ₗ[B] B) (c π₀ : Fin s → K) (H : K[X]) :
    piX (piOf τ c π₀) (H.map (algebraMap K (Rg c)) /ₘ (X - C (AdjoinRoot.root _))) =
      piX τ ((pol π₀ * H) /ₘ Mod c) := by
  induction H using Polynomial.induction_on with
  | C a =>
    rw [quo_eq (q := 0) (by simp), (divByMonic_eq_zero_iff (Mod_monic c)).2, hX_zero, hX_zero]
    rw [Mod_degree, mul_comm]
    exact deg_mul_lt (d := 0) (by simp) (pol_deg _) le_rfl
  | add a b ha hb => simp only [Polynomial.map_add, add_divByMonic, mul_add, hX_add, ha, hb]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = H at ih ⊢
    rw [← mul_assoc, div_step (Mod_monic c) (Mod_deg c), hX_add, hX_X, ← ih, hX_C, ← piOf_mk, ← hX_C, ← hX_X,
      ← hX_add]
    congr 1
    refine quo_eq ?_
    have := quo_mul (AdjoinRoot.root (Mod c)) (H.map (algebraMap K (Rg c)))
    rw [eval_map_algebraMap, AdjoinRoot.aeval_eq] at this
    rw [eval_map_algebraMap, AdjoinRoot.aeval_eq, Polynomial.map_mul, map_X, map_mul, AdjoinRoot.mk_X, C_mul]
    linear_combination X * this
end
end ClaimLayer.LayerProofs
