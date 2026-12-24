import ProjectedQuotients.SampleLawDefinitions
/-! Cheap upper bounds for the sums in `epsLong` and `epsLongG`. -/
open Finset
namespace ProjQuotientTest

lemma star_le {n d A a u : ℕ} (h : d + 1 + a + u ≤ A) :
    (n.choose (d + 1 + a) : ℝ) / (A - u).choose (d + 1 + a) ≤
      n.choose (d + 1) / A.choose (d + 1) * (n ^ a * A ^ u / (A - d - 1).descFactorial (a + u)) := by
  have c : ∀ n m k : ℕ, (n.choose k : ℝ) / m.choose k = n.descFactorial k / m.descFactorial k := fun n m k => by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [mul_div_mul_left _ _ (by positivity)]
  have p : ∀ {m k : ℕ}, k ≤ m → (0 : ℝ) < m.descFactorial k := fun h => by
    exact_mod_cast Nat.descFactorial_pos.2 h
  have e1 := Nat.descFactorial_mul_descFactorial (n := n) (show d + 1 ≤ d + 1 + a by omega)
  have e2 := Nat.descFactorial_mul_descFactorial (n := A) (show u ≤ d + 1 + a + u by omega)
  have e3 := Nat.descFactorial_mul_descFactorial (n := A) (show d + 1 ≤ d + 1 + a + u by omega)
  rw [show d + 1 + a - (d + 1) = a by omega] at e1
  rw [show d + 1 + a + u - u = d + 1 + a by omega] at e2
  rw [show d + 1 + a + u - (d + 1) = a + u by omega, ← e2, ← Nat.sub_sub] at e3
  have b1 : (n - (d + 1)).descFactorial a ≤ n ^ a :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have b2 := Nat.descFactorial_le_pow A u
  rw [c, c, div_mul_div_comm, div_le_div_iff₀ (p (by omega)) (mul_pos (p (by omega)) (p (by omega)))]
  have : n.descFactorial (d + 1 + a) * (A.descFactorial (d + 1) * (A - d - 1).descFactorial (a + u)) ≤
      n.descFactorial (d + 1) * (n ^ a * A ^ u) * (A - u).descFactorial (d + 1 + a) := by
    rw [mul_comm (A.descFactorial (d + 1)), e3, ← e1]
    calc _ = n.descFactorial (d + 1) * ((n - (d + 1)).descFactorial a * A.descFactorial u) *
          (A - u).descFactorial (d + 1 + a) := by ring
      _ ≤ _ := by gcongr
  exact_mod_cast this

lemma conv_le {y : ℝ} (hy : 0 ≤ y) {N m₀ m M : ℕ} (h1 : m₀ ≤ m) (h2 : m ≤ M) (h3 : M ≤ N) :
    y ^ m / N.descFactorial m ≤ y ^ m₀ / N.descFactorial m₀ + y ^ M / N.descFactorial M := by
  have p : ∀ {m k : ℕ}, k ≤ m → (0 : ℝ) < m.descFactorial k := fun h => by
    exact_mod_cast Nat.descFactorial_pos.2 h
  rcases le_total y (N - m : ℕ) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
    have e := Nat.descFactorial_mul_descFactorial (n := N) h1
    rw [Nat.add_sub_cancel_left] at e
    have b : y ^ t ≤ (N - m₀).descFactorial t := (pow_le_pow_left₀ hy h t).trans (by
      exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial (N - m₀) t))
    rw [← e, div_le_div_iff₀ (by rw [e]; exact p (by omega)) (p (by omega)), pow_add]
    push_cast
    rw [mul_assoc]
    gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h2
    have e := Nat.descFactorial_mul_descFactorial (n := N) h2
    rw [Nat.add_sub_cancel_left] at e
    have b : ((N - m).descFactorial t : ℝ) ≤ y ^ t :=
      le_trans (by exact_mod_cast Nat.descFactorial_le_pow _ _) (pow_le_pow_left₀ (by positivity) h t)
    rw [← e, div_le_div_iff₀ (p (by omega)) (by rw [e]; exact p (by omega)), pow_add]
    push_cast
    rw [mul_assoc]
    gcongr

variable {Q n d s A r h : ℕ} {cap capb wb : ℝ}

lemma LL_le_Lj {i u j : ℕ} (h1 : i < j) (h2 : j ≤ 2 * i + 1) (h3 : j ≤ A - d - u) :
    LL Q n d A i u ≤ Lj Q n d A i u j :=
  csInf_le ((Set.finite_Ioc _ _).image _).bddBelow ⟨j, ⟨h1, le_min h2 h3⟩, rfl⟩
lemma LL_nn (hQ : 2 ≤ Q) (i u : ℕ) : 0 ≤ LL Q n d A i u := Real.sInf_nonneg (by
  rintro _ ⟨j, -, rfl⟩
  have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have : (1 : ℝ) ≤ Q ^ (2 * i + 2 - j) := one_le_pow₀ (by linarith)
  unfold Lj
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity))
lemma w0_pos' : 0 < w0 Q n s := Real.exp_pos _
lemma wt_nn (i u : ℕ) : 0 ≤ wt Q n s i u := by have := @w0_pos' Q n s; unfold wt; positivity
lemma Lw_nn (hQ : 2 ≤ Q) (hc : 0 ≤ cap) (t : ℕ × ℕ) : 0 ≤ Lw Q n d s A cap t :=
  mul_nonneg (LL_nn hQ _ _) (le_min hc (wt_nn _ _))

/-- a cell of the head, relative to `C(n,k)/C(A,k)` -/
noncomputable def cellR (Q n d s A : ℕ) (capb wb : ℝ) (i u : ℕ) : ℝ :=
  n ^ (2 * i) * A ^ u / (A - d - 1).descFactorial (2 * i + u) *
    min capb (wb * n ^ u / u.factorial / Q ^ (s * (i + u)))

lemma head_le (hQ : 2 ≤ Q) (hc : 0 ≤ cap) (h1 : cap ≤ capb) (h2 : w0 Q n s ≤ wb) {i u : ℕ}
    (hi : d + 1 + 2 * i + u ≤ A) :
    Lw Q n d s A cap (i, u) ≤ n.choose (d + 1) / A.choose (d + 1) * cellR Q n d s A capb wb i u := by
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [cellR, ← mul_assoc]
  refine mul_le_mul ((LL_le_Lj (j := 2 * i + 1) (by omega) le_rfl (by omega)).trans ?_)
    (min_le_min h1 (by unfold wt; gcongr)) (le_min hc (wt_nn _ _)) (by positivity)
  rw [Lj, show 2 * i + 2 - (2 * i + 1) = 1 by omega, pow_one, div_self (by linarith), one_mul,
    show d + (2 * i + 1) = d + 1 + 2 * i by omega]
  exact star_le hi

/-- a bound for every cell with `2i + u ≥ m` -/
noncomputable def farR (Q n d s A r h : ℕ) (wb : ℝ) (m : ℕ) : ℝ :=
  Q / (Q - 1) * wb * ((n / h) ^ m / (A - d - 1).descFactorial m +
    (n / h) ^ min (2 * r) (A - d - 1) / (A - d - 1).descFactorial (min (2 * r) (A - d - 1)) +
    if A - d - 1 < 2 * r then
      (Q : ℝ) ^ ((2 - s) * r) * n ^ (A - d - 1) / (Q ^ (A - d - 1) * (A - d - 1).descFactorial (A - d - 1)) else 0)

lemma far_le (hQ : 2 ≤ Q) (hc : 0 ≤ cap) (h2 : w0 Q n s ≤ wb) (hs : s ≤ 2) (hA : d + 1 + r ≤ A) (h0 : 0 < h)
    (hh : h * h ≤ Q ^ s) (hh' : A * h ≤ Q ^ s) (hAQ : A ≤ Q) {i u m : ℕ} (hr : i + u ≤ r)
    (hm : m ≤ 2 * i + u) :
    Lw Q n d s A cap (i, u) ≤ n.choose (d + 1) / A.choose (d + 1) * farR Q n d s A r h wb m := by
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq : (1 : ℝ) ≤ Q / (Q - 1) := (one_le_div (by linarith)).2 (by linarith)
  have hw : 0 < wb := w0_pos'.trans_le h2
  have h0' : (0 : ℝ) < h := by exact_mod_cast h0
  have hf : (1 : ℝ) ≤ u.factorial := by exact_mod_cast u.factorial_pos
  have hwt : min cap (wt Q n s i u) ≤ wb * n ^ u / Q ^ (s * (i + u)) := (min_le_right _ _).trans (by
    unfold wt; gcongr; exact (div_le_self (by have := @w0_pos' Q n s; positivity) hf).trans (by gcongr))
  by_cases hi : d + 1 + 2 * i + u ≤ A
  · refine (head_le hQ hc le_rfl h2 hi).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have c := conv_le (y := n / h) (by positivity) hm (show _ ≤ min (2 * r) (A - d - 1) by omega) (min_le_right _ _)
    have k : (n : ℝ) ^ (2 * i) * A ^ u * (n ^ u / Q ^ (s * (i + u))) ≤ (n / h) ^ (2 * i + u) := by
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have : n ^ (2 * i) * A ^ u * n ^ u * h ^ (2 * i + u) ≤ n ^ (2 * i + u) * Q ^ (s * (i + u)) :=
        calc _ = n ^ (2 * i + u) * ((h * h) ^ i * (A * h) ^ u) := by ring
          _ ≤ n ^ (2 * i + u) * ((Q ^ s) ^ i * (Q ^ s) ^ u) := by gcongr
          _ = _ := by ring
      exact_mod_cast this
    calc cellR Q n d s A cap wb i u
        ≤ n ^ (2 * i) * A ^ u / (A - d - 1).descFactorial (2 * i + u) * (wb * n ^ u / Q ^ (s * (i + u))) := by
          unfold cellR
          gcongr
          exact (min_le_right _ _).trans (by gcongr; exact div_le_self (by positivity) hf)
      _ = 1 * wb * (n ^ (2 * i) * A ^ u * (n ^ u / Q ^ (s * (i + u))) / (A - d - 1).descFactorial (2 * i + u)) := by
          ring
      _ ≤ _ := by
          unfold farR
          gcongr
          refine le_add_of_le_of_nonneg (le_trans ?_ c) (by positivity)
          gcongr
  · obtain ⟨a, ha⟩ : ∃ a, A = d + 1 + a + u := ⟨A - d - 1 - u, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, 2 * i = a + g := ⟨2 * i - a, by omega⟩
    have hN : A - d - 1 = a + u := by omega
    have l1 : LL Q n d A i u ≤ Q / (Q - 1) * Q ^ g * (n.choose (d + 1) / A.choose (d + 1) *
        (n ^ a * A ^ u / (A - d - 1).descFactorial (a + u))) := by
      refine (LL_le_Lj (j := a + 1) (by omega) (by omega) (by omega)).trans ?_
      rw [Lj, show 2 * i + 2 - (a + 1) = g + 1 by omega, show d + (a + 1) = d + 1 + a by omega]
      refine mul_le_mul ?_ (star_le ha.ge) (by positivity) (by positivity)
      rw [div_mul_eq_mul_div, pow_succ']
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have k : (Q : ℝ) ^ g * A ^ u / Q ^ (s * (i + u)) ≤ Q ^ ((2 - s) * r) / Q ^ (a + u) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : Q ^ g * A ^ u * Q ^ (a + u) ≤ Q ^ ((2 - s) * r) * Q ^ (s * (i + u)) :=
        calc _ ≤ Q ^ g * Q ^ u * Q ^ (a + u) := by gcongr
          _ ≤ _ := by
            rw [← pow_add, ← pow_add, ← pow_add]
            refine Nat.pow_le_pow_right (by omega) ?_
            interval_cases s <;> omega
      exact_mod_cast this
    calc Lw Q n d s A cap (i, u) ≤ _ := mul_le_mul l1 hwt (le_min hc (wt_nn _ _)) (by positivity)
      _ = n.choose (d + 1) / A.choose (d + 1) * (Q / (Q - 1) * wb * (Q ^ g * A ^ u / Q ^ (s * (i + u)) *
          (n ^ (a + u) / (A - d - 1).descFactorial (a + u)))) := by ring
      _ ≤ _ := by
          unfold farR
          rw [if_pos (by omega)]
          gcongr
          refine le_add_of_nonneg_of_le (by positivity) ?_
          rw [hN, show ∀ a b c e : ℝ, a * b / (c * e) = a / c * (b / e) from fun a b c e => by ring]
          gcongr

noncomputable def tailR (Q n d s A r h : ℕ) (wb : ℝ) (m : ℕ) : ℝ :=
  if 2 * r < m then 0 else ((r + 1) ^ 2 : ℕ) * farR Q n d s A r h wb m

noncomputable def headR (Q n d s A : ℕ) (capb wb : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, ∑ u ∈ range (m - 2 * i), cellR Q n d s A capb wb i u

section
variable (hQ : 2 ≤ Q) (hc : 0 ≤ cap) (h2 : w0 Q n s ≤ wb) (hs : s ≤ 2) (hA : d + 1 + r ≤ A) (h0 : 0 < h)
    (hh : h * h ≤ Q ^ s) (hh' : A * h ≤ Q ^ s) (hAQ : A ≤ Q)
include hQ hc h2 hs hA h0 hh hh' hAQ

lemma tail_le (m : ℕ) : ∑ t ∈ types r with m ≤ 2 * t.1 + t.2, Lw Q n d s A cap t ≤
    n.choose (d + 1) / A.choose (d + 1) * tailR Q n d s A r h wb m := by
  unfold tailR
  split_ifs with hm
  · rw [sum_eq_zero, mul_zero]
    intro t ht
    simp only [types, mem_filter] at ht
    omega
  · refine (sum_le_card_nsmul _ _ _ fun t ht => far_le hQ hc h2 hs hA h0 hh hh' hAQ
      (mem_filter.1 (mem_filter.1 ht).1).2 (mem_filter.1 ht).2).trans ?_
    have p : 0 ≤ (n.choose (d + 1) : ℝ) / A.choose (d + 1) * farR Q n d s A r h wb m :=
      (Lw_nn hQ hc _).trans (far_le hQ hc h2 hs hA h0 hh hh' hAQ (i := r) (u := 0) (by omega) (by omega))
    rw [nsmul_eq_mul, mul_left_comm _ ((r + 1) ^ 2 : ℕ).cast]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) p
    exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (by simp [sq]))

lemma total_le (h1 : cap ≤ capb) {m : ℕ} (hm : d + m ≤ A) : ∑ t ∈ types r, Lw Q n d s A cap t ≤
    n.choose (d + 1) / A.choose (d + 1) * (headR Q n d s A capb wb m + tailR Q n d s A r h wb m) := by
  rw [← sum_filter_not_add_sum_filter _ fun t => m ≤ 2 * t.1 + t.2, mul_add]
  refine add_le_add ?_ (tail_le hQ hc h2 hs hA h0 hh hh' hAQ m)
  rw [headR, sum_sigma', mul_sum]
  calc _ ≤ ∑ t ∈ ((range m).sigma fun i => range (m - 2 * i)).image fun t => (t.1, t.2), Lw Q n d s A cap t := by
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => Lw_nn hQ hc t
        have := (mem_filter.1 ht).2
        exact mem_image.2 ⟨⟨t.1, t.2⟩, by simp only [mem_sigma, mem_range]; omega, rfl⟩
    _ ≤ _ := by
        refine (sum_image_le_of_nonneg fun t _ => Lw_nn hQ hc t).trans (sum_le_sum fun t ht => ?_)
        simp only [mem_sigma, mem_range] at ht
        exact head_le hQ hc h1 h2 (by omega)
end

lemma pair_le {f : ℕ × ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) {col : ℕ → ℝ} (hc : Monotone col) (h0 : 0 ≤ col 0)
    {m : ℕ} {Λ τ c₁ c₂ : ℝ} (h1 : ∑ t ∈ types r, f t ≤ Λ) (h2 : ∑ t ∈ types r with m ≤ 2 * t.1 + t.2, f t ≤ τ)
    (h3 : col (d + m - 1) ≤ c₁) (h4 : col (d + 2 * r) ≤ c₂) (ε : ℝ) :
    ∑ t ∈ types r, ∑ t' ∈ types r, f t * f t' / ε ^ 2 * col (d + t.1 + t'.1) ≤
      (Λ * Λ * c₁ + 2 * Λ * τ * c₂) / ε ^ 2 := by
  set g := fun t : ℕ × ℕ => if m ≤ 2 * t.1 + t.2 then f t else 0 with hg
  have c1 : 0 ≤ c₁ := (h0.trans (hc (Nat.zero_le _))).trans h3
  have c2 : 0 ≤ c₂ := (h0.trans (hc (Nat.zero_le _))).trans h4
  rw [sum_filter] at h2
  have s1 : 0 ≤ ∑ t ∈ types r, f t := sum_nonneg fun t _ => hf t
  have g0 : ∀ t, 0 ≤ g t := fun t => by simp only [hg]; split_ifs; exacts [hf t, le_rfl]
  have s2 : 0 ≤ ∑ t ∈ types r, g t := sum_nonneg fun t _ => g0 t
  calc _ ≤ ∑ t ∈ types r, ∑ t' ∈ types r, (f t * f t' * c₁ + (g t * f t' + f t * g t') * c₂) / ε ^ 2 := by
        refine sum_le_sum fun t ht => sum_le_sum fun t' ht' => ?_
        have a := (mem_filter.1 ht).2
        have a' := (mem_filter.1 ht').2
        have p := mul_nonneg (hf t) (hf t')
        have q1 := mul_nonneg (g0 t) (hf t')
        have q2 := mul_nonneg (hf t) (g0 t')
        have b2 : col (d + t.1 + t'.1) ≤ c₂ := (hc (by omega)).trans h4
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        by_cases b : m ≤ 2 * t.1 + t.2
        · have : g t = f t := if_pos b
          rw [this] at *
          nlinarith [mul_nonneg p c1, mul_nonneg q2 c2, mul_le_mul_of_nonneg_left b2 p]
        by_cases b' : m ≤ 2 * t'.1 + t'.2
        · have : g t' = f t' := if_pos b'
          rw [this] at *
          nlinarith [mul_nonneg p c1, mul_nonneg q1 c2, mul_le_mul_of_nonneg_left b2 p]
        · have b1 : col (d + t.1 + t'.1) ≤ c₁ := (hc (by omega)).trans h3
          nlinarith [mul_nonneg q1 c2, mul_nonneg q2 c2, mul_le_mul_of_nonneg_left b1 p]
    _ = ((∑ t ∈ types r, f t) * (∑ t ∈ types r, f t) * c₁ + 2 * (∑ t ∈ types r, f t) * (∑ t ∈ types r, g t) * c₂) / ε ^ 2 := by
        simp only [← sum_div, sum_add_distrib, ← sum_mul, ← mul_sum]
        ring
    _ ≤ _ := by have := s1.trans h1; gcongr

lemma split_le {t : ℕ → ℝ} (hA : d + 2 ≤ A) {a b : ℝ} (h1 : t (min r (A - d - 2)) ≤ a)
    (h2 : ∀ ν < min r (A - d - 2), t ν ≤ b) : ∑ ν ∈ costs d A r, t ν ≤ a + (min r (A - d - 2) : ℕ) * b := by
  have : costs d A r = range (min r (A - d - 2) + 1) := by
    ext ν; simp only [costs, mem_filter, mem_range]; omega
  rw [this, sum_range_succ, add_comm]
  refine add_le_add h1 ((sum_le_card_nsmul _ _ b fun ν h => h2 ν (mem_range.1 h)).trans ?_)
  simp

lemma w0_le (h : n < Q ^ s) : w0 Q n s ≤ (Q ^ s : ℕ) / (Q ^ s - n : ℕ) := by
  have h' : (n : ℝ) < Q ^ s := by exact_mod_cast h
  have p : (0 : ℝ) < Q ^ s := lt_of_le_of_lt (by positivity) h'
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) ((div_lt_one p).2 h')).trans_eq ?_
  rw [Nat.cast_sub h.le]
  push_cast
  field_simp
end ProjQuotientTest
