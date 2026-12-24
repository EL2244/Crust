import Shared.ProofSystems.RandomCNF.OneClause
import Shared.ProofSystems.Expansion.Basic
/-!
# Random CNFs expand

Some `s` of the `m` clauses lie within `v` variables with probability at most `(m choose s) (n choose v) (v/n)^(ks)`. Summing
this over `s` gives `prob_not_expands_le`. With `O(n)` clauses, it follows that sets of up to `Ω(n)` clauses expand by any
factor below `k - 1`, and have boundary expansion by any factor below `k - 2` (Chvátal and Szemerédi).
-/
namespace ProofSystems.RandomCNF
open Finset Filter Topology
variable {n k m : ℕ}

/-- The union bound over the positions of the `s` clauses and the set of `v` variables. -/
theorem prob_crowded_le (hk : k ≤ n) (s : ℕ) {v : ℕ} (hv : v ≤ n) :
    prob n k m (fun Φ => ∃ R : CNF (Fin n), R.Sublist Φ ∧ R.length = s ∧ R.vars.card ≤ v) ≤
      m.choose s * (n.choose v * (v / n : ℝ) ^ (k * s)) := by
  refine (prob_le_sum ((univ : Finset (Fin m)).powersetCard s ×ˢ (univ : Finset (Fin n)).powersetCard v)
    (fun p Φ => ∀ j ∈ p.1, ∀ l ∈ Φ.getD j [], l.1 ∈ p.2) ?_).trans
    ((sum_le_card_nsmul _ _ ((v / n : ℝ) ^ (k * s)) fun p hp => ?_).trans (by simp [mul_assoc]))
  · rintro ω ⟨R, hR, rfl, few⟩
    obtain ⟨T, hT, cardT⟩ := exists_superset_card_eq few (by simpa using hv)
    rw [Sample.toCNF, List.ofFn_eq_map] at hR
    obtain ⟨J, hJ, rfl⟩ := List.sublist_map_iff.1 hR
    have cardJ := List.toFinset_card_of_nodup (hJ.nodup (List.nodup_finRange m))
    refine ⟨(J.toFinset, T), by simp [cardJ, cardT], fun j hj l hl => hT (CNF.mem_vars.2 ?_)⟩
    rw [Sample.getD_toCNF] at hl
    exact ⟨_, List.mem_map_of_mem (List.mem_toFinset.1 hj), Clause.mem_vars.2 ⟨l.2, hl⟩⟩
  · obtain ⟨rfl, rfl⟩ : p.1.card = s ∧ p.2.card = v := by simpa using hp
    rw [prob_forall_mem_finset hk p.1 fun C => ∀ l ∈ C, l.1 ∈ p.2, pow_mul]
    exact pow_le_pow_left₀ clauseProb_nonneg (clauseProb_within_le hk p.2) _

private theorem choose_mul_pow_le_exp (n v : ℕ) : n.choose v * (v / n : ℝ) ^ v ≤ Real.exp v :=
  calc n.choose v * (v / n : ℝ) ^ v ≤ (n : ℝ) ^ v / v.factorial * (v / n : ℝ) ^ v :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div v n) (by positivity)
    _ = (v * (n / n) : ℝ) ^ v / v.factorial := by ring
    _ ≤ (v * 1 : ℝ) ^ v / v.factorial := by gcongr; exact div_self_le_one _
    _ ≤ Real.exp v := by rw [mul_one]; exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg v) v

private theorem choose_le_exp_mul_pow (m : ℕ) {s : ℕ} (hs : 0 < s) : m.choose s ≤ Real.exp s * (m / s : ℝ) ^ s :=
  calc (m.choose s : ℝ) ≤ (m : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s m
    _ = (s : ℝ) ^ s / s.factorial * (m / s : ℝ) ^ s := by
        rw [div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hs.ne')]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg s) s) (by positivity)

/-- The probability that some `s` clauses contain at most `c s` variables. -/
theorem prob_few_vars_le (hk : k ≤ n) {s : ℕ} {c : ℝ} (hs : 0 < s) (hc : 0 < c) (hck : c ≤ k) (fits : c * s ≤ n) :
    prob n k m (fun Φ => ∃ R : CNF (Fin n), R.Sublist Φ ∧ R.length = s ∧ R.vars.card ≤ c * s) ≤
      (Real.exp (1 + c) * (m / s) * (c * s / n) ^ (k - c)) ^ s := by
  have s_pos : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have n_pos : (0 : ℝ) < n := (mul_pos hc s_pos).trans_le fits
  obtain ⟨v, hv⟩ : ∃ v, v = ⌊c * s⌋₊ := ⟨_, rfl⟩
  have v_le : (v : ℝ) ≤ c * s := hv ▸ Nat.floor_le (by positivity)
  have v_le_ks : v ≤ k * s := by exact_mod_cast v_le.trans (mul_le_mul_of_nonneg_right hck s_pos.le)
  have sets : n.choose v * (v / n : ℝ) ^ (k * s) ≤ Real.exp (c * s) * ((c * s / n) ^ (k - c)) ^ s :=
    calc _ = n.choose v * (v / n : ℝ) ^ v * (v / n : ℝ) ^ (k * s - v) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' v_le_ks]
      _ ≤ Real.exp (c * s) * (c * s / n) ^ (k * s - v) :=
          mul_le_mul ((choose_mul_pow_le_exp n v).trans (Real.exp_le_exp.2 v_le)) (by gcongr) (by positivity)
            (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_sub v_le_ks]
          exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one n_pos).2 fits) (by push_cast; linarith)
  calc _ ≤ prob n k m fun Φ => ∃ R : CNF (Fin n), R.Sublist Φ ∧ R.length = s ∧ R.vars.card ≤ v :=
        prob_mono fun _ ⟨R, hR, len, few⟩ => ⟨R, hR, len, hv ▸ Nat.le_floor few⟩
    _ ≤ m.choose s * (n.choose v * (v / n : ℝ) ^ (k * s)) := prob_crowded_le hk s (by exact_mod_cast v_le.trans fits)
    _ ≤ Real.exp s * (m / s : ℝ) ^ s * (Real.exp (c * s) * ((c * s / n) ^ (k - c)) ^ s) :=
        mul_le_mul (choose_le_exp_mul_pow m hs) sets (by positivity) (by positivity)
    _ = _ := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show (s : ℝ) * (1 + c) = s + c * s by ring, Real.exp_add]; ring

private theorem sum_mul_half_pow (N : ℕ) : ∑ s ∈ range N, (s + 1 : ℝ) * (1 / 2) ^ (s + 1) = 2 - (N + 2) * (1 / 2) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **Expansion of a random CNF.** Let `c + 1 + δ ≤ k`. If the bound of `prob_few_vars_le` has base at most `1/2` for sets of
`r` clauses, then all sets of at most `r` clauses expand by the factor `c`, except with probability `2 / r^δ`. -/
theorem prob_not_expands_le (hk : k ≤ n) {r c δ : ℝ} (hr : 0 < r) (hc : 0 < c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (slack : c + 1 + δ ≤ k) (fits : c * r ≤ n) (sparse : Real.exp (1 + c) * (m / r) * (c * r / n) ^ (k - c) ≤ 1 / 2) :
    prob n k m (fun Φ => ¬Φ.Expands r c) ≤ 2 / r ^ δ := by
  have n_pos : (0 : ℝ) < n := (mul_pos hc hr).trans_le fits
  have one_size (s : ℕ) (hs : 0 < s) (hsr : (s : ℝ) ≤ r) :
      prob n k m (fun Φ => ∃ R : CNF (Fin n), R.Sublist Φ ∧ R.length = s ∧ R.vars.card ≤ c * s) ≤
        s * (1 / 2) ^ s / r ^ δ := by
    have s_pos : (0 : ℝ) < s := Nat.cast_pos.2 hs
    have ratio : s / r ≤ 1 := (div_le_one hr).2 hsr
    have base : Real.exp (1 + c) * (m / s) * (c * s / n) ^ (k - c) ≤ 1 / 2 * (s / r) ^ δ :=
      calc _ = Real.exp (1 + c) * (m / r) * (c * r / n) ^ (k - c) * (s / r) ^ (k - c - 1) := by
            rw [show c * s / n = c * r / n * (s / r) by field_simp, Real.mul_rpow (by positivity) (by positivity),
              Real.rpow_sub (div_pos s_pos hr) (k - c) 1, Real.rpow_one]
            field_simp
        _ ≤ _ := mul_le_mul sparse (Real.rpow_le_rpow_of_exponent_ge (by positivity) ratio (by linarith))
            (by positivity) (by positivity)
    calc _ ≤ (1 / 2 * (s / r) ^ δ) ^ s :=
          (prob_few_vars_le hk hs hc (by linarith) ((mul_le_mul_of_nonneg_left hsr hc.le).trans fits)).trans
            (pow_le_pow_left₀ (by positivity) base s)
      _ ≤ (1 / 2) ^ s * (s / r) ^ δ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_of_le_one (by positivity) (Real.rpow_le_one (by positivity) ratio hδ) hs.ne') (by positivity)
      _ ≤ (1 / 2) ^ s * (s / r ^ δ) := by
          rw [Real.div_rpow s_pos.le hr.le]
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hs) hδ1
      _ = _ := by ring
  calc _ ≤ ∑ s ∈ range ⌊r⌋₊,
        prob n k m fun Φ => ∃ R : CNF (Fin n), R.Sublist Φ ∧ R.length = s + 1 ∧ R.vars.card ≤ c * (s + 1 : ℕ) := by
        refine prob_le_sum _ _ fun ω h => ?_
        simp only [CNF.Expands, not_forall, not_le] at h
        obtain ⟨R, hR, small, few⟩ := h
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_one_of_ne_zero (n := R.length) fun h => by
          rw [h, Nat.cast_zero, mul_zero] at few; exact (Nat.cast_nonneg _).not_gt few
        rw [hs] at small few
        exact ⟨s, mem_range.2 (Nat.le_floor small), R, hR, hs, few.le⟩
    _ ≤ ∑ s ∈ range ⌊r⌋₊, (s + 1 : ℝ) * (1 / 2) ^ (s + 1) / r ^ δ := sum_le_sum fun s hs =>
        (one_size (s + 1) s.succ_pos ((Nat.le_floor_iff hr.le).1 (mem_range.1 hs))).trans (by rw [Nat.cast_succ])
    _ ≤ _ := by
        rw [← sum_div, sum_mul_half_pow]
        exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

/-- The limit form of `prob_not_expands_le`, in which everything but `δ` may depend on `n`. -/
theorem tendsto_expands {k m : ℕ → ℕ} {r c : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hr : Tendsto r atTop atTop)
    (h : ∀ᶠ n in atTop, k n ≤ n ∧ 0 < c n ∧ c n + 1 + δ ≤ k n ∧ c n * r n ≤ n ∧
      Real.exp (1 + c n) * (m n / r n) * (c n * r n / n) ^ (k n - c n) ≤ 1 / 2) :
    Tendsto (fun n => prob n (k n) (m n) fun Φ => Φ.Expands (r n) (c n)) atTop (𝓝 1) := by
  have pos : 0 < min δ 1 := lt_min hδ one_pos
  have grows : Tendsto (fun n => r n ^ min δ 1) atTop atTop := (tendsto_rpow_atTop pos).comp hr
  refine tendsto_one_of_prob_not_le ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop grows)
    ((h.and (hr.eventually_gt_atTop 0)).mono ?_)
  rintro n ⟨⟨hk, hc, slack, fits, sparse⟩, r_pos⟩
  exact ⟨hk, prob_not_expands_le hk r_pos hc pos.le (min_le_right _ _) (by linarith [min_le_left δ 1]) fits sparse⟩

/-- **Constant density.** For `c < k - 1`, a random `k`-CNF with at most `Δ n` clauses expands by the factor `c` on all sets
of at most `α n` clauses, with probability `1 - o(1)`. -/
theorem exists_tendsto_expands {c Δ : ℝ} (hc : 0 < c) (hck : c < k - 1) (hΔ : 0 < Δ) :
    ∃ α : ℝ, 0 < α ∧ ∀ m : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, m n ≤ Δ * n) →
      Tendsto (fun n => prob n k (m n) fun Φ => Φ.Expands (α * n) c) atTop (𝓝 1) := by
  have hδ : 0 < k - c - 1 := by linarith
  -- `x = c α` is the largest fraction of the variables that a set of clauses is asked to contain.
  obtain ⟨x, x_pos, x_le, x_small⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ x ^ (k - c - 1) ≤ 1 / 2 / (Real.exp (1 + c) * Δ * c) :=
    ⟨min 1 ((1 / 2 / (Real.exp (1 + c) * Δ * c)) ^ (k - c - 1)⁻¹), by positivity, min_le_left _ _,
      (Real.rpow_le_rpow (by positivity) (min_le_right _ _) hδ.le).trans (Real.rpow_inv_rpow (by positivity) hδ.ne').le⟩
  refine ⟨x / c, by positivity, fun m hm => tendsto_expands (k := fun _ => k) (c := fun _ => c) hδ
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)) ((hm.and (eventually_gt_atTop k)).mono ?_)⟩
  rintro n ⟨hm, hn⟩
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [show c * (x / c * n) = x * n by field_simp, mul_div_cancel_right₀ x n_pos.ne']
  refine ⟨hn.le, hc, by linarith, mul_le_of_le_one_left n_pos.le x_le, ?_⟩
  calc _ ≤ Real.exp (1 + c) * (Δ * n / (x / c * n)) * x ^ (k - c) := by gcongr
    _ = Real.exp (1 + c) * Δ * c * x ^ (k - c - 1) := by rw [Real.rpow_sub x_pos (k - c) 1, Real.rpow_one]; field_simp
    _ ≤ 1 / 2 := (le_div_iff₀' (by positivity)).1 x_small

/-- **Boundary expansion at constant density**, by any factor `c < k - 2`. -/
theorem exists_tendsto_boundaryExpands {c Δ : ℝ} (hc : 0 ≤ c) (hck : c < k - 2) (hΔ : 0 < Δ) :
    ∃ α : ℝ, 0 < α ∧ ∀ m : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, m n ≤ Δ * n) →
      Tendsto (fun n => prob n k (m n) fun Φ => Φ.BoundaryExpands (α * n) c) atTop (𝓝 1) := by
  obtain ⟨α, hα, h⟩ := exists_tendsto_expands (k := k) (c := (k + c) / 2) (by linarith) (by linarith) hΔ
  exact ⟨α, hα, fun m hm => tendsto_one_mono (k := fun _ => k) (h m hm)
    (.of_forall fun n ω expands => (expands.boundaryExpands ω.widthAtMost).mono le_rfl (by linarith))⟩

end ProofSystems.RandomCNF
