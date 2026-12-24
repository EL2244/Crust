import RandomFrege.Definitions
import Shared.ProofSystems.RandomCNF.Law
import Shared.ProofSystems.RandomCNF.Unsatisfiable
import Shared.ProofSystems.Expansion.Basic
import Shared.Probability.RandomSubsets
import Shared.Probability.Concentration.Chernoff
import Shared.LinearAlgebra.Logb
/-!
# Random formulas satisfy the hypotheses (Section 8.2)

(Overlap) holds by a union bound over pairs of clauses, and (Degree) by the Chernoff bound.
-/
namespace RandomFrege
open Finset Filter Topology Real ProofSystems ProofSystems.RandomCNF

section
variable {n k m : ℕ}

/-! ## One random clause -/

/-- The variables of a drawn clause. -/
def drawnVars (c : ProperClause n k) : Finset (Fin n) := univ.image fun i => (c.1 i).1

/-- A drawn clause, with its variables read as natural numbers. -/
def drawnClause (c : ProperClause n k) : Clause ℕ := (List.ofFn c.1).map fun l => (l.1.val, l.2)

theorem card_drawnVars (c : ProperClause n k) : #(drawnVars c) = k := (card_image_of_injective _ c.2).trans (by simp)

theorem vars_drawnClause (c : ProperClause n k) : (drawnClause c).vars = (drawnVars c).image Fin.val := by
  ext
  simp [drawnClause, drawnVars, Clause.vars]

theorem mem_overNat {ω : Sample n k m} {C : Clause ℕ} : C ∈ overNat ω.toCNF ↔ ∃ j, drawnClause (ω j) = C := by
  simp [overNat, Sample.toCNF, drawnClause]

theorem width_sample (ω : Sample n k m) : Width (overNat ω.toCNF) k := fun C hC => by
  obtain ⟨j, rfl⟩ := mem_overNat.1 hC
  exact ⟨by simp [drawnClause], by rw [vars_drawnClause, card_image_of_injective _ Fin.val_injective, card_drawnVars]⟩

theorem card_vars_overNat (Φ : CNF (Fin n)) : #(overNat Φ).vars ≤ n := by
  refine (card_le_card fun v hv => ?_).trans (card_range n).le
  simp only [CNF.mem_vars, Clause.mem_vars, overNat, List.mem_map] at hv
  obtain ⟨_, ⟨C, -, rfl⟩, b, mem⟩ := hv
  obtain ⟨l, -, ⟨⟩⟩ := List.mem_map.1 mem
  exact mem_range.2 l.1.2

/-- The variables of a random clause are a uniform set of size `k`, so they are unlikely to contain a given set. -/
theorem pr_contains_le [Nonempty (ProperClause n k)] (T : Finset (Fin n)) :
    ((unif (ProperClause n k)).pr fun c => T ⊆ drawnVars c) ≤ (k / n) ^ #T := by
  have mem (c : ProperClause n k) : drawnVars c ∈ powersetCard k univ :=
    mem_powersetCard.2 ⟨subset_univ _, card_drawnVars c⟩
  have some : (powersetCard k (univ : Finset (Fin n))).Nonempty := ⟨_, mem (Classical.arbitrary _)⟩
  have mass (S : Finset (Fin n)) (hS : S ∈ powersetCard k univ) :
      (law (drawnVars (k := k))).mass S = (k.descFactorial k / n.descFactorial k : ℝ) := by
    have size := (mem_powersetCard.1 hS).2
    have within := clauseProb_eq (k := k) (fun _ => univ) 2 S (fun _ _ => rfl) (A := fun C => ∀ l ∈ C, l.1 ∈ S)
      fun c => by simp [-Prod.forall]
    rw [clauseProb_eq_pr_unif, size] at within
    refine ((Law.pr_congr _ fun c => ?_).trans within).trans (by simp)
    refine Iff.trans (b := drawnVars c ⊆ S) ⟨Eq.subset,
      fun sub => eq_of_subset_of_card_le sub (by rw [size, card_drawnVars])⟩ ?_
    simp [-Prod.forall, drawnVars, subset_iff]
  have uniform : law (drawnVars (k := k)) = unifOn _ some := Law.eq_unifOn_of_mass_eq some
    (fun S hS => let ⟨c, eq⟩ := mem_support_law.1 hS; eq ▸ mem c) fun S hS S' hS' => (mass S hS).trans (mass S' hS').symm
  simpa [← uniform, pr_law] using pr_powersetCard_superset_le some (subset_univ T)

/-! ## The two estimates -/

theorem prob_not_overlap_le (hk : k ≤ n) (q : ℕ) :
    prob n k m (fun Φ => ¬ Overlap (overNat Φ) q) ≤ m * (m * (k ^ 2 / n : ℝ) ^ (q + 1)) := by
  have := nonempty_properClause hk
  have one (c : ProperClause n k) :
      ((unif (ProperClause n k)).pr fun c' => q < #(drawnVars c ∩ drawnVars c')) ≤ (k ^ 2 / n : ℝ) ^ (q + 1) :=
    calc _ ≤ (unif (ProperClause n k)).pr fun c' => ∃ T ∈ powersetCard (q + 1) (drawnVars c), T ⊆ drawnVars c' :=
          Law.pr_mono _ fun c' large =>
            let ⟨T, sub, size⟩ := exists_subset_card_eq large
            ⟨T, mem_powersetCard.2 ⟨sub.trans inter_subset_left, size⟩, sub.trans inter_subset_right⟩
      _ ≤ #(powersetCard (q + 1) (drawnVars c)) * (k / n : ℝ) ^ (q + 1) :=
          Law.pr_exists_mem_le_card_mul _ _ fun T hT => (mem_powersetCard.1 hT).2 ▸ pr_contains_le T
      _ ≤ k ^ (q + 1) * (k / n : ℝ) ^ (q + 1) := by
          rw [card_powersetCard, card_drawnVars]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow ..) (by positivity)
      _ = _ := by rw [← mul_pow, ← mul_div_assoc, sq]
  have pair (i j : Fin m) : ((unif (Sample n k m)).pr fun ω => i ≠ j ∧ q < #(drawnVars (ω i) ∩ drawnVars (ω j))) ≤
      (k ^ 2 / n : ℝ) ^ (q + 1) := by
    rw [unif_pi, Law.pr_pi_update _ j]
    exact Law.ex_le_const _ fun ω => (Law.pr_mono _ fun c ⟨ne, large⟩ => by simpa [ne] using large).trans (one (ω i))
  have union := Law.pr_exists_le_card_mul_const _ fun i => Law.pr_exists_le_card_mul_const _ (pair i)
  rw [Fintype.card_fin] at union
  refine (prob_eq_pr_unif _).trans_le ((Law.pr_mono _ fun ω fails => ?_).trans union)
  simp only [Overlap, mem_overNat, not_forall, not_le] at fails
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, ne, large⟩ := fails
  rw [vars_drawnClause, vars_drawnClause, ← image_inter _ _ Fin.val_injective] at large
  exact ⟨i, j, fun eq => ne (eq ▸ rfl), large.trans_le card_image_le⟩

theorem prob_not_degree_le (hk : k ≤ n) {Δ : ℝ} (large : 6 * (m * (k / n : ℝ)) ≤ Δ) :
    prob n k m (fun Φ => ¬ Degree (overNat Φ) Δ) ≤ n * 2 ^ (-Δ) := by
  have := nonempty_properClause hk
  have nonneg : 0 ≤ Δ := le_trans (by positivity) large
  have one (v : Fin n) : ((unif (Sample n k m)).pr fun ω => Δ ≤ #{j | v ∈ drawnVars (ω j)}) ≤ 2 ^ (-Δ) := by
    rw [unif_fun]
    refine (Law.subPoisson_count_iid _ univ (v ∈ drawnVars ·)).six_times (le_trans ?_ large) nonneg
    rw [card_univ, Fintype.card_fin]
    gcongr
    simpa using pr_contains_le (k := k) {v}
  have union := Law.pr_exists_le_card_mul_const _ one
  rw [Fintype.card_fin] at union
  refine (prob_eq_pr_unif _).trans_le ((Law.pr_mono _ fun ω fails => ?_).trans union)
  simp only [Degree, not_forall, not_le] at fails
  obtain ⟨v, many⟩ := fails
  obtain ⟨C, hC⟩ := card_pos.1 (Nat.cast_pos.1 (nonneg.trans_lt many))
  simp only [mem_filter, List.mem_toFinset, mem_overNat] at hC
  obtain ⟨⟨i, rfl⟩, hv⟩ := hC
  obtain ⟨v, -, rfl⟩ := mem_image.1 (vars_drawnClause _ ▸ hv)
  refine ⟨v, many.le.trans (Nat.cast_le.2 ((card_le_card fun C hC => ?_).trans
    (card_image_le (f := fun j => drawnClause (ω j)))))⟩
  simp only [mem_filter, List.mem_toFinset, mem_overNat] at hC
  obtain ⟨⟨j, rfl⟩, hv⟩ := hC
  exact mem_image.2 ⟨j, by simpa [vars_drawnClause, Fin.val_inj] using hv, rfl⟩

end

/-! ## As `n` grows -/

theorem eventually_le_log (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ logb 2 n :=
  ((tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop x)

theorem eventually_polylog_le (j : ℕ) : ∀ᶠ n : ℕ in atTop, logb 2 n ^ j ≤ n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((isLittleO_pow_logb_id_atTop (b := 2) (n := j)).bound one_pos)]
    with n small
  exact (le_abs_self _).trans (by simpa using small)

variable {k m : ℕ → ℕ} {c : ℕ} (hk : (fun n => (k n : ℝ)) =O[atTop] fun n => logb 2 n)
include hk

theorem width_le_log_sq : ∀ᶠ n in atTop, k n ≤ logb 2 n ^ 2 := by
  obtain ⟨C, bound⟩ := hk.bound
  filter_upwards [bound, eventually_le_log C, eventually_le_log 0] with n bound large nonneg
  rw [norm_of_nonneg nonneg, norm_of_nonneg (Nat.cast_nonneg _)] at bound
  exact bound.trans (sq (logb 2 n) ▸ mul_le_mul_of_nonneg_right large nonneg)

theorem width_le : ∀ᶠ n in atTop, k n ≤ n := by
  filter_upwards [width_le_log_sq hk, eventually_polylog_le 2] with n h h' using Nat.cast_le.1 (h.trans h')

variable (hm : ∀ᶠ n in atTop, (m n : ℝ) ≤ 2 ^ k n * n * logb 2 n ^ c)
include hm

/-- With probability `1 - o(1)`, (Overlap) holds for a constant `q`. -/
theorem overlap_likely : ∃ q, Tendsto (fun n => prob n (k n) (m n) fun Φ => Overlap (overNat Φ) q) atTop (𝓝 1) := by
  obtain ⟨C, bound⟩ := hk.bound
  obtain ⟨e, he⟩ := exists_nat_ge C
  refine ⟨4 * e + 9, tendsto_one_of_prob_not_le (tendsto_const_div_atTop_nhds_zero_nat 1) ?_⟩
  filter_upwards [bound, hm, width_le hk, width_le_log_sq hk, eventually_polylog_le c, eventually_polylog_le 8,
    eventually_le_log 0, eventually_gt_atTop 0] with n bound hm fits narrow polylog log8 nonneg pos
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  rw [norm_of_nonneg nonneg, norm_of_nonneg (Nat.cast_nonneg _)] at bound
  have patterns : (2 : ℝ) ^ k n ≤ n ^ e :=
    (le_logb_iff_pow_le one_lt_two (by positivity)).1 (logb_pow .. ▸ bound.trans (mul_le_mul_of_nonneg_right he nonneg))
  have clauses : (m n : ℝ) ≤ n ^ e * n * n := hm.trans (by gcongr)
  have fourth : (k n : ℝ) ^ 4 ≤ n := (pow_le_pow_left₀ (Nat.cast_nonneg _) narrow 4).trans ((pow_mul ..).ge.trans log8)
  refine ⟨fits, (prob_not_overlap_le fits _).trans ?_⟩
  calc _ = (m n : ℝ) ^ 2 * (k n ^ 4 / n ^ 2 : ℝ) ^ (2 * e + 5) := by
        rw [show 4 * e + 9 + 1 = 2 * (2 * e + 5) by ring, pow_mul, div_pow _ _ 2, ← pow_mul, ← mul_assoc, ← sq]
    _ ≤ (n ^ e * n * n : ℝ) ^ 2 * (n / n ^ 2 : ℝ) ^ (2 * e + 5) := by gcongr
    _ = _ := by rw [div_pow]; field_simp; ring

/-- With probability `1 - o(1)`, (Degree) holds. -/
theorem degree_likely :
    Tendsto (fun n => prob n (k n) (m n) fun Φ => Degree (overNat Φ) (2 ^ k n * logb 2 n ^ (c + 3))) atTop (𝓝 1) := by
  refine tendsto_one_of_prob_not_le (tendsto_const_div_atTop_nhds_zero_nat 1) ?_
  filter_upwards [hm, width_le hk, width_le_log_sq hk, eventually_le_log 6, eventually_gt_atTop 0]
    with n hm fits narrow large pos
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have nonneg : 0 ≤ logb 2 n := by linarith
  have mean : 6 * (m n * (k n / n : ℝ)) ≤ 2 ^ k n * logb 2 n ^ (c + 3) :=
    calc _ ≤ logb 2 n * (2 ^ k n * n * logb 2 n ^ c * (logb 2 n ^ 2 / n)) := by gcongr
      _ = _ := by field_simp; ring
  have exponent : 2 * logb 2 n ≤ 2 ^ k n * logb 2 n ^ (c + 3) :=
    calc _ ≤ logb 2 n ^ 2 := sq (logb 2 n) ▸ mul_le_mul_of_nonneg_right (by linarith) nonneg
      _ ≤ logb 2 n ^ (c + 3) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  refine ⟨fits, (prob_not_degree_le fits mean).trans ?_⟩
  calc _ ≤ n * (2 : ℝ) ^ (-(2 * logb 2 n)) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg exponent)) pos.le
    _ = _ := by rw [rpow_neg two_pos.le, two_rpow_mul_logb pos, rpow_two]; field_simp

omit hm in
/-- With probability `1 - o(1)`, the CNFs of Theorem 1.1 are unsatisfiable and satisfy the hypotheses of Theorem 1.2. -/
theorem sparse_likely (hm : ∀ᶠ n in atTop, 2 ^ k n * n ≤ m n ∧ (m n : ℝ) ≤ 2 ^ k n * n * logb 2 n ^ c) :
    ∃ q, Tendsto (fun n => prob n (k n) (m n) fun Φ =>
      ¬ Φ.Satisfiable ∧ Overlap (overNat Φ) q ∧ Degree (overNat Φ) (2 ^ k n * logb 2 n ^ (c + 3))) atTop (𝓝 1) :=
  let ⟨q, overlap⟩ := overlap_likely hk (hm.mono fun _ => And.right)
  ⟨q, tendsto_one_and (tendsto_unsatisfiable ((width_le hk).and (hm.mono fun _ => And.left)))
    (tendsto_one_and overlap (degree_likely hk (hm.mono fun _ => And.right)))⟩

end RandomFrege
