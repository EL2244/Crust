import QuantumMerkle.Tree.ListSizes
import Shared.Probability.Entropy.Definitions

/-! # The planted distribution (Lemma 5.2)

The maker of a puzzle chooses the targets to fit her tuple. Given the targets, a table is therefore weighted by its
number of solutions. By Lemma 5.1 this weight is close to `1`, so the table is still nearly uniform and its lists are
rarely long. -/

noncomputable section
namespace QuantumMerkle.Setup
open Finset
variable {ℓ h : ℕ} (S : Setup ℓ)

/-- The planted distribution `μ_s`: the law of the maker's table, given that her target vector is `s`. -/
def planted (s : Targets S.Label h) : Law (S.Table h) :=
  ((unif (S.Table h × S.Tuple h)).cond fun r => S.targetsOf (S.restrict r.1 r.2) = s).map Prod.fst

open Classical in
private theorem ex_targetsOf_eq (s : Targets S.Label h) (φ : S.Table h → ℝ) :
    ((unif (S.Table h × S.Tuple h)).ex fun r => if S.targetsOf (S.restrict r.1 r.2) = s then φ r.1 else 0) =
      2 ^ ℓ / Fintype.card (S.Tuple h) * (unif (S.Table h)).ex fun F => S.density s F * φ F := by
  have tuples : (0 : ℝ) < Fintype.card (S.Tuple h) := by exact_mod_cast Fintype.card_pos
  rw [ex_unif_pair, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun F => ?_
  simp only [← mem_list, ex_unif, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, density]
  field_simp

/-- **Lemma 5.2(a).** The maker's target vector is uniform: its probability does not depend on `s`. -/
theorem pr_targetsOf_eq (le : h ≤ depth ℓ) (s : Targets S.Label h) :
    ((unif (S.Table h × S.Tuple h)).pr fun r => S.targetsOf (S.restrict r.1 r.2) = s) =
      2 ^ ℓ / Fintype.card (S.Tuple h) := by
  simpa only [mul_one, S.ex_density le s, Law.pr] using S.ex_targetsOf_eq s fun _ => 1

/-- **Lemma 5.2(a).** Given the targets, the table has the density `ζ` with respect to the uniform one, as in (5.1). -/
theorem ex_planted (le : h ≤ depth ℓ) (s : Targets S.Label h) (φ : S.Table h → ℝ) :
    (S.planted s).ex φ = (unif (S.Table h)).ex fun F => S.density s F * φ F := by
  classical
  have uniform := S.pr_targetsOf_eq le s
  have pos : (0 : ℝ) < 2 ^ ℓ / Fintype.card (S.Tuple h) := div_pos (by positivity) (by exact_mod_cast Fintype.card_pos)
  rw [planted, Law.ex_map, Law.ex_cond (uniform ▸ pos), uniform, ex_targetsOf_eq, mul_div_cancel_left₀ _ pos.ne']

/-- One planted solution hardly shows among about `m` others. -/
theorem chiSq_planted_le (large : 12 ≤ ℓ) (s : Targets S.Label (depth ℓ)) :
    chiSq (S.planted s) (unif (S.Table (depth ℓ))) ≤ leaves ℓ / 2 ^ ℓ := by
  have ratio (F) : (S.planted s).mass F / (unif (S.Table (depth ℓ))).mass F = S.density s F := by
    rw [div_eq_iff (Law.mem_support.1 (mem_support_unif F)), Law.mass_def, Law.pr_eq, S.ex_planted le_rfl,
      Law.ex_eq_sum_mass]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    exact mul_comm _ _
  simpa only [chiSq, ratio, Law.variance, S.ex_density le_rfl] using S.variance_density_le large le_rfl s

/-- **Lemma 5.2(a)**, in the form that the proof uses. The maker's targets, table and tuple can be drawn in reverse order: first
the targets, together with a rule for choosing a tuple in each table, and then the table from the planted distribution. -/
theorem exists_reverse_sampling : ∃ ν : Law (Targets S.Label (depth ℓ) × (S.Table (depth ℓ) → S.Tuple (depth ℓ))),
    (ν.bind fun v => (S.planted v.1).map fun F => (v.1, F, v.2 F)) =
      law fun r : S.Table (depth ℓ) × S.Tuple (depth ℓ) => (S.targetsOf (S.restrict r.1 r.2), r) := by
  let targets (r : S.Table (depth ℓ) × S.Tuple (depth ℓ)) := S.targetsOf (S.restrict r.1 r.2)
  let given (s) := (unif _).cond (targets · = s)
  -- For every table at once, the rule draws the tuple from its law given the targets and that table.
  let rule (s) := Law.pi fun F => ((given s).cond (·.1 = F)).map Prod.snd
  refine ⟨(law targets).bind fun s => (rule s).map (Prod.mk s), Law.ext' fun φ => ?_⟩
  refine Eq.trans (Law.ex_congr (law targets) fun s => ?_) ((unif _).ex_ex_cond targets fun s r => φ (s, r))
  calc ((rule s).ex fun choice => (S.planted s).ex fun F => φ (s, F, choice F))
    _ = (S.planted s).ex fun F => ((given s).cond (·.1 = F)).ex fun r => φ (s, F, r.2) := by
      rw [Law.ex_comm]
      exact Law.ex_congr _ fun F =>
        Law.ex_pi_apply (fun F => ((given s).cond (·.1 = F)).map Prod.snd) F fun z => φ (s, F, z)
    _ = (given s).ex fun r => φ (s, r) := (given s).ex_ex_cond Prod.fst fun F r => φ (s, F, r.2)

/-- **Lemma 5.2(b).** A list of a puzzle has at most `2 m` elements on average. -/
theorem ex_card_list_le (large : 12 ≤ ℓ) (le : h ≤ depth ℓ) : ((unif (S.Table h × S.Tuple h)).ex fun r =>
    (#(S.list r.1 (S.targetsOf (S.restrict r.1 r.2))) : ℝ)) ≤ 2 * 2 ^ ℓ := by
  rw [← (unif (S.Table h × S.Tuple h)).ex_ex_cond (fun r => S.targetsOf (S.restrict r.1 r.2))
    fun s r => (#(S.list r.1 s) : ℝ)]
  refine Law.ex_le_const _ fun s => ?_
  have spread := S.variance_density_le large le s
  rw [Law.variance_eq, S.ex_density le, one_pow] at spread
  have few : (leaves ℓ : ℝ) / 2 ^ ℓ ≤ 1 := (div_le_one (by positivity)).2 <| by
    exact_mod_cast (Nat.le_self_pow two_ne_zero _).trans (leaves_sq_le large)
  calc (S.planted s).ex fun F => (#(S.list F s) : ℝ)
    _ = ((unif (S.Table h)).ex fun F => S.density s F ^ 2) * 2 ^ ℓ := by
      rw [S.ex_planted le, ← Law.ex_mul_const]
      exact Law.ex_congr _ fun F => by rw [density]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Lemma 5.2(b).** A list of a puzzle has more than `k m` elements with probability at most `2 / m`. -/
theorem pr_long_list_le (large : 12 ≤ ℓ) (le : h ≤ depth ℓ) : ((unif (S.Table h × S.Tuple h)).pr fun r =>
    leaves ℓ * 2 ^ ℓ < #(S.list r.1 (S.targetsOf (S.restrict r.1 r.2)))) ≤ 2 / 2 ^ ℓ := by
  rw [Law.pr_eq, ← (unif (S.Table h × S.Tuple h)).ex_ex_cond (fun r => S.targetsOf (S.restrict r.1 r.2))
    fun s r => if leaves ℓ * 2 ^ ℓ < #(S.list r.1 s) then 1 else 0]
  refine Law.ex_le_const _ fun s => ?_
  have many : (32 : ℝ) ≤ leaves ℓ := by exact_mod_cast le_leaves large
  have pos : (0 : ℝ) < leaves ℓ := by linarith
  have far (F) : S.density s F * (if leaves ℓ * 2 ^ ℓ < #(S.list F s) then 1 else 0) ≤
      2 / leaves ℓ * (S.density s F - 1) ^ 2 := by
    split_ifs with long
    · have : leaves ℓ < S.density s F := (lt_div_iff₀ (by positivity)).2 (by exact_mod_cast long)
      rw [div_mul_eq_mul_div, le_div_iff₀ pos]
      nlinarith
    · rw [mul_zero]
      positivity
  calc (S.planted s).ex fun F => if leaves ℓ * 2 ^ ℓ < #(S.list F s) then 1 else 0
    _ ≤ 2 / leaves ℓ * (unif (S.Table h)).variance (S.density s) := by
      rw [S.ex_planted le, Law.variance, S.ex_density le, ← Law.ex_const_mul]
      exact Law.ex_mono _ far
    _ ≤ 2 / leaves ℓ * (leaves ℓ / 2 ^ ℓ) := mul_le_mul_of_nonneg_left (S.variance_density_le large le s) (by positivity)
    _ = 2 / 2 ^ ℓ := by field_simp

private theorem pr_overflows_le_of_le (large : 12 ≤ ℓ) (le : h ≤ depth ℓ) :
    ((unif (S.Table h × S.Tuple h)).pr fun r => S.Overflows r.1 (S.targetsOf (S.restrict r.1 r.2))) ≤
      2 * (2 ^ h - 1) / 2 ^ ℓ := by
  induction h with
  | zero => simp [targetsOf, Overflows]
  | succ h ih =>
    have half (side) : (law fun r : S.Table (h + 1) × S.Tuple (h + 1) => (S.below side r.1, r.2 ∘ leafOf side)) =
        unif (S.Table h × S.Tuple h) := by
      rw [← unif_prod_unif, ← S.law_below side, ← law_restrict (Ω := S.Label) (e := leafOf side) fun _ _ => by simp]
      exact law_pair (S.below side) fun z : S.Tuple (h + 1) => z ∘ leafOf side
    have lower := Law.pr_exists_le_card_mul_const _ fun side => (pr_unif_comp (half side) _).trans_le (ih (by omega))
    refine ((Law.pr_or_le _ _ _).trans (add_le_add (S.pr_long_list_le large le) lower)).trans_eq ?_
    rw [Fintype.card_bool]
    push_cast
    ring

/-- Summed over the `k - 1` internal nodes: it is rare that some list of a puzzle is too long. -/
theorem pr_overflows_le (large : 12 ≤ ℓ) :
    ((unif (S.Table (depth ℓ) × S.Tuple (depth ℓ))).pr fun r => S.Overflows r.1 (S.targetsOf (S.restrict r.1 r.2))) ≤
      2 * ((leaves ℓ : ℝ) - 1) / 2 ^ ℓ := by
  simpa only [leaves, Nat.cast_pow, Nat.cast_ofNat] using S.pr_overflows_le_of_le large le_rfl

end Setup

theorem overflow_is_rare : OverflowIsRare := fun _ large S => S.pr_overflows_le large

end QuantumMerkle
