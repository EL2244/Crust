import EKEX.DirectProduct.Clipping
import EKEX.DirectProduct.Patterns
import EKEX.DirectProduct.Tails

/-! # How many runs of a batch of eKEX are kept, and how many are hidden -/

noncomputable section
namespace EKEX
open Finset Tails
variable {P : Protocol} {R : RunModel P}

theorem ex_verdict (μ : Law Verdict) (φ : Verdict → ℝ) : μ.ex φ = μ.mass .hidden * φ .hidden + μ.mass .exposed * φ .exposed +
    μ.mass .disagreeing * φ .disagreeing + (1 - μ.mass .hidden - μ.mass .exposed - μ.mass .disagreeing) * φ .discarded := by
  have all := μ.ex_eq_sum_of_subset (s := {.hidden, .exposed, .disagreeing, .discarded}) (fun v _ => by cases v <;> simp)
    fun v => φ v - φ .discarded
  simp [Law.ex_sub] at all
  linarith

/-- The numbers of eKEX. The last four hold if Bob's test errs with the probabilities δ₀ ≤ 0.0039 and δf ≤ 0.00165, since then
(1 - δ₀) / 2 of the runs agree, at most δ₀ / 2 are exposed, and at most (1 / 37² + δf) / 2 disagree. -/
structure RunModel.HasNumbers (R : RunModel P) : Prop where
  runs : P.runs = 608
  fewest : P.fewest = 269
  most : P.most = 379
  size : R.size = 304
  balance : R.most = 160
  firstDegree : R.firstDegree = 43
  degree : R.degree = 182
  impartial : R.Impartial
  hidden : 0.4961 ≤ R.verdicts.mass .hidden
  agreeing : 0.49805 ≤ R.verdicts.mass .hidden + R.verdicts.mass .exposed
  exposed : R.verdicts.mass .hidden + 2 * R.verdicts.mass .exposed ≤ 0.5
  disagreeing : R.verdicts.mass .disagreeing ≤ 0.001191

namespace RunModel.HasNumbers
variable (N : R.HasNumbers)
include N

theorem card_runs : #(univ : Finset (Fin P.runs)) = 608 := by simp [N.runs]

theorem card_half (g : Bool) : #{j | R.half j = g} = 304 := by
  have both := card_filter_add_card_filter_not (s := univ) (R.half · = g)
  simp only [← Bool.eq_not, N.card_runs] at both
  have := R.card_half_le g
  have := R.card_half_le (!g)
  have := N.size
  omega

/-- **A batch fails** with probability at most 0.0038. -/
theorem failure : P.batch.pr (¬P.Accepts ·) ≤ 0.0038 := by
  have := R.verdicts.mass_nonneg .exposed
  have := R.verdicts.mass_nonneg .disagreeing
  have kept : R.verdicts.pr (· ≠ .discarded) = R.verdicts.mass .hidden + R.verdicts.mass .exposed + R.verdicts.mass .disagreeing := by
    simp [Law.pr_eq, ex_verdict]
  have few := pr_count_lt_le R.verdicts (· ≠ .discarded) N.card_runs 498050 269 (28 / 10000)
    (by push_cast; linarith [N.agreeing]) (by decide +kernel)
  have many := pr_count_ge_le R.verdicts (· ≠ .discarded) N.card_runs 501200 380 (1 / 100000)
    (by push_cast; linarith [N.exposed, N.disagreeing]) (by decide +kernel)
  have wrong := pr_count_ge_le R.verdicts (· = .disagreeing) N.card_runs 1191 5 (95 / 100000)
    (N.disagreeing.trans (by norm_num)) (by decide +kernel)
  rw [Law.pr_not, R.pr_accepts N.impartial, ← Law.pr_not]
  refine ((Law.pr_le_add _ fun v h => ?_).trans (add_le_add few ((Law.pr_or_le _ _ _).trans (add_le_add many wrong)))).trans (by norm_num)
  rw [Protocol.AcceptsVerdicts, N.fewest, N.most] at h
  omega

/-- Uniform coins are almost balanced in both half-batches with probability at least 0.449. -/
theorem balanced : 0.449 ≤ (unif P.String).pr R.Balanced := by
  let fine (g : Bool) (a : P.String) : ℝ :=
    (if #{j ∈ {j | R.half j = g} | a j = true} < 161 then 1 else 0) - if #{j ∈ {j | R.half j = g} | a j = true} < 144 then 1 else 0
  have each (g) : (unif P.String).ex (fine g) = (below 304 500000 161 - below 304 500000 144 : ℚ) := by
    rw [Rat.cast_sub, ← pr_lt (by decide) (by decide), ← pr_lt (by decide) (by decide), ← N.card_half g,
      ← show (unif Bool).pr (· = true) = (500000 : ℕ) / 10 ^ 6 by norm_num [pr_unif_eq], ← Law.iid_map_count, ← unif_fun,
      Law.pr_eq, Law.pr_eq, ← Law.ex_sub]
    rfl
  have resample := Law.pi_resample (fun _ : Fin P.runs => unif Bool) (R.half · = true)
  rw [← unif_pi] at resample
  calc (0.449 : ℝ) = (449 / 1000 : ℚ) := by norm_num
    _ ≤ (unif P.String).ex (fine false) * (unif P.String).ex (fine true) := by
      rw [each, each, ← Rat.cast_mul, Rat.cast_le]
      decide +kernel
    _ ≤ _ := by
      classical
      rw [Law.pr_eq, ← Law.ex_mul_const]
      conv_rhs => rw [← resample]
      simp only [Law.ex_bind, Law.ex_map, ← Law.ex_const_mul]
      refine Law.ex_mono _ fun a => Law.ex_mono _ fun b => ?_
      have same (g) : fine g (if g then b else a) = fine g fun i => if R.half i = true then b i else a i := by
        simp only [fine]
        rw [filter_congr (q := fun j => (if R.half j = true then b j else a j) = true) fun j hj => by
          rw [(mem_filter.mp hj).2]; cases g <;> rfl]
      rw [show fine false a = _ from same false, show fine true b = _ from same true]
      generalize (fun i => if R.half i = true then b i else a i) = t
      have either (g) : fine g t = 0 ∨ fine g t = 1 ∧ ∀ x, #{j | R.half j = g ∧ t j = x} ≤ R.most := by
        have both := card_filter_add_card_filter_not (s := {j | R.half j = g}) (t · = true)
        rw [N.card_half] at both
        simp only [fine, filter_filter, Bool.not_eq_true, Bool.forall_bool, N.balance] at both ⊢
        split_ifs
        exacts [.inl (sub_self _), .inr ⟨sub_zero _, by omega⟩, by omega, .inl (sub_self _)]
      rcases either false with zero | ⟨one, low⟩
      · rw [zero, zero_mul]; split_ifs <;> simp
      rcases either true with zero | ⟨one', high⟩
      · rw [zero, mul_zero]; split_ifs <;> simp
      rw [one, one', mul_one, ite_eq_left (show R.Balanced t from Bool.forall_bool.mpr ⟨low, high⟩)]

theorem exists_balanced : ∃ a, R.Balanced a := (unif P.String).exists_of_pr_pos (by linarith [N.balanced])

omit N in
theorem pow_hidden (r : ℝ) (v : Fin P.runs → Verdict) : r ^ #{i | v i = .hidden} = ∏ i, if v i = .hidden then r else 1 := by
  rw [← prod_filter, prod_const]

/-- The chance of guessing the hidden bits of an accepted batch, if each is guessed with probability 0.5014. -/
theorem guessing : ((R.verdicts.iid (Fin P.runs)).ex fun v =>
    if P.AcceptsVerdicts v then 0.5014 ^ #{i | v i = .hidden} else 0) ≤ 0.449 / (2 ^ 91) ^ 3 := by
  have tilted := ex_prod_le (ι := Fin P.runs) R.verdicts (· ≠ .discarded) (w := fun v => if v = .hidden then 0.5014 else 1)
    (Z := (752645 / 10 ^ 6 : ℚ)) (p := (334675 : ℕ) / 10 ^ 6) (fun v => by split_ifs <;> norm_num) (by norm_num) (by norm_num)
    (by simp [ex_verdict]; linarith [N.hidden])
    (by simp [ex_verdict]; linarith [N.exposed, N.disagreeing, R.verdicts.mass_nonneg .exposed]) univ 269
  rw [N.card_runs, pr_ge (by decide) (by decide), ← Rat.cast_pow, ← Rat.cast_mul] at tilted
  refine (Law.ex_mono _ fun v => ?_).trans (tilted.trans
    ((Rat.cast_le.mpr (show _ ≤ (449 / 1000 / (2 ^ 91) ^ 3 : ℚ) by decide +kernel)).trans (by norm_num)))
  rw [← pow_hidden]
  split_ifs with accepted enough
  exacts [le_rfl, absurd (N.fewest ▸ accepted.1) enough, by positivity, le_rfl]

/-- The same for any batch, roughly. -/
theorem guessing_roughly {r : ℝ} (nonneg : 0 ≤ r) (le : r ≤ 0.51) :
    ((R.verdicts.iid (Fin P.runs)).ex fun v => r ^ #{i | v i = .hidden}) ≤ 1 / 2 ^ 240 := by
  simp only [pow_hidden]
  rw [Law.ex_pi_prod _ fun _ v => if v = Verdict.hidden then r else 1, prod_const, N.card_runs]
  refine (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun v => by split_ifs <;> simp [nonneg]) (b := ((757 / 1000 : ℚ) : ℝ)) ?_ _).trans ?_
  · simp [ex_verdict]
    linarith [N.hidden, mul_le_mul_of_nonneg_left le (R.verdicts.mass_nonneg .hidden)]
  · rw [← Rat.cast_pow]
    exact (Rat.cast_le.mpr (show _ ≤ (1 / 2 ^ 240 : ℚ) by decide +kernel)).trans (by norm_num)

theorem few_hidden : ((R.verdicts.iid (Fin P.runs)).pr fun v => #{i | v i = .hidden} < 280) ≤ 0.037 :=
  (pr_count_lt_le R.verdicts (· = .hidden) N.card_runs 496100 280 (37 / 1000) (le_trans (by norm_num) N.hidden)
    (by decide +kernel)).trans (by norm_num)

end RunModel.HasNumbers

/-- The patterns to which we do not apply the potential: there are too few hidden runs, or too many in a half-batch, or too many
other runs of a half-batch have the same bit. -/
def RunModel.Unusual (R : RunModel P) (S : Finset (Fin P.runs)) (a : P.String) : Prop :=
  (#S < 250 ∨ ∃ g, 191 ≤ #{j ∈ S | R.half j = g}) ∨ ∃ g x, 115 ≤ #{j | R.half j = g ∧ j ∉ S ∧ a j = x}

theorem RunModel.HasNumbers.unusual (N : R.HasNumbers) :
    ((R.verdicts.iid (Fin P.runs)).ex fun v => (unif P.String).pr (R.Unusual {i | v i = .hidden})) ≤ 0.000026 := by
  have few := pr_count_lt_le R.verdicts (· = .hidden) N.card_runs 496100 250 (12 / 10 ^ 6) (le_trans (by norm_num) N.hidden)
    (by decide +kernel)
  have many := Law.pr_exists_le_card_mul_const _ fun g => pr_count_ge_le R.verdicts (· = .hidden) (N.card_half g) 500000 191 (5 / 10 ^ 6)
    (by rw [← Law.mass_def]; push_cast; linarith [N.exposed, R.verdicts.mass_nonneg .exposed]) (by decide +kernel)
  have uneven := Law.pr_exists_le_card_mul_const _ fun g => Law.pr_exists_le_card_mul_const _ fun x : Bool =>
    pr_count_ge_le (R.verdicts.prod (unif Bool)) (fun y => y.1 ≠ .hidden ∧ y.2 = x) (N.card_half g) 252000 115 (1 / 10 ^ 6)
      (by rw [Law.pr_prod_and _ _ (· ≠ Verdict.hidden) (· = x), Law.pr_not, ← Law.mass_def, pr_unif_eq, Fintype.card_bool]
          push_cast
          linarith [N.hidden]) (by decide +kernel)
  rw [Law.iid, Law.pi_prod, Law.pr_map, Law.pr_prod, ← unif_pi] at uneven
  have first := (Law.pr_or_le _ _ _).trans (add_le_add few many)
  rw [Law.pr_eq] at first
  refine le_trans ?_ ((add_le_add first uneven).trans (by norm_num))
  rw [← Law.ex_add]
  refine Law.ex_mono _ fun v => (Law.pr_or_le _ _ _).trans (add_le_add ?_ (Law.pr_mono _ fun a => ?_))
  · simp only [Law.pr_eq, Law.ex_const, filter_comm (v · = .hidden), le_refl]
  · simp only [filter_filter, mem_filter, mem_univ, true_and, ne_eq, imp_self]

end EKEX
