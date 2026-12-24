import AdviceCollisions.Amplitudes
import AdviceCollisions.Reduction.Independent
import AdviceCollisions.Reduction.Runs
import Shared.Quantum.Mixed.PartialTrace

/-!
# Blanks and tags (Step 3 of Section 5.2)

We blank out a few random entries of the table of the compression function, and give each block a random bit as its tag. The
adversary still queries the whole function, but its collision counts only if the table and the tags show it. That costs a factor
of four.

The paper takes this step after the other two, at the price of a convexity argument. The tags are not in the paper. They
will keep the two messages different when the blocks are shortened.
-/

noncomputable section
namespace AdviceCollisions
open Finset Matrix Shared.Quantum
open scoped ComplexOrder
variable {V Block : Type} [Fintype V] [Fintype Block] {S T B : ℕ} {q : ℝ}

/-! ## A collision is shown with probability 1/4 -/

/-- The table of `H`, with some entries blanked out. -/
def hide (blank : V × Block → Bool) (H : V × Block → V) (x : V × Block) : Option V := if blank x then none else some (H x)

theorem pr_meets_blank_le (nonneg : 0 ≤ q) (le_one : q ≤ 1) (H : V × Block → V) (salt : V) (message : List Block) :
    (((coin q).iid (V × Block)).pr fun blank => walk (hide blank H) salt message ≠ some (MD H salt message)) ≤
      message.length * q := by
  induction message generalizing salt with
  | nil => simp [walk, MD]
  | cons m rest ih =>
    have here : (((coin q).iid (V × Block)).pr fun blank => blank (salt, m) = true) = q :=
      (Law.pr_pi_apply (fun _ : V × Block => coin q) (salt, m) (· = true)).trans (pr_coin nonneg le_one)
    rw [List.length_cons, Nat.cast_succ, add_one_mul]
    refine (Law.pr_le_add _ fun blank meets => ?_).trans (add_le_add (ih (H (salt, m))) here.le)
    exact or_iff_not_imp_right.2 fun shown => by simpa [walk, hide, shown, MD] using meets

theorem pr_same_tags_le {m m' : List Block} (different : m ≠ m') :
    ((unif (Block → Bool)).pr fun tag => m.map tag = m'.map tag) ≤ 1 / 2 := by
  classical
  obtain ⟨n, differs⟩ : ∃ n : ℕ, m[n]? ≠ m'[n]? := not_forall.1 (mt List.ext_getElem? different)
  refine (Law.pr_mono _ (E' := fun tag => m[n]?.map tag = m'[n]?.map tag) fun tag eq => ?_).trans ?_
  · rw [← List.getElem?_map, eq, List.getElem?_map]
  match m[n]?, m'[n]?, differs with
  | none, none, differs => exact absurd rfl differs
  | none, some _, _ | some _, none, _ => simp
  | some a, some b, differs =>
    rw [unif_fun, Law.iid, Law.pr_pi_update _ a]
    simp [Function.update_of_ne fun eq : b = a => differs (eq ▸ rfl), pr_unif_eq]

theorem IsCollision.le_pr_shows {H : V × Block → V} {salt : V} {messages : List Block × List Block}
    (collision : IsCollision B H salt messages) (hB : B ≤ T) (nonneg : 0 ≤ q) (le_one : q ≤ 1) (rare : 8 * T * q ≤ 1) :
    1 / 4 ≤ ((unif (Block → Bool)).prod ((coin q).iid (V × Block))).pr fun ω => Shows T (hide ω.2 H) ω.1 salt messages := by
  let μ := (unif (Block → Bool)).prod ((coin q).iid (V × Block))
  have first := collision.first_length.2.trans hB
  have second := collision.second_length.2.trans hB
  have tags : (μ.pr fun ω => messages.1.map ω.1 = messages.2.map ω.1) ≤ 1 / 2 :=
    (Law.pr_prod' _ _ _).trans_le (Law.ex_le_const _ fun _ => pr_same_tags_le collision.different)
  have blanks {m : List Block} (short : m.length ≤ T) : (μ.pr fun ω => walk (hide ω.2 H) salt m ≠ some (MD H salt m)) ≤ T * q :=
    (Law.pr_prod _ _ _).trans_le (Law.ex_le_const _ fun _ =>
      (pr_meets_blank_le nonneg le_one H salt m).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 short) nonneg))
  have fails : (μ.pr fun ω => ¬Shows T (hide ω.2 H) ω.1 salt messages) ≤ 1 / 2 + (T * q + T * q) := by
    refine (μ.pr_le_add fun ω hidden => ?_).trans
      (add_le_add tags ((μ.pr_or_le _ _).trans (add_le_add (blanks first) (blanks second))))
    by_contra! h
    exact hidden ⟨first, second, h.1, _, h.2.1, collision.same_hash ▸ h.2.2⟩
  rw [Law.pr_not] at fails
  linarith

/-! ## Random tables -/

variable [Nonempty V]

/-- The mean over uniform tags, a uniform filler, and a table in which each entry is blank with probability `q`. -/
def meanOverTables (q : ℝ) (Φ : (table : V × Block → Option V) → (filler : V × Block → V) → (tag : Block → Bool) → ℝ) : ℝ :=
  (unif (Block → Bool)).ex fun tag => (unif (V × Block → V)).ex fun filler =>
    ((blankWith V q).iid (V × Block)).ex fun table => Φ table filler tag

/-- Filling in a random table is the same as blanking out a uniform function. -/
theorem ex_fill (nonneg : 0 ≤ q) (le_one : q ≤ 1) (Φ : (V × Block → Option V) → (V × Block → V) → ℝ) :
    ((unif (V × Block → V)).ex fun filler => ((blankWith V q).iid (V × Block)).ex fun table => Φ table (fill table filler)) =
      (unif (V × Block → V)).ex fun H => ((coin q).iid (V × Block)).ex fun blank => Φ (hide blank H) H := by
  have entry : (((unif V).prod (blankWith V q)).map fun p => (p.2, p.2.getD p.1)) =
      ((unif V).prod (coin q)).map fun p => (if p.2 then none else some p.1, p.1) := Law.ext' fun φ => by
    simp [Law.ex_prod, ex_blankWith nonneg le_one, ex_coin nonneg le_one, Law.ex_add, Law.ex_const_mul]
  have all := congrArg (fun μ : Law (Option V × V) => (μ.iid (V × Block)).ex fun p => Φ (fun x => (p x).1) fun x => (p x).2) entry
  simp only [ex_iid_map, ex_iid_prod] at all
  rw [unif_fun]
  exact all

/-! ## The probability of a collision that is shown -/

/-- If each good outcome of a measurement is kept with probability `c`, then so is the event. -/
theorem mul_expectation_le {ι Ω : Type} [Fintype ι] [DecidableEq ι] {ρ : Op ι} (positive : ρ.PosSemidef) (μ : Law Ω)
    {good : ι → Prop} {kept : Ω → ι → Prop} {c : ℝ} (often : ∀ i, good i → c ≤ μ.pr (kept · i)) :
    c * expectation (proj good) ρ ≤ μ.ex fun ω => expectation (proj (kept ω)) ρ := by
  classical
  simp only [expectation_proj, Law.ex_sum, Finset.mul_sum, Law.ex_ite, mul_zero, add_zero]
  refine sum_le_sum fun i _ => ?_
  have nonneg : 0 ≤ (ρ i i).re := (Complex.nonneg_iff.1 positive.diag_nonneg).1
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (often i h) nonneg
  · exact (mul_zero c).trans_le (mul_nonneg (μ.pr_nonneg _) nonneg)

namespace Adversary
variable [DecidableEq V] [AddCommGroup V] [DecidableEq Block] (A : Adversary V Block S T)

omit [Nonempty V] in
/-- The operator that a run applies to the advice is the very one that determines its probability of success. -/
theorem expectation_effect (H : V × Block → V) (salt : V) (accept : List Block × List Block → Prop) (ρ : Op (Fin S → Bool)) :
    expectation (A.effect H salt accept) ρ = (A.algorithm salt).prob (standardOracle H) ρ fun o => accept (A.messages o) := by
  classical
  rw [effect, ← expectation_conj, QueryChannel.prob, QueryChannel.run, expectation_proj, expectation_proj, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  by_cases h : accept (A.messages o) <;> simp [h, traceRight]

/-- The probability of finding a collision that the table and the tags show. -/
def shownSuccess (q : ℝ) : ℝ :=
  meanOverTables q fun table filler tag =>
    (unif V).ex fun salt => expectation (A.run table filler tag salt) (A.advice (fill table filler))

/-- **Step 3.** Blanks and tags cost a factor of four. -/
theorem success_le_shownSuccess (hB : B ≤ T) (nonneg : 0 ≤ q) (le_one : q ≤ 1) (rare : 8 * T * q ≤ 1) :
    1 / 4 * A.success B ≤ A.shownSuccess q := calc
  _ ≤ (unif (V × Block → V)).ex fun H => ((unif (Block → Bool)).prod ((coin q).iid (V × Block))).ex fun ω =>
        (unif V).ex fun salt => expectation (A.effect H salt (Shows T (hide ω.2 H) ω.1 salt)) (A.advice H) := by
    simp only [success, ← Law.ex_const_mul, expectation_effect]
    refine Law.ex_mono _ fun H => (Law.ex_mono _ fun salt => ?_).trans_eq (Law.ex_comm _ _ _)
    exact mul_expectation_le (posSemidef_traceRight ((A.advice_isDensity H).posSemidef.mul_mul_conjTranspose_same _)) _
      fun _ collision => collision.le_pr_shows hB nonneg le_one rare
  _ = A.shownSuccess q := by
    simp only [Law.ex_prod]
    exact (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun tag => (ex_fill nonneg le_one fun table H =>
      (unif V).ex fun salt => expectation (A.effect H salt (Shows T table tag salt)) (A.advice H)).symm)

end Adversary
end AdviceCollisions
