import MerkleOptimal.Views.Estimates
import MerkleOptimal.Sequential.Attack
import MerkleOptimal.Sequential.FeasibleSequences

/-!
# The potential, and Eve's four moves

The potential `Φ` of Section 9 is Eve's success, minus Alice's success if the execution has not failed, plus three
reserves. Its mean over her cell is nonnegative when she gives up or guesses. It does not rise when she lets a step pass
or asks a heavy query.
-/

noncomputable section
namespace MerkleOptimal.Stepwise
open Finset

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K} {c : S.Cell} {t : ℕ} {X : Finset Q} {q : Q}

/-! ## The potential -/

/-- `2 - k_A / Q_A - k_B / Q_B`: the shares of their budgets that the parties have not yet used. -/
def Execution.unasked (e : S.Execution) (t : ℕ) : ℝ := ∑ i, (1 - #(e.knows i t) / S.budget i : ℝ)

/-- `f_A / Q_A + f_B / Q_B`: the parties' final entries that Eve has not found, as shares of their budgets. -/
def Execution.unfound (e : S.Execution) (P : Finset E) : ℝ := ∑ i, (#(e.knows i S.T \ P) / S.budget i : ℝ)

/-- The potential of the execution `e`, times its mass, but without the term for Eve's success. She is in the stage `s`
and the cell `c`, and `y` is the accumulated overlap. The factor `V - (2 c + 2 d)` is the paper's `λ'`. -/
def balance (lower upper : S.Execution → ℝ) (V : ℝ) (s : Stage) (c : S.Cell) (y : ℝ) (e : S.Execution) : ℝ :=
  let alive := lower e * survival y
  let failed := upper e - alive
  alive * (s.lam - 𝟙[e.secret .alice = e.secret .bob]) + failed * (V - (2 * s.c + 2 * s.d)) +
    upper e * (s.c * e.unasked c.time + s.d * e.unfound c.known)

/-- The whole potential of `e`, times its mass. Eve goes on with the stages `later`, from the heavy queries `X`. -/
def Φ (lower upper : S.Execution → ℝ) (V : ℝ) (s : Stage) (later : List Stage) (X : Finset Q) (y : S.Execution → ℝ)
    (c : S.Cell) (e : S.Execution) : ℝ :=
  upper e * 𝟙[c.outcome (s.ε / O.β) (later.map (·.ε / O.β)) X e = e.secret .bob] + balance lower upper V s c (y e) e

/-! ## What is left to ask, and what is left to find -/

namespace Execution
variable (e : S.Execution) {i : Party}

theorem share_bounds {F : Finset E} (sub : F ⊆ e.knows i t) : (0 : ℝ) ≤ #F / S.budget i ∧ (#F / S.budget i : ℝ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (mod_cast (card_le_card sub).trans (e.card_knows_le i t))⟩

theorem unasked_bounds (t : ℕ) : 0 ≤ e.unasked t ∧ e.unasked t ≤ 2 := by
  have share i := e.share_bounds (subset_refl (e.knows i t))
  rw [unasked, Party.sum_both]
  constructor <;> linarith [share .alice, share .bob]

theorem unfound_bounds (P : Finset E) : 0 ≤ e.unfound P ∧ e.unfound P ≤ 2 := by
  have share i := e.share_bounds (sdiff_subset (s := e.knows i S.T) (t := P))
  rw [unfound, Party.sum_both]
  constructor <;> linarith [share .alice, share .bob]

theorem unasked_succ (idle : S.active t ≠ i) :
    e.unasked (t + 1) = e.unasked t - #(e.asks i.other t) / S.budget i.other := by
  simp only [unasked, i.sum_eq, card_knows_succ, e.asks_of_not_active idle, card_empty, add_zero, Nat.cast_add]
  ring

/-- If Eve learns an entry that party `i` has hidden from her, then there is less to find. -/
theorem unfound_le (le : c.time ≤ S.T) {P : Finset E} (more : c.known ⊆ P) (learnt : e.table.entry q ∈ P) (i : Party) :
    e.unfound P ≤ e.unfound c.known - 𝟙[q ∈ c.hidden (e.view i c.time)] / S.budget i := by
  have fewer j : e.knows j S.T \ P ⊆ e.knows j S.T \ c.known := sdiff_subset_sdiff subset_rfl more
  have found : #(e.knows i S.T \ P) + 𝟙[q ∈ c.hidden (e.view i c.time)] ≤ #(e.knows i S.T \ c.known) := by
    by_cases hidden : q ∈ c.hidden (e.view i c.time)
    · obtain ⟨known, new⟩ := mem_sdiff.1 ((O.mem_answered_iff (sdiff_subset.trans (e.knows_subset i _))).1 hidden)
      rw [ind_of hidden]
      exact_mod_cast card_lt_card ((ssubset_iff_of_subset (fewer i)).2
        ⟨_, mem_sdiff.2 ⟨e.knows_mono i le known, new⟩, fun still => (mem_sdiff.1 still).2 learnt⟩)
    · rw [ind_of_not hidden, add_zero]
      exact Nat.cast_le.2 (card_le_card (fewer i))
  grw [unfound, unfound, i.sum_eq, i.sum_eq, le_sub_iff_add_le, add_right_comm, ← add_div, found, fewer i.other]

end Execution

/-! ## When nothing is heavy -/

namespace Cell
variable {ε : ℝ} (pos : 0 < ε) (light : c.firstHeavy (ε / O.β) = none)
include pos light

/-- The views are nearly independent: `bad ≤ 2 ε`. -/
theorem near_product (e : S.Execution) : 1 - 2 * ε ≤ max 0 (1 - c.badIn e) := by
  have half (i : Party) : ∑ x ∈ c.hidden (e.view i.other c.time), c.likelihood i x ≤ ε := by
    have few : #(c.hidden (e.view i.other c.time)) ≤ O.β * S.budget i.other :=
      calc _ ≤ #(O.answered (e.knows i.other c.time)) := card_le_card (O.answered_mono sdiff_subset)
        _ ≤ O.J * S.budget i.other := e.card_answered_le _ _
        _ ≤ _ := Nat.mul_le_mul_right _ O.J_le_β
    have scale : (0 : ℝ) < O.β * S.budget i.other := by positivity
    refine (sum_le_card_nsmul _ _ _ fun x _ => likelihood_le light i x).trans ?_
    rw [nsmul_eq_mul, div_div]
    exact (mul_le_mul_of_nonneg_right (mod_cast few) (div_pos pos scale).le).trans_eq (mul_div_cancel₀ _ scale.ne')
  refine le_max_of_le_right ?_
  rw [badIn, Party.sum_both]
  linarith [half .alice, half .bob]

/-- Any one query is unlikely to cause a failure. -/
theorem sum_ω_likelihood_le (i : Party) (q : Q) : ∑ x, O.ω q x * c.likelihood i x ≤ ε / S.budget i.other :=
  calc _ ≤ ∑ x, O.ω q x * (ε / O.β / S.budget i.other) := by gcongr with x; exact likelihood_le light i x
    _ ≤ O.β * (ε / O.β / S.budget i.other) := by grw [← sum_mul, O.sum_ω_le q]
    _ = _ := by rw [← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]

end Cell

/-! ## The four moves -/

namespace Sandwich
variable {lower upper y : S.Execution → ℝ} (sandwich : S.Sandwich lower upper) {V : ℝ} {s s' : Stage}
  (valid : s.Valid V) (hy : ∀ e ∈ c.executions, e.overlap c.time c.known ≤ y e)
include sandwich valid hy

theorem le_balance {e : S.Execution} (he : e ∈ c.executions) :
    lower e * survival (y e) * (s.lam - 𝟙[e.secret .alice = e.secret .bob]) ≤ balance lower upper V s c (y e) e := by
  have survives : survival (y e) ≤ 1 := survival_zero ▸ survival_anti ((e.overlap_nonneg _ _).trans (hy e he))
  have failed : 0 ≤ upper e - lower e * survival (y e) :=
    sub_nonneg.2 ((mul_le_of_le_one_right (sandwich.lower_nonneg e) survives).trans (sandwich.lower_le_upper e))
  have reserves : 0 ≤ s.c * e.unasked c.time + s.d * e.unfound c.known :=
    add_nonneg (mul_nonneg valid.c_nonneg (e.unasked_bounds _).1) (mul_nonneg valid.d_nonneg (e.unfound_bounds _).1)
  simp only [balance]
  linarith [mul_nonneg failed (sub_nonneg.2 valid.le_V), mul_nonneg (sandwich.upper_nonneg e) reserves]

/-- *She gives up.* By now the reserve `λ` covers Alice's success. -/
theorem giving_up (last : 1 ≤ s.lam) {e : S.Execution} (he : e ∈ c.executions) :
    0 ≤ balance lower upper V s c (y e) e :=
  (mul_nonneg (sandwich.alive_nonneg e _) (sub_nonneg.2 ((ind_le_one _).trans last))).trans
    (sandwich.le_balance valid hy he)

variable (hc : c.OfEve X)
include hc

/-- *She guesses.* By (Output) she is almost as good as Alice, and the reserve `λ` covers the difference. -/
theorem guessing (final : c.time = S.T) (light : c.firstHeavy (s.ε / O.β) = none) :
    0 ≤ ∑ e ∈ c.executions, (upper e * 𝟙[c.guess = e.secret .bob] + balance lower upper V s c (y e) e) := by
  rw [sum_add_distrib]
  refine le_trans ?_ (add_le_add (sandwich.output hc hy final) (sum_le_sum fun _ => sandwich.le_balance valid hy))
  simp only [← sum_add_distrib, ← mul_add]
  refine sum_nonneg fun e _ => mul_nonneg (sandwich.alive_nonneg e _) ?_
  by_cases agree : e.secret .alice = e.secret .bob <;> simp only [agree, ind_true, ind_false] <;>
    linarith [Cell.near_product valid.ε_pos light e, valid.covers_guess, valid.ε_pos]

/-- *She lets a step pass.* By (Time step), the reserve that the active party's query releases covers the chance of a
failure. -/
theorem waiting (light : c.firstHeavy (s.ε / O.β) = none) :
    ∑ e ∈ c.executions, balance lower upper V s (e.cell (c.time + 1) X) (y e + e.newOverlap c.time c.known) e ≤
      ∑ e ∈ c.executions, balance lower upper V s c (y e) e := by
  obtain ⟨i, idle⟩ : ∃ i, S.active c.time ≠ i := ⟨_, (Party.other_ne _).symm⟩
  let fails (e : S.Execution) := lower e * e.fails c.time c.known (y e)
  let asks (e : S.Execution) : ℝ := upper e * (#(e.asks i.other c.time) / S.budget i.other)
  have fails_nonneg e : 0 ≤ fails e := mul_nonneg (sandwich.lower_nonneg e) (e.fails_nonneg _ _ _)
  have rare : (∑ e ∈ c.executions, fails e) * (1 - 2 * s.ε) ≤ s.ε * ∑ e ∈ c.executions, asks e := by
    rw [sum_mul, mul_sum]
    calc _ ≤ ∑ e ∈ c.executions, fails e * max 0 (1 - c.badIn e) :=
          sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Cell.near_product valid.ε_pos light e) (fails_nonneg e)
      _ ≤ ∑ e ∈ c.executions, upper e * ∑ q ∈ e.asks i.other c.time, ∑ x, O.ω q x * c.likelihood i x :=
          sandwich.time_step hc hy i idle
      _ ≤ ∑ e ∈ c.executions, upper e * ∑ _q ∈ e.asks i.other c.time, s.ε / S.budget i.other :=
          sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
            (sum_le_sum fun q _ => Cell.sum_ω_likelihood_le valid.ε_pos light i q) (sandwich.upper_nonneg e)
      _ = _ := sum_congr rfl fun e _ => by simp only [asks, sum_const, nsmul_eq_mul]; ring
  have covered : (1 + V - s.W) * ∑ e ∈ c.executions, fails e ≤ s.c * ∑ e ∈ c.executions, asks e := by
    refine le_of_mul_le_mul_left ?_ valid.ε_pos
    linarith [mul_le_mul_of_nonneg_left rare valid.c_nonneg,
      mul_le_mul_of_nonneg_right valid.covers_failure (sum_nonneg (s := c.executions) fun e _ => fails_nonneg e)]
  -- A failure raises the potential by at most `1 + V - s.W`, and a query lowers it.
  calc _ ≤ ∑ e ∈ c.executions, (balance lower upper V s c (y e) e + (1 + V - s.W) * fails e - s.c * asks e) := by
        refine sum_le_sum fun e he => ?_
        have lost := mul_le_of_le_one_right (fails_nonneg e) (ind_le_one (e.secret .alice = e.secret .bob))
        simp only [balance, e.unasked_succ idle, hc.read_eq he, fails, asks, Execution.fails, Stage.W] at lost ⊢
        linarith
    _ ≤ _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
        linarith

/-- *She asks a heavy query.* By (Heavy query), the reserve that it releases covers the growth of all three. -/
theorem asking (next : s.Next (O.β * S.pairs) s') (heavy : c.Heavy (s.ε / O.β) q) :
    ∑ e ∈ c.executions, balance lower upper V s' (e.cell c.time (insert q X)) (y e) e ≤
      ∑ e ∈ c.executions, balance lower upper V s c (y e) e := by
  obtain ⟨i, heavy⟩ := heavy
  let alive (e : S.Execution) := lower e * survival (y e)
  let finds (e : S.Execution) := upper e * 𝟙[q ∈ c.hidden (e.view i c.time)]
  let reward := s'.d / S.budget i
  have d_nonneg : 0 ≤ s'.d := valid.d_nonneg.trans next.d_le
  have reward_nonneg : 0 ≤ reward := div_nonneg d_nonneg (Nat.cast_nonneg _)
  have growth : s'.W - s.W ≤ reward * c.likelihood i q :=
    calc _ ≤ s'.d * s.ε / (O.β * S.pairs) := next.covers_growth
      _ = s'.d / S.budget i * (s.ε / O.β / S.budget i.other) := by rw [S.pairs_eq i]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left heavy.le reward_nonneg
  have covered : (s'.W - s.W) * ∑ e ∈ c.executions, alive e ≤ reward * ∑ e ∈ c.executions, finds e :=
    calc _ ≤ reward * c.likelihood i q * ∑ e ∈ c.executions, alive e :=
          mul_le_mul_of_nonneg_right growth (sum_nonneg fun e _ => sandwich.alive_nonneg e _)
      _ ≤ _ := (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (sandwich.heavy_query hc hy i q) reward_nonneg)
  -- The new stage raises the potential by at most `s'.W - s.W`, and not at all after a failure. Finding an entry lowers
  -- it.
  calc _ ≤ ∑ e ∈ c.executions, (balance lower upper V s c (y e) e + (s'.W - s.W) * alive e - reward * finds e) := by
        refine sum_le_sum fun e he => ?_
        have found := e.unfound_le hc.time_le ((hc.read_eq he).ge.trans (O.read_mono (subset_insert q X) _))
          (O.entry_mem_read (mem_insert_self q X) _) i
        have reserves := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (e.unasked_bounds c.time).2 (sub_nonneg.2 next.c_le))
          (mul_le_mul_of_nonneg_left (e.unfound_bounds c.known).2 (sub_nonneg.2 next.d_le)))
          (mul_le_mul_of_nonneg_left found d_nonneg)) (sandwich.upper_nonneg e)
        simp only [balance, alive, finds, reward, Stage.W, div_eq_mul_inv] at reserves ⊢
        linarith
    _ ≤ _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
        linarith

end Sandwich
end MerkleOptimal.Stepwise
