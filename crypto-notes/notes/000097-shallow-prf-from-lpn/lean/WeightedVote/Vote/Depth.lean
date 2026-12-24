import WeightedVote.Circuits.Inputs
import WeightedVote.Vote.Basic
import Shared.Complexity.PolyTime.Rules

/-!
# The weighted vote is shallow

The votes are parities, which majority gates compute in constant depth. It remains to find the sign of the total, whose
weights are exponentially large. The paper cites the circuits for iterated addition; here is a direct way.

Count the votes from the top level down, doubling the running total before each level is added. Once the running total
has left `[-T, T]`, the election is decided. Until then it stays in `[-3T, 3T]`, so it can be read off from its residue
modulo `6T + 1`. All these residues are sums with small weights, and they can be found at the same time.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Finset Function

section RunningTotals
variable {R T : ℕ} (v : Fin R → Str T)

/-- The total of the levels from `r` up, in units of the weight of level `r`. -/
def runningTotal (r : ℕ) : ℤ := ∑ s : Fin R, (if r ≤ s.val then 2 ^ (s.val - r) else 0) * tally (v s)

theorem total_eq_runningTotal : total v = 2 * runningTotal v 0 := by
  simp [total, runningTotal, mul_sum, pow_succ', mul_assoc]

theorem runningTotal_top {r : ℕ} (top : R ≤ r) : runningTotal v r = 0 :=
  sum_eq_zero fun s _ => by rw [ite_eq_right (by omega), zero_mul]

theorem runningTotal_step (r : ℕ) : |runningTotal v r - 2 * runningTotal v (r + 1)| ≤ T := by
  obtain top | low := le_or_gt R r
  · simp [runningTotal_top v top, runningTotal_top v (top.trans r.le_succ)]
  have level : runningTotal v r - 2 * runningTotal v (r + 1) = tally (v ⟨r, low⟩) := by
    rw [runningTotal, runningTotal, mul_sum, ← sum_sub_distrib, Fintype.sum_eq_single (⟨r, low⟩ : Fin R)]
    · simp
    intro s other
    obtain below | above := Nat.lt_or_gt_of_ne (show s.val ≠ r from Fin.val_ne_of_ne other)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_left above.le, ite_eq_left (by omega), show s.val - r = s.val - (r + 1) + 1 by omega]; ring
  exact level ▸ abs_tally_le _

/-- A lead of more than `T`, for either side, is never lost. -/
theorem runningTotal_lead (r : ℕ) :
    (T < runningTotal v r → T < runningTotal v 0) ∧ (runningTotal v r < -T → runningTotal v 0 < -T) := by
  induction r with
  | zero => simp
  | succ r ih => have := abs_le.1 (runningTotal_step v r); omega

/-- The number in `[-3T, 3T]` with the same residue as the running total. -/
def reading (r : ℕ) : ℤ := (runningTotal v r : ZMod (6 * T + 1)).valMinAbs

theorem reading_eq {r : ℕ} (low : -(3 * T) ≤ runningTotal v r) (high : runningTotal v r ≤ 3 * T) :
    reading v r = runningTotal v r := (ZMod.valMinAbs_spec ..).2 ⟨rfl, by omega, by omega⟩

/-- Judging by residues, no level above `r` has decided the election. -/
def Undecided (r : ℕ) : Prop := ∀ s : Fin (R + 1), r < s.val → |reading v s| ≤ T

/-- Then the residue at level `r` tells the truth. -/
theorem Undecided.truthful {v : Fin R → Str T} {r : ℕ} (h : Undecided v r) : reading v r = runningTotal v r := by
  obtain top | low := le_or_gt R r
  · have := runningTotal_top v top
    exact reading_eq v (by omega) (by omega)
  have above := abs_le.1 (h ⟨r + 1, by omega⟩ r.lt_succ_self)
  rw [Undecided.truthful (r := r + 1) fun s lt => h s (by omega)] at above
  have := abs_le.1 (runningTotal_step v r)
  exact reading_eq v (by omega) (by omega)
termination_by R - r

/-- **The sign of the total from residues.** The first level that decides, or else the bottom one, has the last word. -/
theorem winner_eq_one_iff : winner v = 1 ↔
    ∃ r : Fin (R + 1), Undecided v r ∧ ((if r.val = 0 then 0 else T : ℕ) : ℤ) < reading v r := by
  classical
  rw [show winner v = 1 ↔ 0 < runningTotal v 0 by simp [winner, total_eq_runningTotal]]
  constructor
  · intro wins
    have top : Undecided v R := fun s lt => by omega
    obtain ⟨r, le, open_, first⟩ : ∃ r ≤ R, Undecided v r ∧ ∀ s < r, ¬Undecided v s :=
      ⟨Nat.find ⟨R, top⟩, Nat.find_min' _ top, Nat.find_spec _, fun _ => Nat.find_min _⟩
    refine ⟨⟨r, by omega⟩, open_, ?_⟩
    rw [open_.truthful]
    rcases r with _ | r
    · simpa using wins
    by_contra behind
    refine first r r.lt_succ_self fun s lt => (Nat.lt_or_eq_of_le lt).elim (open_ s) fun same => ?_
    have := runningTotal_lead v (r + 1)
    simp only [Nat.add_one_ne_zero, ite_false] at behind
    rw [← same, open_.truthful, abs_le]
    omega
  · rintro ⟨⟨r, _⟩, open_, ahead⟩
    have := runningTotal_lead v r
    simp only [Undecided.truthful (r := r) open_] at ahead
    split_ifs at ahead with bottom
    exacts [bottom ▸ ahead, by omega]

end RunningTotals

/-! ## The circuits -/

variable {α : Type} {e : α → Tree} {R T d : α → ℕ}

/-- Any easy test of the residue of a running total is in `TC⁰`. -/
theorem shallow_residue (r : α → ℕ) (test : α → ℤ → Prop) (hR : PTime e R := by ptime) (hT : PTime e T := by ptime)
    (hr : PTime e r := by ptime) (htest : PDec (ext e fun _ => ℤ) fun p => test p.1 p.2 := by ptime) :
    Shallow e .tc (fun a i (v : Fin (R a) → Str (T a)) => bit i v = 1)
      (fun a v => test a (reading v (r a))) d := by
  refine .congr (.sum_mod (m := fun a => 6 * T a + 1) (κ := fun a => Fin (R a) × Fin (T a)) (b := fun _ i v => v i.1 i.2)
    (fun a i b => (if r a ≤ i.1.val then ((2 : ℕ) : ZMod (6 * T a + 1)) ^ (i.1.val - r a) else 0) * (sign b : ℤ))
    (fun a z => test a z.valMinAbs) (by ptime) (by ptime) (by simp only [sign_eq_ite]; ptime) (by ptime) ?_)
    fun a v => ?_
  · exact .input
  · simp [reading, runningTotal, tally, Fintype.sum_prod_type, mul_sum]

/-- Counting the votes is in explicit `TC⁰`. -/
theorem shallow_winner (hR : PTime e R) (hT : PTime e T) :
    ShallowOnBits e .tc (fun a (v : Fin (R a) → Str (T a)) => winner v) d := by
  refine .congr (.any (by ptime) .wide (.and (.all (by ptime) .wide (.imp .const ?_)) ?_)) fun _ v => winner_eq_one_iff v
  · exact shallow_residue (e := ext (ext e fun a => Fin (R a + 1)) fun p => Fin (R p.1 + 1)) (fun p => p.2.val)
      fun p z => |z| ≤ T p.1.1
  · exact shallow_residue (e := ext e fun a => Fin (R a + 1)) (fun p => p.2.val)
      fun p z => ((if p.2.val = 0 then 0 else T p.1 : ℕ) : ℤ) < z

variable {R T : ℕ → ℕ} (hR : PTime enc R) (hT : PTime enc T)
include hR hT

/-- The weighted vote is one layer of parities, followed by the count. -/
theorem shallow_vote : ShallowOnBits enc .tc (fun N => uncurry (vote N (R N) (T N))) fun _ => 0 := by
  have parities : ShallowOnBits (ext enc fun N => Σ _ : Fin (R N), Σ _ : Fin (T N), Unit) .tc
      (fun p (q : (Fin (R p.1) → Fin (T p.1) → Str p.1) × Str p.1) => q.2 ⬝ᵥ q.1 p.2.1 p.2.2.1) fun _ => 0 :=
    .dotProduct (by decide) (by ptime) .wide .input .input
  exact (shallow_winner hR hT).comp (fun N (q : (Fin (R N) → Fin (T N) → Str N) × Str N) r t => q.2 ⬝ᵥ q.1 r t) (by ptime)
    parities

/-- **A weighted vote with polynomially many voters is in explicit `TC⁰`,** -/
theorem explicitTC0_vote : ExplicitTC0 fun N => uncurry (vote N (R N) (T N)) := (shallow_vote hR hT).explicitTC0 (by ptime)

/-- **and hence in explicit `NC¹`.** -/
theorem explicitNC1_vote : ExplicitNC1 fun N => uncurry (vote N (R N) (T N)) :=
  ((shallow_vote hR hT).log_depth (by ptime)).explicitNC1 (by ptime)

/-- **Polylogarithmically many votes are counted in explicit `AC⁰`,** since counting them takes depth `O(lg lg N)`. -/
theorem explicitAC0_winner : ExplicitAC0 fun N (v : Fin (R N.log2) → Str (T N.log2)) => winner v := by
  have short := ((shallow_winner hR hT).log_depth (by ptime)).pull (e' := enc) Nat.log2 (PTime.log2 .self)
  have votes : Listed enc fun N : ℕ => Idx (Fin (R N.log2) → Str (T N.log2)) :=
    Listed.pull (e := enc) (ι := fun l => Idx (Fin (R l) → Str (T l))) (by ptime) _ (PTime.log2 .self)
  refine (short.flatten votes (by ptime) ?_).explicitAC0 votes
  refine PBound.two_pow_of_le (n := fun N => N.log2 + 1)
    ((PTime.self.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge).mul (.const 2)) fun N => ?_
  obtain zero | pos := eq_or_ne N.log2 0
  · simp [zero]
  · exact (Nat.log2_self_le pos).trans (Nat.le_succ _)

end WeightedVote
