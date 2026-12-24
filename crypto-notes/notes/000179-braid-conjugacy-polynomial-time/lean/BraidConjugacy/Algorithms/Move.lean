import BraidConjugacy.Loops.Size

/-!
# Moving one peg to the end of the row

A loop that starts by passing over a peg gets simpler when that peg is carried to the end of the row, in the direction
in which the loop passes it. This file computes what such a move does to letters and to runs of letters.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {lo hi i j k t : ℕ} {e : Bool} {a l : Letter} {r : Word}

/-- The path that leads from the gap before peg `k` to one end of the row, over all the pegs on its way. -/
def run (lo hi k : ℕ) (rightwards : Bool) : Word := cond rightwards (aroundWord k hi) (invRev (aroundWord lo k))

/-- The word is a run in the row `lo, …, hi - 1`. -/
def IsRun (lo hi : ℕ) (r : Word) : Prop := ∃ k e, lo ≤ k ∧ k ≤ hi ∧ r = run lo hi k e

/-- The gap in which a letter starts. -/
def gap (l : Letter) : ℕ := cond l.2 l.1 (l.1 + 1)

/-- The braid that carries the peg of the letter `a` to the end of the row to which `a` points. -/
def move (lo hi : ℕ) (a : Letter) : Word := run lo (hi - 1) a.1 a.2

/-- After the move, the gaps that the peg has passed are reached through the letter `a`. -/
def detour (a : Letter) (k : ℕ) : F := if a.1 < k ↔ a.2 then mk [a] else 1

/-! ## Runs -/

theorem le_gap (l : Letter) : l.1 ≤ gap l := by unfold gap; cases l.2 <;> simp

theorem gap_le (l : Letter) : gap l ≤ l.1 + 1 := by unfold gap; cases l.2 <;> simp

theorem aroundWord_eq_cons (h : lo < hi) : aroundWord lo hi = (lo, true) :: aroundWord (lo + 1) hi := by
  rw [aroundWord, show hi - lo = hi - (lo + 1) + 1 by omega]
  rfl

theorem aroundWord_eq_concat (h : lo ≤ hi) : aroundWord lo (hi + 1) = aroundWord lo hi ++ [(hi, true)] := by
  rw [aroundWord, show hi + 1 - lo = hi - lo + 1 by omega, List.range'_concat]
  simp [aroundWord, h]

theorem mk_run (h : lo ≤ k) (h' : k ≤ hi) : mk (run lo hi k e) = (around lo k)⁻¹ * cond e (around lo hi) 1 := by
  cases e
  · exact (mul_one _).symm
  · rw [Bool.cond_true, ← around_mul_around h h', inv_mul_cancel_left]
    rfl

theorem IsRun.toWord_mk (h : IsRun lo hi r) : (mk r : F).toWord = r := by
  obtain ⟨k, _ | _, -, -, rfl⟩ := h
  · exact (toWord_inv (around lo k)).trans (congrArg invRev toWord_around)
  · exact toWord_around

theorem IsRun.length_le (h : IsRun lo hi r) : r.length ≤ hi := by
  obtain ⟨k, _ | _, -, _, rfl⟩ := h <;> simp [run] <;> omega

/-- A run is determined by its first letter, and the rest of it is a run. -/
theorem IsRun.of_cons (h : IsRun lo hi (l :: r)) :
    l :: r = run lo hi (gap l) l.2 ∧ lo ≤ l.1 ∧ l.1 < hi ∧ IsRun lo hi r := by
  obtain ⟨k, e, h₁, h₂, eq⟩ := h
  have len := congrArg List.length eq
  cases e <;> simp [run] at len
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have eq' := eq
    rw [run, Bool.cond_false, aroundWord_eq_concat (by omega), invRev_concat] at eq'
    obtain ⟨rfl, tail⟩ := List.cons.inj eq'
    exact ⟨eq, by simp; omega, h₂, k, false, by omega, by omega, tail⟩
  · obtain ⟨rfl, tail⟩ := List.cons.inj (eq.trans (aroundWord_eq_cons (by omega)))
    exact ⟨eq, h₁, by simp; omega, k + 1, true, by omega, by omega, tail⟩

/-! ## The effect of a move -/

theorem onStrands_move (h : lo ≤ a.1) (h' : a.1 < hi) : OnStrands lo hi (move lo hi a) := by
  obtain ⟨j, _ | _⟩ := a
  · exact onStrands_invRev.2 fun l hl => by have := mem_aroundWord.1 hl; omega
  · exact fun l hl => by have := mem_aroundWord.1 hl; omega

theorem length_move_le (h : a.1 < hi) : (move lo hi a).length ≤ hi := by
  obtain ⟨j, _ | _⟩ := a <;> simp [move, run] <;> omega

/-- The braid `σⱼ ⋯ σₜ₋₁` takes the peg at `t` to `j`. -/
theorem cycle_smul_of (h : j ≤ t) (i : ℕ) : braid (aroundWord j t) • (of i : F) =
    if i = t then of j else if j ≤ i ∧ i < t then of j * of (i + 1) * (of j)⁻¹ else of i := by
  induction t, h using Nat.le_induction generalizing i with
  | base =>
    rw [show aroundWord j j = [] by simp [aroundWord], braid_nil, one_smul]
    split_ifs with h <;> first | rfl | omega | rw [h]
  | succ t h ih =>
    rw [aroundWord_eq_concat h, braid_append, mul_smul, braid_cons, braid_nil, mul_one, Bool.cond_true, σ_smul_of]
    by_cases h₁ : i = t
    · simp [h₁, smul_mul', smul_inv', ih, h]
    by_cases h₂ : i = t + 1
    · simp [h₂, ih]
    simp only [h₁, h₂, ite_false, ih, show i < t + 1 ↔ i < t by omega]

/-- What the same braid does to the round loops. -/
theorem cycle_smul_around (h : lo ≤ j) (ht : j ≤ t) (hk : lo ≤ k) : braid (aroundWord j t) • around lo k =
    if j ≤ k ∧ k ≤ t then around lo (k + 1) * (of j)⁻¹ else around lo k := by
  induction k, hk using Nat.le_induction with
  | base =>
    split_ifs
    · obtain rfl : j = lo := by omega
      simp
    · simp
  | succ k hk ih =>
    rw [around_succ (by omega : lo ≤ k + 1), around_succ hk, smul_mul', ih, cycle_smul_of ht, around_succ hk]
    split_ifs <;> first | omega | (simp [mul_assoc]; done) | skip
    obtain rfl : j = k + 1 := by omega
    simp

/-- In the new position of the pegs, each letter is still a letter, reached by a detour. -/
theorem exists_move_smul_letter (h : lo ≤ a.1) (h' : a.1 < hi) (hl : lo ≤ l.1) (hl' : l.1 < hi) :
    ∃ l', braid (move lo hi a) • mk [l'] = detour a (gap l) * mk [l] * (detour a (gap l))⁻¹ := by
  suffices ∃ i, braid (move lo hi a) • of i = detour a (gap l) * of l.1 * (detour a (gap l))⁻¹ by
    obtain ⟨i, eq⟩ := this
    refine ⟨(i, l.2), ?_⟩
    rw [mk_letter, mk_letter l]
    cases l.2 <;> simp [smul_inv', eq, mul_assoc]
  have near := And.intro (le_gap l) (gap_le l)
  generalize gap l = k at near
  generalize l.1 = i at hl hl' near
  obtain ⟨j, _ | _⟩ := a <;> simp only [move, run, Bool.cond_true, Bool.cond_false, detour, mk_letter] at h h' ⊢
  · have first : (braid (aroundWord lo j))⁻¹ • (of lo : F) = of j := by simp [inv_smul_eq_iff, cycle_smul_of h]
    simp only [braid_invRev]
    rcases lt_trichotomy i j with lt | rfl | lt
    · refine ⟨i + 1, inv_smul_eq_iff.2 ?_⟩
      simp [show ¬j < k by omega, smul_mul', smul_inv', cycle_smul_of h, lt.ne, lt, hl, mul_assoc]
    · exact ⟨lo, by rw [first]; split <;> simp⟩
    · exact ⟨i, inv_smul_eq_iff.2 (by simp [show j < k by omega, cycle_smul_of h, lt.ne', lt.asymm])⟩
  · have ht : j ≤ hi - 1 := by omega
    rcases lt_trichotomy i j with lt | rfl | lt
    · exact ⟨i, by simp [show ¬j < k by omega, cycle_smul_of ht, show i ≠ hi - 1 by omega, show ¬j ≤ i by omega]⟩
    · exact ⟨hi - 1, by rw [cycle_smul_of ht, ite_eq_left rfl]; split <;> simp⟩
    · refine ⟨i - 1, ?_⟩
      rw [cycle_smul_of ht, ite_eq_right (by omega), ite_eq_left (by omega), show i - 1 + 1 = i by omega]
      simp [show j < k by omega]

/-- Likewise each run is still a run. -/
theorem exists_move_smul_run (h : lo ≤ a.1) (h' : a.1 < hi) (hk : lo ≤ k) (hk' : k ≤ hi) (e : Bool) :
    ∃ r, IsRun lo hi r ∧ braid (move lo hi a) • mk r = detour a k * mk (run lo hi k e) := by
  suffices ∃ k', lo ≤ k' ∧ k' ≤ hi ∧ braid (move lo hi a) • around lo k' = around lo k * (detour a k)⁻¹ by
    obtain ⟨k', h₁, h₂, eq⟩ := this
    refine ⟨_, ⟨k', e, h₁, h₂, rfl⟩, ?_⟩
    rw [mk_run h₁ h₂, mk_run hk hk', smul_mul', smul_inv', eq]
    cases e <;> simp [smul_around (onStrands_move h h').mem le_rfl le_rfl, mul_assoc]
  obtain ⟨j, _ | _⟩ := a <;> simp only [move, run, Bool.cond_true, Bool.cond_false, detour, mk_letter] at h h' ⊢ <;>
    by_cases lt : j < k
  · exact ⟨k, hk, hk', by simp [lt, inv_smul_eq_iff, cycle_smul_around le_rfl h hk, show ¬k ≤ j by omega]⟩
  · refine ⟨k + 1, by omega, by omega, ?_⟩
    rw [braid_invRev, inv_smul_eq_iff]
    simp [lt, smul_mul', cycle_smul_around le_rfl h hk, cycle_smul_of h, hk, show k ≤ j by omega]
  · refine ⟨k - 1, by omega, by omega, ?_⟩
    rw [cycle_smul_around h (by omega) (by omega), ite_eq_left (by omega), show k - 1 + 1 = k by omega]
    simp [lt]
  · refine ⟨k, hk, hk', ?_⟩
    rw [cycle_smul_around h (by omega) hk]
    split
    · obtain rfl : k = j := by omega
      simp [around_succ hk]
    · simp [lt]

end BraidConjugacy
