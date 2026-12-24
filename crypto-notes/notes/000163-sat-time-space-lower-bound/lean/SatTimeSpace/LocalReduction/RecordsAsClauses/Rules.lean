import SatTimeSpace.LocalReduction.RecordsAsClauses.Words
/-!
# The clauses that make a unit obey one of its rules
-/
namespace SatTimeSpace.Formula

/-- The variable for "rule `r` of unit `u` holds". -/
def ruleVar (u r : ℕ) : ℕ := 4 * (u * 64 + r)

/-- The variable for "some rule of unit `u` from number `r` on holds". -/
def laterVar (u r : ℕ) : ℕ := 4 * (u * 64 + r) + 3

/-- Equation `e` of rule `r`, or a trivial one. -/
def equationAt (R : List (List Equation)) (r e : ℕ) : Equation := (R.getD r []).getD e (1, 0, 0)

/-- The clauses of unit `u`. Those with `k < w` say that rule `r` implies bit `k` of its equation
`e`. Those with `k = w` say that some rule holds, by a chain of short clauses. -/
def unitClause (w u r e : ℕ) (b : Bool) (k : ℕ) (R : List (List Equation)) : Clause :=
  if k = w then
    if b = true then ((true, laterVar u 0), (true, laterVar u 0), (true, laterVar u 0))
    else if r < R.length then ((false, laterVar u r), (true, ruleVar u r), (true, laterVar u (r + 1)))
    else ((false, laterVar u r), (false, laterVar u r), (false, laterVar u r))
  else ((false, ruleVar u r), literals w u (equationAt R r e) b k)

variable {w : ℕ} {val : ℕ → ℕ → ℕ} {v : ℕ → Bool} {R : List (List Equation)}

theorem equationAt_cases (R : List (List Equation)) (r e : ℕ) :
    equationAt R r e = (1, 0, 0) ∨ equationAt R r e ∈ R.getD r [] ∧ R.getD r [] ∈ R := by
  unfold equationAt; grind

theorem equationAt_ok (wellFormed : WellFormed w R) (r e : ℕ) : (equationAt R r e).Ok w := by
  rcases equationAt_cases R r e with trivial | ⟨mem, rule⟩
  · simp [trivial, Equation.Ok]
  · exact (wellFormed.2 _ rule).2 _ mem

theorem unitClause_sound (words : HoldsWords w val v) (wellFormed : WellFormed w R) (u : ℕ)
    (holds : ∀ r e b k, r < 64 → e < 32 → k ≤ w → (unitClause w u r e b k R).Holds v) :
    ∃ r ∈ R, ∀ q ∈ r, q.Holds val u := by
  have few := wellFormed.1
  have link (r b) (hr : r ≤ R.length) := holds r 0 b w (by omega) (by decide) le_rfl
  simp only [unitClause, ite_true] at link
  -- The chain has to stop at some rule.
  obtain ⟨r, hr, chosen⟩ : ∃ r < R.length, v (ruleVar u r) = true := by
    by_contra none
    have later (r) (hr : r ≤ R.length) : v (laterVar u r) = true := by
      induction r with
      | zero => simpa [Clause.Holds] using link 0 true hr
      | succ r ih =>
        have skipped : ¬ v (ruleVar u r) = true := fun chosen => none ⟨r, hr, chosen⟩
        simpa [Clause.Holds, Nat.lt_of_succ_le hr, ih (by omega), skipped] using link r false (by omega)
    simpa [Clause.Holds, later _ le_rfl] using link _ false le_rfl
  -- The other clauses enforce every bit of its equations.
  have rule := List.getElem_mem hr
  obtain ⟨short, ok⟩ := wellFormed.2 _ rule
  refine ⟨_, rule, fun q mem => (equation_iff words u (ok q mem)).2 fun b k hk => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.getElem_of_mem mem
  have clause := holds r e b k (by omega) (by omega) (by omega)
  rw [unitClause, ite_eq_right (by omega), equationAt, List.getD_eq_getElem _ _ hr,
    List.getD_eq_getElem _ _ he] at clause
  exact clause.resolve_left (by simp [chosen])

/-- What `ruleVar u r` stands for. -/
def RuleHolds (val : ℕ → ℕ → ℕ) (u : ℕ) (R : List (List Equation)) (r : ℕ) : Prop :=
  ∀ q ∈ R.getD r [], q.Holds val u

/-- What `laterVar u r` stands for. -/
def LaterHolds (val : ℕ → ℕ → ℕ) (u : ℕ) (R : List (List Equation)) (r : ℕ) : Prop :=
  ∃ r', r ≤ r' ∧ r' < R.length ∧ RuleHolds val u R r'

theorem unitClause_complete (words : HoldsWords w val v) (wellFormed : WellFormed w R) (u : ℕ)
    (rule : ∀ r < 64, (v (ruleVar u r) = true ↔ RuleHolds val u R r))
    (later : ∀ r < 64, (v (laterVar u r) = true ↔ LaterHolds val u R r))
    (obeys : ∃ r ∈ R, ∀ q ∈ r, q.Holds val u) {r k : ℕ} (e : ℕ) (b : Bool) (hr : r < 64)
    (hk : k ≤ w) : (unitClause w u r e b k R).Holds v := by
  have few := wellFormed.1
  unfold unitClause
  split
  · split
    · obtain ⟨_, mem, obeys⟩ := obeys
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
      exact .inl ((later 0 (by decide)).2 ⟨i, i.zero_le, hi, by rwa [RuleHolds, R.getD_eq_getElem _ hi]⟩)
    · cases someLater : v (laterVar u r)
      · split <;> exact .inl someLater
      obtain ⟨i, notBefore, hi, holds⟩ := (later r hr).1 someLater
      rw [ite_eq_left (by omega)]
      rcases Nat.eq_or_lt_of_le notBefore with rfl | after
      · exact .inr (.inl ((rule r hr).2 holds))
      · exact .inr (.inr ((later (r + 1) (by omega)).2 ⟨i, after, hi, holds⟩))
  · cases chosen : v (ruleVar u r)
    · exact .inl chosen
    refine .inr ((equation_iff words u (equationAt_ok wellFormed r e)).1 ?_ b k (by omega))
    rcases equationAt_cases R r e with trivial | ⟨mem, -⟩
    · simp [trivial, Equation.Holds]
    · exact (rule r hr).1 chosen _ mem

/-! ## The variables are in range -/

theorem bitVar_lt {M B u j k : ℕ} (hB : M * (8192 * (w + 1)) ≤ B) (hM : 0 < M) (hu : u ≤ M)
    (hj : j < 32) (hk : k ≤ w) : bitVar w u j k < B := by
  unfold bitVar
  grw [← hB, show u * 40 + j ≤ 72 * M by omega, hk]
  nlinarith

theorem unitClause_below {M n u r k : ℕ} (hR : WellFormed w R) (hB : M * (8192 * (w + 1)) ≤ 2 ^ n)
    (hu : u < M) (e : ℕ) (b : Bool) (hr : r < 64) (hk : k ≤ w) :
    (unitClause w u r e b k R).Below n := by
  have : M * 8192 ≤ 2 ^ n := le_trans (Nat.mul_le_mul_left M (by omega)) hB
  have rule : ruleVar u r < 2 ^ n := by unfold ruleVar; omega
  have later (r) (hr : r ≤ 64) : laterVar u r < 2 ^ n := by unfold laterVar; omega
  obtain ⟨_, _, _⟩ := equationAt_ok hR r e
  unfold unitClause literals
  split
  · split_ifs <;> and_intros <;> first | exact rule | exact later _ (by omega)
  · refine ⟨rule, ?_⟩
    split_ifs <;> and_intros <;> exact bitVar_lt hB (by omega) (by omega) (by omega) hk

end SatTimeSpace.Formula
