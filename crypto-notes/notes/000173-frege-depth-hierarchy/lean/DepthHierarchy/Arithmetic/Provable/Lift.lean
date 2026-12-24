import DepthHierarchy.Arithmetic.Provable.Ordering
/-!
# One more level of induction for each lift (Lemma 17.2)

Suppose that the oracle satisfies the lift, in a model of the theory. Induction along the chains shows that each table has
exactly one uncolored row, and that the values hidden in these rows satisfy the original clauses. A hidden value can be read
either as "some uncolored row holds 1" or as "every uncolored row holds 1", so it costs only one quantifier.
-/
namespace DepthHierarchy.Arithmetic.Provable
variable {M : Type} [Numbers M] {α : M → Prop} {a : M} {ch : Chain M}

def Uncolored (α : M → Prop) (a X r : M) : Prop := ∀ w < a, ¬α (color X r w)

def SomeUncolored (α : M → Prop) (a X : M) : Prop := ∃ r < rows a, Uncolored α a X r

def AtMostOneUncolored (α : M → Prop) (a X : M) : Prop :=
  ∀ r < rows a, ∀ s < rows a, Uncolored α a X r → Uncolored α a X s → r = s

/-- The table `X` has exactly one uncolored row. -/
structure OneUncolored (α : M → Prop) (a X : M) : Prop where
  some : SomeUncolored α a X
  unique : AtMostOneUncolored α a X

theorem oneUncolored_root (T : Induction 1 α) (pos : 0 < a) (sat : ∀ C, RootClause a C → ClauseTrue α C) :
    OneUncolored α a (tuple []) := by
  have first (r) (hr : r < rows a) (h : Uncolored α a (tuple []) r) : r = 0 := by
    obtain ⟨u, hu, w, hw, e⟩ := exists_remainder T pos r
    by_contra ne
    exact h w hw (by simpa [ne, clauseTrue_iff, isTrue_literal] using sat _ ⟨r, hr, w, hw, u, hu, w, hw, e, rfl⟩)
  refine ⟨⟨0, zero_le.trans_lt (lt_succ _), fun w hw => ?_⟩, fun r hr s hs h h' => by rw [first r hr h, first s hs h']⟩
  simpa [clauseTrue_iff, isTrue_literal] using
    sat _ ⟨0, zero_le.trans_lt (lt_succ _), w, hw, 0, le_rfl, 0, pos, by simp, rfl⟩

/-! ## Along a chain -/

theorem Chain.table_zero : ch.table a 0 = ch.source := by simp [Chain.table]

theorem Chain.table_last (pos : 0 < a) : ch.table a a = ch.target := by simp [Chain.table, pos.ne']

/-- What the clauses of a chain say. -/
structure Linked (α : M → Prop) (a : M) (ch : Chain M) : Prop where
  forward : ∀ i < a, ∀ r < rows a, ∃ s < rows a, α (matched ch i r s)
  backward : ∀ i < a, ∀ s < rows a, ∃ r < rows a, α (matched ch i r s)
  unique : ∀ i < a, ∀ r < rows a, ∀ s < rows a, ∀ s' < rows a, α (matched ch i r s) → α (matched ch i r s') → s = s'
  uncolored : ∀ i < a, ∀ r < rows a, ∀ s < rows a, α (matched ch i r s) →
    (Uncolored α a (ch.table a i) r ↔ Uncolored α a (ch.table a (i + 1)) s)

theorem linked (T : Induction 1 α) (sat : ∀ C, ChainClause a ch C → ClauseTrue α C) : Linked α a ch := by
  have partners (b i) (hi : i < a) (r) (hr : r < rows a) : ∃ s < rows a, α (partner ch i b r s) := by
    simpa [isTrue_literal] using unsplit T fun C hC => sat C ⟨i, hi, r, hr, b, .inl hC⟩
  refine ⟨partners true, partners false, fun i hi r hr s hs s' hs' h h' => ?_, fun i hi r hr s hs h => ?_⟩
  · by_contra ne
    simpa [clauseTrue_iff, isTrue_literal, partner, h, h'] using sat _ ⟨i, hi, r, hr, true, .inr (.inl ⟨s, hs, s', hs', ne, rfl⟩)⟩
  · refine forall₂_congr fun w hw => ?_
    have same b := sat _ ⟨i, hi, r, hr, b, .inr (.inr ⟨s, hs, w, hw, rfl⟩)⟩
    simp [clauseTrue_iff, isTrue_literal, h] at same
    tauto

namespace Linked
variable (L : Linked α a ch)
include L

theorem some_step (i : M) (hi : i < a) : SomeUncolored α a (ch.table a i) → SomeUncolored α a (ch.table a (i + 1)) := by
  rintro ⟨r, hr, h⟩
  obtain ⟨s, hs, m⟩ := L.forward i hi r hr
  exact ⟨s, hs, (L.uncolored i hi r hr s hs m).1 h⟩

theorem unique_step (i : M) (hi : i < a) (ih : AtMostOneUncolored α a (ch.table a i)) :
    AtMostOneUncolored α a (ch.table a (i + 1)) := by
  intro s hs s' hs' h h'
  obtain ⟨r, hr, m⟩ := L.backward i hi s hs
  obtain ⟨r', hr', m'⟩ := L.backward i hi s' hs'
  obtain rfl := ih r hr r' hr' ((L.uncolored i hi r hr s hs m).2 h) ((L.uncolored i hi r' hr' s' hs' m').2 h')
  exact L.unique i hi r hr s hs s' hs' m m'

/-- Existence passes along the chain by Σᵇ₂(α) induction, and uniqueness by Πᵇ₂(α) induction. -/
theorem oneUncolored (T : Induction 2 α) (pos : 0 < a) (h : OneUncolored α a ch.source) : OneUncolored α a ch.target := by
  rw [← Chain.table_zero (a := a)] at h
  rw [← Chain.table_last pos]
  constructor
  · refine sigma_induction_to T (fun _ _ α v i => SomeUncolored α (v 0) (Chain.table ⟨v 1, v 2, v 3⟩ (v 0) i))
      ![a, ch.name, ch.source, ch.target] (fun _ _ _ => ?_) h.some L.some_step
    simp only [SomeUncolored, Uncolored, Chain.table, color, rows]
    definable
  · refine pi_induction_to T (fun _ _ α v i => AtMostOneUncolored α (v 0) (Chain.table ⟨v 1, v 2, v 3⟩ (v 0) i))
      ![a, ch.name, ch.source, ch.target] (fun _ _ _ => ?_) h.unique L.unique_step
    simp only [AtMostOneUncolored, Uncolored, Chain.table, color, rows]
    definable

end Linked

/-! ## The hidden values -/

theorem isTrue_holds_false (c : Fin 3 → M) (j : Fin 3) (i r : M) :
    IsTrue α (holds c j i r false) ↔ ¬IsTrue α (holds c j i r true) := by
  unfold holds
  split_ifs <;> simp [isTrue_literal]

/-- In table `i` of the chain of `(c, j)`, some uncolored row holds 0. -/
def HidesZero (α : M → Prop) (a : M) (c : Fin 3 → M) (j : Fin 3) (i : M) : Prop :=
  ∃ r < rows a, Uncolored α a ((clauseChain c j).table a i) r ∧ ¬IsTrue α (holds c j i r true)

theorem HidesZero.last {c : Fin 3 → M} {j : Fin 3} (h : HidesZero α a c j 0) (T : Induction 2 α)
    (L : Linked α a (clauseChain c j)) (sat : ∀ C, ValueClause a c j C → ClauseTrue α C) : HidesZero α a c j a := by
  have step (i) (hi : i < a) : HidesZero α a c j i → HidesZero α a c j (i + 1) := by
    rintro ⟨r, hr, h, zero⟩
    obtain ⟨s, hs, m⟩ := L.forward i hi r hr
    refine ⟨s, hs, (L.uncolored i hi r hr s hs m).1 h, ?_⟩
    simpa [clauseTrue_iff, isTrue_literal, isTrue_holds_false, m, zero] using sat _ ⟨i, hi, r, hr, s, hs, false, rfl⟩
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, c = ![x, y, z] := ⟨c 0, c 1, c 2, (triple_entries c).symm⟩
  refine sigma_induction_to T (fun _ _ α v i => HidesZero α (v 0) ![v 1, v 2, v 3] j i) ![a, x, y, z] (fun _ _ _ => ?_) h step
  simp only [HidesZero, Uncolored, Chain.table, clauseChain, color, rows, holds, value]
  definable

/-- The hidden value of the variable `y`: some uncolored row of its table holds 1. -/
def hidden (η : Family) (α : M → Prop) (a y : M) : Prop :=
  y ≤ η.bound a ∧ ∃ r < rows a, Uncolored α a (tuple [y]) r ∧ α (value y r)

variable {η : Family}

theorem hidden_iff {y r : M} (hy : y ≤ η.bound a) (one : OneUncolored α a (tuple [y])) (hr : r < rows a)
    (h : Uncolored α a (tuple [y]) r) : hidden η α a y ↔ α (value y r) :=
  ⟨fun ⟨_, s, hs, h', v⟩ => one.unique s hs r hr h' h ▸ v, fun v => ⟨hy, r, hr, h, v⟩⟩

/-- "Some uncolored row holds 1" is Σᵇ₂(α), "every uncolored row holds 1" is Πᵇ₂(α), and they are equivalent. -/
theorem deltaTwo_hidden (one : ∀ y ≤ η.bound a, OneUncolored α a (tuple [y])) : DeltaTwo α a (hidden η α a) := by
  rintro (_ | _) n t
  · obtain ⟨ψ, hψ, e⟩ : Definable (n := n + 1) 2 false fun _ _ α v => let y := eval (fun k => v k.succ) t
        y ≤ η.bound (v 0) ∧ ∀ r < rows (v 0), Uncolored α (v 0) (tuple [y]) r → α (value y r) := by
      simp only [Uncolored, color, value, rows]
      definable
      all_goals exact likeTerm_eval t _
    refine ⟨ψ, hψ, fun v => (e M α _).trans ⟨?_, fun H => ⟨H.1, fun r hr h => (hidden_iff H.1 (one _ H.1) hr h).1 H⟩⟩⟩
    rintro ⟨hy, all⟩
    obtain ⟨r, hr, h⟩ := (one _ hy).some
    exact ⟨hy, r, hr, h, all r hr h⟩
  · obtain ⟨ψ, hψ, e⟩ : Definable (n := n + 1) 2 true fun _ _ α v => hidden η α (v 0) (eval (fun k => v k.succ) t) := by
      simp only [hidden, Uncolored, color, value, rows]
      definable
      all_goals exact likeTerm_eval t _
    exact ⟨ψ, hψ, fun v => e M α _⟩

/-- **Lemma 17.2.** -/
theorem Refutes.lift {i : ℕ} (refutes : Refutes (i + 1) η) : Refutes (i + 2) η.lift := by
  intro M _ α T a pos sat
  have T₁ : Induction 1 α := T.mono (by omega)
  have T₂ : Induction 2 α := T.mono (by omega)
  have root := oneUncolored_root T₁ pos fun C hC => sat C (.inl hC)
  have one (y) (hy : y ≤ η.bound a) : OneUncolored α a (tuple [y]) :=
    (linked T₁ fun C hC => sat C (.inr (.inl ⟨y, hy, hC⟩))).oneUncolored T₂ pos root
  -- With the hidden values as its oracle, `M` is a model of the next weaker theory. It remains to see that they satisfy `η`.
  refine refutes M (hidden η α a) ((deltaTwo_hidden one).induction T) a pos fun c hc => ?_
  by_contra false_clause
  have small (j) : half (c j) ≤ η.bound a := (half_le _).trans (η.le_bound hc j)
  have L (j) : Linked α a (clauseChain c j) := linked T₁ fun C hC => sat C (.inr (.inr (η.some hc (.inr ⟨j, .inl hC⟩))))
  -- Each of the three chains carries a 0 into the uncolored row of the table of `c`.
  obtain ⟨⟨r, hr, uncolored⟩, unique⟩ := (L 0).oneUncolored T₂ pos (one _ (small 0))
  have zero (j) : ¬IsTrue α (holds c j a r true) := by
    have start : HidesZero α a c j 0 := by
      obtain ⟨s, hs, h⟩ := (one _ (small j)).some
      refine ⟨s, hs, by rwa [Chain.table_zero], fun H => false_clause (clauseTrue_of_isTrue j ?_)⟩
      rw [IsTrue, hidden_iff (small j) (one _ (small j)) hs h]
      rw [holds, ite_eq_left rfl] at H
      split_ifs at H with even <;> rw [isTrue_literal] at H
      exacts [iff_of_false (by simpa using H) (not_not.2 even), iff_of_true (by simpa using H) even]
    obtain ⟨s, hs, h, zero⟩ := start.last T₂ (L j) fun C hC => sat C (.inr (.inr (η.some hc (.inr ⟨j, .inr hC⟩))))
    rw [Chain.table_last pos] at h
    rwa [unique r hr s hs uncolored h]
  obtain h | h | h := sat _ (.inr (.inr (η.some hc (.inl ⟨r, hr, rfl⟩))))
  exacts [zero 0 h, zero 1 h, zero 2 h]

end DepthHierarchy.Arithmetic.Provable
