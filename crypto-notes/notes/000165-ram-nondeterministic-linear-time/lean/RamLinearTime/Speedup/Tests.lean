import RamLinearTime.Programming.Transcript

/-!
# Catching a false transcript (Section 6.3)

A transcript has a row for each step of a computation. If each row also names the last step to access its cell, then a false
transcript is always exposed by just two of its rows. `PairTest` has all the paper's conditions but (b), which `Verifier.Test` adds.
-/

namespace RamLinearTime

/-- What a transcript claims about one step. -/
structure Row where
  /-- The state before the step. -/
  state : ℕ
  /-- The value that the step finds in its cell. -/
  value : ℕ
  /-- `i + 1` if step `i` left that value, and 0 if it is the initial content. -/
  stamp : ℕ

namespace Automaton

variable (A : Automaton)

/-- The test of the row `r` of step `i` against the row `r'` of step `j`. -/
def PairTest (i j : ℕ) (r r' : Row) : Prop :=
  -- The states follow one another.
  (j = 0 → r'.state = 0) ∧ (j = i + 1 → r'.state = A.next i r.state r.value) ∧
  -- The value comes from where the stamp says.
  (r'.stamp = 0 → r'.value = 0) ∧
  (r'.stamp = i + 1 → A.address i r.state = A.address j r'.state ∧ r'.value = A.store i r.state r.value) ∧
  -- The stamp is in the past, and no access to the cell is more recent.
  r'.stamp ≤ j ∧ (i < j ∧ A.address i r.state = A.address j r'.state → i < r'.stamp)

/-- All pairs of the rows `0, …, t` pass the test. -/
def Passes (row : ℕ → Row) (t : ℕ) : Prop := ∀ i ≤ t, ∀ j ≤ t, A.PairTest i j (row i) (row j)

/-- **Soundness** (for Lemma 6.5). A transcript that passes ends in the true state. -/
theorem Passes.eq_state {A : Automaton} {row : ℕ → Row} {t : ℕ} (h : A.Passes row t) : (row t).state = A.state t := by
  let cell (i : ℕ) := A.address i (row i).state
  have source (j) (lt : j < t) : (row j).stamp = 0 ∧ (row j).value = 0 ∨
      ∃ i < j, (row j).stamp = i + 1 ∧ cell i = cell j ∧ (row j).value = A.store i (row i).state (row i).value := by
    obtain ⟨-, -, initial, -, past, -⟩ := h j lt.le j lt.le
    rcases eq : (row j).stamp with _ | i
    · exact .inl ⟨rfl, initial eq⟩
    · exact .inr ⟨i, by omega, rfl, (h i (by omega) j lt.le).2.2.2.1 eq⟩
  refine Consistent.eq_state (s := fun i => (row i).state) (v := fun i => (row i).value)
    { start := (h 0 t.zero_le 0 t.zero_le).1 rfl
      step := fun i lt => (h i lt.le (i + 1) lt).2.1 rfl
      first := fun j lt first => ?_
      link := fun j lt i link => ?_ }
  · obtain ⟨-, zero⟩ | ⟨i, earlier, -, same, -⟩ := source j lt
    exacts [zero, absurd same (first i earlier)]
  · have recent : i < (row j).stamp := (h i (link.1.trans lt).le j lt.le).2.2.2.2.2 ⟨link.1, link.2.1.symm⟩
    obtain ⟨zero, -⟩ | ⟨i', earlier, stamp, same, value⟩ := source j lt
    · omega
    obtain rfl : i' = i := le_antisymm (not_lt.1 fun later => link.2.2 i' later earlier (same.trans link.2.1)) (by omega)
    exact value

/-! ## The honest transcript

The stamps come for free if the automaton writes the time into each cell, above the value. -/

/-- The automaton `A`, whose values are less than `B`, stamping the cells during its first `t` steps. -/
def stamped (B t : ℕ) : Automaton where
  address := A.address
  store i s v := A.store i s (v % B) + B * min (i + 1) t
  next i s v := A.next i s (v % B)

def honestRow (B t i : ℕ) : Row := ⟨(A.stamped B t).state i, (A.stamped B t).found i % B, (A.stamped B t).found i / B⟩

variable {A} {B t : ℕ}

theorem Below.stamped (h : A.Below B) (t : ℕ) : (A.stamped B t).Below (B + B * t) where
  address _ _ := Nat.lt_add_right _ (h.address ..)
  store _ _ _ := Nat.add_lt_add_of_lt_of_le (h.store ..) (Nat.mul_le_mul_left _ (min_le_right ..))
  next _ _ _ := Nat.lt_add_right _ (h.next ..)

/-- **Completeness** (for Lemma 6.4). The honest transcript passes. -/
theorem Below.passes_honestRow (h : A.Below B) (t : ℕ) : A.Passes (A.honestRow B t) t := by
  intro i _ j le
  refine ⟨fun eq => by subst eq; rfl, fun eq => by subst eq; rfl, ?_⟩
  have cell (k : ℕ) : A.address k ((A.stamped B t).state k) = (A.stamped B t).cell k := rfl
  simp only [honestRow, cell]
  by_cases earlier : ∃ k < j, (A.stamped B t).cell k = (A.stamped B t).cell j
  · obtain ⟨_, earlier, same⟩ := earlier
    obtain ⟨k, -, link⟩ := exists_link earlier same
    have found : (A.stamped B t).found j = A.store k ((A.stamped B t).state k) ((A.stamped B t).found k % B) + B * (k + 1) := by
      rw [found_of_link _ link, ← min_eq_left (show k + 1 ≤ t from link.1.trans_le le)]
      rfl
    rw [found, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ h.pos, Nat.mod_eq_of_lt (h.store ..), Nat.div_eq_of_lt (h.store ..)]
    clear found
    grind [Link]
  · rw [found_of_first _ fun k lt eq => earlier ⟨k, lt, eq⟩, Nat.zero_div]
    exact ⟨fun _ => Nat.zero_mod _, nofun, j.zero_le, fun same => absurd ⟨i, same⟩ earlier⟩

end Automaton

/-! ## All this takes constant time -/

namespace ConstTime

variable {α : Type} {C : ConstTime α} {A : α → Automaton}

@[const_time_rule] theorem Steps.stamped {B t : α → ℕ} (hA : C.Steps A) (hB : C.Num B) (ht : C.Num t) :
    C.Steps fun a => (A a).stamped (B a) (t a) := by
  constructor <;> dsimp only [Automaton.stamped] <;> const_time

/-- The row is at hand. -/
protected structure Row (C : ConstTime α) (r : α → Row) : Prop where
  state : C.Num fun a => (r a).state
  value : C.Num fun a => (r a).value
  stamp : C.Num fun a => (r a).stamp

attribute [const_time_rule] Row.state Row.value Row.stamp

@[const_time_rule] theorem Steps.pairTest {i j : α → ℕ} {r r' : α → Row} (hA : C.Steps A) (hi : C.Num i) (hj : C.Num j)
    (hr : C.Row r) (hr' : C.Row r') : C.Test fun a => (A a).PairTest (i a) (j a) (r a) (r' a) := by
  unfold Automaton.PairTest
  const_time

end ConstTime

end RamLinearTime
