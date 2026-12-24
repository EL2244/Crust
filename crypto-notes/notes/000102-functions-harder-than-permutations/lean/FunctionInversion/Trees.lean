import FunctionInversion.Trees.Adaptive
import Shared.Cryptography.Ideal.Basic

/-!
# Decision trees, step by step

The proof cuts runs into segments and stops them early, and never looks at an output. So it describes a decision tree by
the set of points that it has queried after each number of steps.
-/

noncomputable section
namespace FunctionInversion
open Finset Cryptography

/-- A decision tree on functions from `U` to `Y`. Each step queries a new point, or is a dummy step. -/
structure Tree (U Y : Type) [DecidableEq U] where
  /-- The points queried in the first `i` steps on the function `f`. -/
  first (i : ℕ) (f : U → Y) : Finset U
  first_zero : ∀ f, first 0 f = ∅
  first_succ : ∀ i f, first (i + 1) f = first i f ∨ ∃ x, first (i + 1) f = insert x (first i f)
  /-- The next query is determined by the earlier answers. -/
  next_determined : ∀ i, DeterminedBy (first i) (first (i + 1))

namespace Tree
variable {U Y α : Type} [DecidableEq U] (T : Tree U Y) {i j : ℕ} {f g : U → Y} {x : U}

attribute [simp] first_zero

theorem first_mono (h : i ≤ j) (f : U → Y) : T.first i f ⊆ T.first j f :=
  monotone_nat_of_le_succ (f := (T.first · f)) (fun i => by obtain e | ⟨x, e⟩ := T.first_succ i f <;> simp [e]) h

theorem card_first (i : ℕ) (f : U → Y) : #(T.first i f) ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain e | ⟨x, e⟩ := T.first_succ i f <;> rw [e]
    exacts [Nat.le_succ_of_le ih, (card_insert_le _ _).trans (Nat.succ_le_succ ih)]

theorem card_first_sdiff (i j : ℕ) (f : U → Y) : #(T.first (i + j) f \ T.first i f) ≤ j := by
  rw [card_sdiff_of_subset (T.first_mono (Nat.le_add_right i j) f)]
  induction j with
  | zero => simp
  | succ j ih =>
    obtain e | ⟨x, e⟩ := T.first_succ (i + j) f <;> rw [← add_assoc, e]
    · omega
    · have := card_insert_le x (T.first (i + j) f)
      omega

theorem adaptive (i : ℕ) : Adaptive (T.first i) := by
  cases i with
  | zero => exact fun f g _ => by simp
  | succ i => exact (T.next_determined i).mono (T.first_mono i.le_succ)

/-- **Fact 4.1.** On functions that agree outside `V`, a tree makes the same queries up to and including its first query
in `V`. -/
theorem same_queries {V : Finset U} (agree : ∀ x, x ∉ V → g x = f x) (outside : Disjoint (T.first i f) V) :
    T.first (i + 1) g = T.first (i + 1) f :=
  T.next_determined i f g fun x hx => agree x (disjoint_left.1 outside hx)

/-! ## The query of one step -/

open Classical in
/-- The point queried at step `i`, counting from 0, or `none` at a dummy step. -/
def query (i : ℕ) (f : U → Y) : Option U :=
  if h : ∃ x, x ∈ T.first (i + 1) f ∧ x ∉ T.first i f then some h.choose else none

theorem query_eq_some : T.query i f = some x ↔ x ∈ T.first (i + 1) f ∧ x ∉ T.first i f := by
  unfold query
  split_ifs with h
  · have new := h.choose_spec
    generalize h.choose = z at new
    obtain e | ⟨w, e⟩ := T.first_succ i f <;> rw [e] at new ⊢
    · exact absurd new.1 new.2
    · simp only [mem_insert, Option.some.injEq] at new ⊢
      grind
  · exact iff_of_false (by simp) fun hx => h ⟨x, hx⟩

theorem query_determined (i : ℕ) : DeterminedBy (T.first i) (T.query i) := fun f g agree =>
  Option.ext fun x => by simp only [query_eq_some, T.next_determined i f g agree, T.adaptive i f g agree]

theorem mem_first : x ∈ T.first j f ↔ ∃ i < j, T.query i f = some x := by
  refine ⟨fun h => ?_, fun ⟨i, lt, h⟩ => T.first_mono lt f (T.query_eq_some.1 h).1⟩
  induction j with
  | zero => simp at h
  | succ j ih =>
    by_cases old : x ∈ T.first j f
    · obtain ⟨i, lt, hi⟩ := ih old
      exact ⟨i, Nat.lt_succ_of_lt lt, hi⟩
    · exact ⟨j, j.lt_succ_self, T.query_eq_some.2 ⟨h, old⟩⟩

/-- No point is queried twice. -/
theorem query_injective (hi : T.query i f = some x) (hj : T.query j f = some x) : i = j := by
  have := mt (fun lt => T.mem_first.2 ⟨i, lt, hi⟩) (T.query_eq_some.1 hj).2
  have := mt (fun lt => T.mem_first.2 ⟨j, lt, hj⟩) (T.query_eq_some.1 hi).2
  omega

/-! ## Making trees -/

/-- The tree that makes only dummy steps. -/
def idle : Tree U Y := ⟨fun _ _ => ∅, fun _ => rfl, fun _ _ => .inl rfl, fun _ _ _ _ => rfl⟩

@[simp] theorem first_idle : (idle : Tree U Y).first i f = ∅ := rfl

private theorem take_asked_congr (A : QueryAlg U Y α) (i : ℕ) (agree : ∀ x ∈ (A.asked f).take i, g x = f x) :
    (A.asked g).take (i + 1) = (A.asked f).take (i + 1) := by
  induction A generalizing i with
  | ret a => rfl
  | ask q next ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [QueryAlg.asked_ask, List.take_succ_cons, List.forall_mem_cons] at agree ⊢
      rw [agree.1, ih _ i agree.2]

/-- A query algorithm is a tree. A repeated query becomes a dummy step. -/
def ofAlg (A : QueryAlg U Y α) : Tree U Y where
  first i f := ((A.asked f).take i).toFinset
  first_zero f := by simp
  first_succ i f := by
    rw [List.take_add_one]
    cases (A.asked f)[i]? with
    | none => exact .inl (by simp)
    | some x => exact .inr ⟨x, by ext z; simp [or_comm]⟩
  next_determined i f g agree :=
    congrArg List.toFinset (take_asked_congr A i fun x hx => agree x (List.mem_toFinset.2 hx))

theorem first_ofAlg {A : QueryAlg U Y α} (h : A.AtMost i) (f : U → Y) : (ofAlg A).first i f = (A.asked f).toFinset :=
  congrArg List.toFinset (List.take_of_length_le (h.length_le f))

/-- The tree that makes the queries of `T`, but takes the answers from `ρ` where `ρ` has one. -/
def fix [Fintype U] (ρ : Assignment U Y) : Tree U Y where
  first i g := T.first i (ρ.extend g)
  first_zero _ := T.first_zero _
  first_succ i _ := T.first_succ i _
  next_determined i _ _ agree := T.next_determined i _ _ fun x hx => ρ.extend_congr fun _ => agree x hx

@[simp] theorem first_fix [Fintype U] (ρ : Assignment U Y) : (T.fix ρ).first i g = T.first i (ρ.extend g) := rfl

/-- Substitute the values of `ρ` into `T`, so that only free points are queried. -/
def restrict [Fintype U] (ρ : Assignment U Y) : Tree U Y where
  first i g := T.first i (ρ.extend g) \ ρ.domain
  first_zero _ := by simp
  first_succ i g := by
    obtain e | ⟨x, e⟩ := T.first_succ i (ρ.extend g) <;> rw [e]
    · exact .inl rfl
    · by_cases hx : x ∈ ρ.domain
      exacts [.inl (insert_sdiff_of_mem _ hx), .inr ⟨x, insert_sdiff_of_notMem _ hx⟩]
  next_determined i _ _ agree := congrArg (· \ ρ.domain) <|
    T.next_determined i _ _ fun x hx => ρ.extend_congr fun free => agree x (mem_sdiff.2 ⟨hx, free⟩)

@[simp] theorem first_restrict [Fintype U] (ρ : Assignment U Y) :
    (T.restrict ρ).first i g = T.first i (ρ.extend g) \ ρ.domain := rfl

/-! ## Stopping a tree -/

section
variable (bad : Finset U → Prop)

open Classical in
/-- The longest prefix of at most `i` steps that is not a bad set. -/
def safePrefix : ℕ → (U → Y) → Finset U
  | 0, _ => ∅
  | i + 1, f => if bad (T.first (i + 1) f) then safePrefix i f else T.first (i + 1) f

variable {bad}

theorem safePrefix_eq (h : ¬bad (T.first i f)) : T.safePrefix bad i f = T.first i f := by
  cases i <;> simp [safePrefix, h]

/-- The answers along the safe prefix show which prefixes are bad, up to and including the next step. -/
theorem bad_iff_of_agree (mono : Monotone bad) (agree : ∀ x ∈ T.safePrefix bad i f, g x = f x) :
    ∀ j ≤ i + 1, T.first j g = T.first j f ∨ bad (T.first j g) ∧ bad (T.first j f) := by
  have safe : ∀ i, (∀ x ∈ T.first i f, g x = f x) → ∀ j ≤ i + 1, T.first j g = T.first j f := fun i agree j le => by
    cases j with
    | zero => simp
    | succ j => exact T.next_determined j f g fun x hx => agree x (T.first_mono (by omega) f hx)
  induction i with
  | zero => exact fun j le => .inl (safe 0 (by simp) j le)
  | succ i ih =>
    intro j le
    by_cases stopped : bad (T.first (i + 1) f)
    · rw [safePrefix, ite_eq_left stopped] at agree
      rcases le_total j (i + 1) with early | late
      · exact ih agree j early
      · have stopped' : bad (T.first (i + 1) g) := (ih agree _ le_rfl).elim (fun e => e ▸ stopped) And.left
        exact .inr ⟨mono (T.first_mono late g) stopped', mono (T.first_mono late f) stopped⟩
    · exact .inl (safe _ (T.safePrefix_eq stopped ▸ agree) j le)

/-- The tree `T`, stopped just before the points that it has queried would form a bad set. -/
def stopBefore (bad : Finset U → Prop) (mono : Monotone bad) : Tree U Y where
  first := T.safePrefix bad
  first_zero _ := rfl
  first_succ i f := by
    by_cases stopped : bad (T.first (i + 1) f)
    · exact .inl (by rw [safePrefix, ite_eq_left stopped])
    · rw [T.safePrefix_eq stopped, T.safePrefix_eq (mt (mono (T.first_mono i.le_succ f)) stopped)]
      exact T.first_succ i f
  next_determined i f g agree := by
    have same : ∀ j ≤ i + 1, T.safePrefix bad j g = T.safePrefix bad j f := fun j le => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [safePrefix, safePrefix, ih (by omega)]
        obtain e | ⟨hg, hf⟩ := T.bad_iff_of_agree mono agree _ le
        · rw [e]
        · rw [ite_eq_left hg, ite_eq_left hf]
    exact same _ le_rfl

variable {mono : Monotone bad}

theorem stopBefore_eq (h : ¬bad (T.first i f)) : (T.stopBefore bad mono).first i f = T.first i f := T.safePrefix_eq h

theorem stopBefore_subset (i : ℕ) (f : U → Y) : (T.stopBefore bad mono).first i f ⊆ T.first i f := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [stopBefore, safePrefix]
    split_ifs
    exacts [ih.trans (T.first_mono i.le_succ f), Subset.refl _]

theorem not_bad_stopBefore (empty : ¬bad ∅) (i : ℕ) (f : U → Y) : ¬bad ((T.stopBefore bad mono).first i f) := by
  induction i with
  | zero => exact empty
  | succ i ih =>
    simp only [stopBefore, safePrefix]
    split_ifs with h
    exacts [ih, h]

theorem stopBefore_congr (same : ∀ j ≤ i, T.first j g = T.first j f) :
    (T.stopBefore bad mono).first i g = (T.stopBefore bad mono).first i f := by
  show T.safePrefix bad i g = T.safePrefix bad i f
  induction i with
  | zero => rfl
  | succ i ih => rw [safePrefix, safePrefix, same _ le_rfl, ih fun j le => same j (Nat.le_succ_of_le le)]

/-- A stopped tree knows whether it has been stopped. -/
theorem stopped_determined (mono : Monotone bad) (i : ℕ) :
    DeterminedBy ((T.stopBefore bad mono).first i) fun f => bad (T.first i f) := fun f g agree => by
  obtain e | ⟨hg, hf⟩ := T.bad_iff_of_agree mono agree i i.le_succ
  exacts [congrArg bad e, propext (iff_of_true hg hf)]

end

end Tree
end FunctionInversion
