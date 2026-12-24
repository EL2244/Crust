import SixRounds.Six.Time.Tables

/-!
# The running time: extending the table, and the checks

The table is capped at `M` entries, and each attempt adds one chain to those that have been found. So the state of every loop
stays of polynomial size, whatever the cipher answers.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

/-! ## A table never grows beyond `M` entries -/

section
variable {K W : Type} [DecidableEq K] [DecidableEq W] [AddCommGroup W] {M B : ℕ} {T : Table K (Formal W M)} (le : M ≤ B)
include le

theorem put_fits (h : T.length ≤ B) (p y) : (put T p y).length ≤ B := by
  unfold put
  split
  · exact h
  · rw [List.length_append, List.length_singleton]
    omega

theorem fill_fits (h : T.length ≤ B) (e j) : (fill e T j).length ≤ B := by
  unfold fill
  cases trace T e.1 j <;> cases trace T e.1 (j + 1) <;> first | exact h | exact put_fits le h _ _

theorem complete_fits (h : T.length ≤ B) (e) : (complete e T).length ≤ B :=
  List.foldlRecOn (motive := fun T => List.length T ≤ B) _ _ h fun _ h _ _ => fill_fits le h _ _

theorem completeAll_fits {T : Table K W} (h : T.length ≤ B) (found : List (Equation K W)) :
    (found.foldr complete (mapTable (Formal.const (M := M)) T)).length ≤ B := by
  induction found with
  | nil => simpa [mapTable] using h
  | cons e found ih => exact complete_fits le ih e

theorem grow_fits (h : T.length ≤ B) (i : ℕ) : (grow^[i] T).length ≤ B := by
  refine Function.Iterate.rec (fun T : Table K (Formal W M) => T.length ≤ B) h (fun T h => ?_) i
  unfold grow
  cases List.find? _ (required T)
  exacts [h, put_fits le h _ _]

theorem attempt_fits {T : Table K W} (h : T.length ≤ B) (found z) : (attempt M T found z).length ≤ B :=
  grow_fits le (put_fits le (completeAll_fits le h found) _ _) _

end

universe u
variable {α : Type u} {e : α → Tree} {K W : α → Type} [∀ a, Coded (K a)] [∀ a, Coded (W a)] {M : α → ℕ} {j : α → ℕ}

theorem bounded_side (bK : Bounded e K) (bW : Bounded e W) : Bounded e fun a => Side (K a) (W a) :=
  ((Bounded.const Bool).prod (bK.prod (bW.prod bW))).of_codes (fun _ s => (s.forward, s.key, s.outer, s.inner)) fun _ _ => rfl

@[ptime] theorem ptime_const {w : ∀ a, W a} (hM : PTime e M) (hw : PTime e w) :
    PTime e fun a => (Formal.const (w a) : Formal (W a) (M a)) := by
  unfold Formal.const
  ptime

variable [∀ a, DecidableEq (W a)] [∀ a, AddCommGroup (W a)]

@[ptime] theorem pquery_firstSuccess {ts : ∀ a, List (Check (K a) (W a))} (h : PTime e ts) :
    PQuery e fun a => firstSuccess (ts a) := by
  refine (PQuery.loop (L := fun a m (ts : List (Check (K a) (W a))) => firstSuccess (ts.take m))
    (fun _ ts => ts.head?.elim (.ret (.inr none)) fun t => .ask t.1.query fun y =>
      if Accepts t (t.1.opposite y) then .ret (.inr (some (t.1, t.1.opposite y))) else .ret (.inl ts.tail))
    (fun a _ s => s.Sublist (ts a)) ?_ (fun _ => .refl _) ?_ ((smallIf_sublist h).mono fun _ _ ⟨_, _, h⟩ => h) h.length h
    (by unfold Accepts; ptime) (.ret .none)).congr fun a => by rw [List.take_length]
  · rintro a m (_ | ⟨t, ts⟩)
    · rfl
    · refine congrArg (QueryAlg.ask _) (funext fun y => ?_)
      dsimp only
      split <;> rfl
  · rintro a - (_ | ⟨t, s⟩) s' f sub run
    · cases run
    · simp only [List.head?_cons, Option.elim_some, QueryAlg.run_ask] at run
      split at run <;> cases run
      exact (List.sublist_cons_self _ _).trans sub

variable [∀ a, DecidableEq (K a)] {T : ∀ a, Table (K a) (Formal (W a) (M a))}

@[ptime] theorem ptime_put {p : ∀ a, Point (K a) (Formal (W a) (M a))} {y : ∀ a, Option (Formal (W a) (M a))} (hW : PAdd e W)
    (hM : PTime e M) (hT : PTime e T) (hp : PTime e p) (hy : PTime e y) : PTime e fun a => put (T a) (p a) (y a) := by
  unfold put Formal.var
  ptime

@[ptime] theorem ptime_grow (hW : PAdd e W) (hM : PTime e M) (hT : PTime e T) : PTime e fun a => grow (T a) := by
  unfold grow
  ptime

@[ptime] theorem ptime_trace {c : ∀ a, Side (K a) (W a)} (bW : Bounded e W) (hW : PAdd e W) (hM : PTime e M) (hT : PTime e T)
    (hc : PTime e c) (hj : PTime e j) : PTime e fun a => trace (T a) (c a) (j a) :=
  (PTime.recurrence (σ := fun a j => (trace (T a) (c a) j, trace (T a) (c a) (j + 1)))
    (f := fun a j s => (s.2, s.1.bind fun x => s.2.bind fun y =>
      ((T a).lookup (nthRound (c a).forward (j + 1), (c a).key, y)).map (x + ·)))
    (by ptime) (fun _ _ _ => rfl) hj (by simp only [trace]; ptime) (by ptime)).fst

variable (bK : Bounded e K) (bW : Bounded e W) (hW : PAdd e W) (hM : PTime e M)
include bK bW hW hM

@[ptime] theorem ptime_complete {c : ∀ a, Equation (K a) (W a)} (hc : PTime e c) (hT : PTime e T) :
    PTime e fun a => complete (c a) (T a) :=
  PTime.foldl_of_invariant (fun a _ T' => T'.length ≤ M a + (T a).length)
    ((SmallIf.length_le (n := fun a => M a + (T a).length) (by ptime) (by ptime)).mono fun _ _ ⟨_, _, h⟩ => h)
    (fun _ => Nat.le_add_left _ _) (fun _ _ _ _ _ h => fill_fits (Nat.le_add_right _ _) h _ _) (.const _) hT
    (by unfold fill; ptime)

variable {T : ∀ a, Table (K a) (W a)} {z : ∀ a, Point (K a) (W a)} {found : ∀ a, List (Equation (K a) (W a))}

@[ptime] theorem ptime_attempt (hT : PTime e T) (hf : PTime e found) (hz : PTime e z) :
    PTime e fun a => attempt (M a) (T a) (found a) (z a) := by
  have small : SmallIf e fun a (T' : Table (K a) (Formal (W a) (M a))) => T'.length ≤ M a + (T a).length :=
    .length_le (by ptime) (by ptime)
  have fits (a) := completeAll_fits (Nat.le_add_right (M a) _) (Nat.le_add_left (T a).length _)
  have start : PTime e fun a => (found a).foldr complete (mapTable (Formal.const (M := M a)) (T a)) :=
    PTime.listRecursion (σ := fun a found => found.foldr complete (mapTable .const (T a))) (fun _ c _ => complete c)
      (fun _ _ _ => rfl) small (fun a s _ => fits a s) hf (by simp only [List.foldr_nil, mapTable, Point.map, Point.input]; ptime)
      (by ptime)
  exact PTime.iterate_of_invariant small
    (fun a i _ => grow_fits (Nat.le_add_right _ _) (put_fits (Nat.le_add_right _ _) (fits a _) _ _) i) (by ptime) hM
    (by unfold Point.map Point.input; ptime)

@[ptime] theorem pquery_search (hT : PTime e T) (hz : PTime e z) (hj : PTime e j) (hf : PTime e found) :
    PQuery e fun a => search (M a) (T a) (z a) (j a) (found a) := by
  refine PQuery.loop (L := fun a => search (M a) (T a) (z a))
    (fun a found => (firstSuccess ((checks (attempt (M a) (T a) found (z a))).filter fun t => ∀ c ∈ found, c.1 ≠ t.1)).map
      fun o => o.elim (.inr found) fun c => .inl (c :: found))
    (fun a i s => s.length ≤ (found a).length + i) (fun a m s => ?_) (fun _ => le_rfl) (fun a i s s' f le run => ?_)
    ((SmallIf.length_le (n := fun a => (found a).length + j a) (by ptime)
      ((bounded_side bK bW).prod (bounded_side bK bW))).mono fun _ _ ⟨_, _, _⟩ => by omega) hj hf (by ptime) (.ret .var)
  · rw [search, QueryAlg.map, QueryAlg.bind_assoc]
    exact congrArg _ (funext fun o => by cases o <;> rfl)
  · rw [QueryAlg.run_map] at run
    generalize QueryAlg.run f _ = o at run
    cases o <;> cases run
    exact Nat.succ_le_succ le

end SixRounds.Six
