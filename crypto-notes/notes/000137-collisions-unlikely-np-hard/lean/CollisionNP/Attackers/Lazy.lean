import CollisionNP.Definitions
import Shared.Probability.Basic

/-!
# Drawing a random function lazily

An attacker is a fixed function, and Sam answers every query afresh. The two meet in a random function with independent
values: an algorithm sees the same thing if each value is drawn when it is first asked for, and is then remembered.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

variable {α Q A : Type}

open Classical in
/-- The random function whose values on `S` are independent, with the laws `ν q`, and which is `O₀` elsewhere. -/
def randomOn (ν : Q → Law A) (S : Finset Q) (O₀ : Q → A) : Law (Q → A) :=
  (Law.pi fun q : S => ν q).map (Function.updateFinset O₀ S)

section
variable {ν : Q → Law A} {S : Finset Q} {O₀ O : Q → A} {q : Q}

theorem eq_of_mem_support_randomOn (h : O ∈ (randomOn ν S O₀).support) (hq : q ∉ S) : O q = O₀ q := by
  obtain ⟨f, -, rfl⟩ := Law.mem_support_map.1 h
  exact dite_eq_right hq

theorem randomOn_map_apply (hq : q ∈ S) : (randomOn ν S O₀).map (· q) = ν q := by
  simp only [randomOn, Law.map_map, Function.updateFinset, dite_eq_left hq]
  exact Law.pi_map_apply (fun q : S => ν q) ⟨q, hq⟩

theorem randomOn_map_comp {ι : Type} [Finite ι] {q : ι → Q} (distinct : Function.Injective q) (hq : ∀ i, q i ∈ S) :
    (randomOn ν S O₀).map (fun O i => O (q i)) = Law.pi fun i => ν (q i) := by
  simp only [randomOn, Law.map_map, Function.updateFinset, dite_eq_left (hq _)]
  exact Law.pi_map_comp (fun q : S => ν q) (e := fun i => ⟨q i, hq i⟩) fun i j h => distinct (congrArg Subtype.val h)

/-- Drawing one value again does not change the law of the function. -/
theorem ex_randomOn_update [DecidableEq Q] (hq : q ∈ S) (φ : (Q → A) → ℝ) :
    (randomOn ν S O₀).ex φ = (randomOn ν S O₀).ex fun O => (ν q).ex fun b => φ (Function.update O q b) := by
  refine (Law.ex_pi_update (fun q : S => ν q) ⟨q, hq⟩ _).trans <|
    Law.ex_congr _ fun f => Law.ex_congr _ fun b => congrArg φ (funext fun q' => ?_)
  by_cases same : q' = q
  · subst same
    simp [Function.updateFinset, hq]
  · by_cases h : q' ∈ S <;> simp [Function.updateFinset, same, h]

end

variable [DecidableEq Q]

/-- The earlier answer to the next query, if it has been asked before. -/
def recalled (ask : List A → Q) (history : List A) : Option A :=
  ((List.range history.length).find? fun j => ask (history.take j) = ask history).bind (history[·]?)

/-- The next answer: a fresh sample, unless the query has been asked before. -/
def lazily (ν : Q → Law A) (ask : List A → Q) (history : List A) : Law A :=
  (ν (ask history)).map fun b => (recalled ask history).getD b

theorem mem_support_lazily {ν : Q → Law A} {ask : List A → Q} {history : List A} {b : A}
    (h : b ∈ (lazily ν ask history).support) : b ∈ history ∨ b ∈ (ν (ask history)).support := by
  obtain ⟨b, fresh, rfl⟩ := Law.mem_support_map.1 h
  cases memory : recalled ask history with
  | none => exact .inr fresh
  | some old =>
    obtain ⟨j, -, entry⟩ := Option.bind_eq_some_iff.1 memory
    exact .inl (List.mem_of_getElem? entry)

variable (M : OracleAlgorithm α Q A Bool) (x : α) {O : Q → A} {k : ℕ} {l : List A}

omit [DecidableEq Q] in
/-- A list is the history of a run exactly if each entry answers the query that the earlier ones lead to. -/
theorem answers_eq_iff :
    M.answers O x k = l ↔ l.length = k ∧ ∀ j < k, l[j]? = some (O (M.query x (l.take j))) := by
  induction k generalizing l with
  | zero => simp [OracleAlgorithm.answers, eq_comm (b := l)]
  | succ k ih =>
    rw [OracleAlgorithm.answers]
    constructor
    · rintro rfl
      obtain ⟨length, entry⟩ := ih.1 rfl
      refine ⟨by simp [length], fun j hj => ?_⟩
      rw [List.take_append_of_le_length (by omega)]
      obtain lt | rfl := (Nat.le_of_lt_succ hj).lt_or_eq
      · rw [List.getElem?_append_left (by omega), entry j lt]
      · simp [length, List.take_of_length_le length.le]
    · rintro ⟨length, entry⟩
      have before : M.answers O x k = l.take k := ih.2 ⟨by simp [length], fun j hj => by
        rw [List.getElem?_take_of_lt hj, List.take_take, Nat.min_eq_left hj.le, entry j (by omega)]⟩
      have whole := List.take_add_one (l := l) (i := k)
      rw [List.take_of_length_le length.le, entry k k.lt_succ_self] at whole
      rw [before]
      exact whole.symm

theorem eq_of_recalled {b : A} (run : M.answers O x k = l) (old : recalled (M.query x) l = some b) :
    O (M.query x l) = b := by
  obtain ⟨length, entry⟩ := (answers_eq_iff M x).1 run
  obtain ⟨j, found, hb⟩ := Option.bind_eq_some_iff.1 old
  have same : M.query x (l.take j) = M.query x l := by simpa using List.find?_some found
  rw [entry j (length ▸ List.mem_range.1 (List.mem_of_find?_eq_some found)), same] at hb
  exact Option.some.inj hb

/-- The run so far does not depend on the value at a new query. -/
theorem answers_update_iff (new : recalled (M.query x) l = none) (b : A) :
    M.answers (Function.update O (M.query x l) b) x k = l ↔ M.answers O x k = l := by
  have unasked (j : ℕ) (hj : j < l.length) : M.query x (l.take j) ≠ M.query x l := by
    cases found : (List.range l.length).find? fun j => M.query x (l.take j) = M.query x l with
    | none => simpa using List.find?_eq_none.1 found j (List.mem_range.2 hj)
    | some i => simp [recalled, found, List.mem_range.1 (List.mem_of_find?_eq_some found)] at new
  simp only [answers_eq_iff]
  exact and_congr_right fun length => forall₂_congr fun j hj => by rw [Function.update_of_ne (unasked j (by omega))]

/-- Two means are equal if they are equal on each event `X = y`. -/
theorem ex_eq_of_fibers {Ω Y : Type} [DecidableEq Y] {μ : Law Ω} (X : Ω → Y) {f g : Y → Ω → ℝ}
    (h : ∀ y, (μ.ex fun ω => if X ω = y then f y ω else 0) = μ.ex fun ω => if X ω = y then g y ω else 0) :
    (μ.ex fun ω => f (X ω) ω) = μ.ex fun ω => g (X ω) ω := by
  have split (f : Y → Ω → ℝ) :
      (μ.ex fun ω => f (X ω) ω) = ∑ y ∈ μ.support.image X, μ.ex fun ω => if X ω = y then f y ω else 0 := by
    rw [← Law.ex_sum]
    exact μ.ex_congr_support fun ω hω => by rw [sum_ite_eq, ite_eq_left (mem_image_of_mem X hω)]
  simp only [split f, split g, h]

/-- **Lazy sampling.** -/
theorem process_lazily (ν : Q → Law A) {S : Finset Q} (O₀ : Q → A) (asks : ∀ l : List A, l.length < k → M.query x l ∈ S) :
    process (lazily ν (M.query x)) k = (randomOn ν S O₀).map fun O => M.answers O x k := by
  classical
  induction k with
  | zero => exact (Law.map_const _ []).symm
  | succ k ih =>
    refine Law.ext' fun φ => ?_
    simp only [process, ih fun l h => asks l (by omega), lazily, OracleAlgorithm.answers, Law.bind_eq, Law.pure_eq,
      Law.ex_bind, Law.ex_map, Law.ex_pure]
    refine ex_eq_of_fibers (μ := randomOn ν S O₀) (fun O => M.answers O x k)
      (f := fun l _ => (ν (M.query x l)).ex fun b => φ (l ++ [(recalled (M.query x) l).getD b]))
      (g := fun l O => φ (l ++ [O (M.query x l)])) fun l => ?_
    by_cases length : l.length = k
    · cases memory : recalled (M.query x) l with
      | some b =>
        refine Law.ex_congr _ fun O => ?_
        split_ifs with run
        exacts [by simp [eq_of_recalled M x run memory], rfl]
      | none =>
        refine .symm <| (ex_randomOn_update (asks l (by omega)) _).trans <| Law.ex_congr _ fun O => ?_
        by_cases run : M.answers O x k = l <;> simp [answers_update_iff M x memory, run]
    · simp [answers_eq_iff, length]

end CollisionNP
