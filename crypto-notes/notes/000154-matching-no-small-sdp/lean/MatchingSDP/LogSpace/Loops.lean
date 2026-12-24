import MatchingSDP.LogSpace.CounterPrograms
import Shared.LinearAlgebra.Growth

/-!
# Nested loops take logarithmic space

What is built from its variables by addition, subtraction, printing and `for` loops is computed by a counter program
with polynomially many increments. A Turing machine therefore prints it in logarithmic space (`Printable.logSpace`).
-/

namespace MatchingSDP.LogSpace

open Complexity Function Finset Shared

namespace CounterProgram

variable {p : CounterProgram} {s s₁ s₂ s₃ : ℕ → ℕ} {w w' : List Bool} {k l T T' : ℕ}

theorem Runs.congr (run : Runs p s s₁ w T) (before : ∀ k, s k = s₂ k) (after : ∀ k, s₁ k = s₃ k) (output : w = w')
    (le : T ≤ T') : Runs p s₂ s₃ w' T' :=
  funext before ▸ funext after ▸ output ▸ run.mono le

/-- Count counter `k` down to zero, and run `p` after each decrement. -/
def times (k : ℕ) (p : CounterProgram) : CounterProgram := loop k (seq (dec k) p)

/-- The rule for a loop whose round `i` leads from `state i` to `state (i + 1)` and prints `out i`. -/
theorem runs_times (N : ℕ) (state : ℕ → ℕ → ℕ) (out : ℕ → List Bool) (counter : ∀ i, state i k = N - i)
    (round : ∀ i < N, Runs p (update (state i) k (N - i - 1)) (state (i + 1)) (out i) T) :
    Runs (times k p) (state 0) (state N) ((List.range N).flatMap out) (N * T) := by
  induction N generalizing state out with
  | zero => exact (Runs.done (counter 0)).mono (Nat.zero_le _)
  | succ N ih =>
    have rest := ih (fun i => state (i + 1)) (fun i => out (i + 1)) (by simp [counter])
      fun i hi => by simpa using round (i + 1) (by omega)
    have first := (Runs.dec k).seq (counter 0 ▸ round 0 N.succ_pos)
    exact (Runs.again (by simp [counter]) first rest).congr (fun _ => rfl) (fun _ => rfl)
      (by simp [List.range_succ_eq_map, List.flatMap_map]) (by linarith)

/-- Add counter `k` to counter `l`, and clear it. -/
theorem runs_times_inc (ne : k ≠ l) : Runs (times k (inc l)) s (update (update s k 0) l (s l + s k)) [] (s k) := by
  refine (runs_times (T := 1) (s k) (fun i => update (update s k (s k - i)) l (s l + i)) (fun _ => []) ?_
    fun i _ => (Runs.inc l).congr (fun _ => rfl) ?_ rfl le_rfl).congr ?_ ?_ (by simp) (by simp) <;> grind

/-- Subtract counter `k` from counter `l`, and clear it. -/
theorem runs_times_dec (ne : k ≠ l) : Runs (times k (dec l)) s (update (update s k 0) l (s l - s k)) [] 0 := by
  refine (runs_times (T := 0) (s k) (fun i => update (update s k (s k - i)) l (s l - i)) (fun _ => []) ?_
    fun i _ => (Runs.dec l).congr (fun _ => rfl) ?_ rfl le_rfl).congr ?_ ?_ (by simp) (by simp) <;> grind

end CounterProgram

/-- The values of the variables in scope. The `head` is the index of the innermost loop, and the `tail` has the
variables outside that loop. -/
abbrev Env := Stream' ℕ

/-- A counter program adds `f v` to a counter `t` and prints `w v`, with a number of increments that is polynomial in
the variables `v`. It finds variable `k` in the counter `place.get k` below `t`, and borrows the empty counters above
`t`. -/
def Computed (f : Env → ℕ) (w : Env → List Bool) : Prop :=
  ∀ (place : Stream' ℕ) (t : ℕ), (∀ k, place.get k < t) → ∃ (p : CounterProgram) (cost : ℕ → ℕ), PolyBounded cost ∧
    ∀ (s : ℕ → ℕ) (v : Env) (m : ℕ), (∀ k, s (place.get k) = v.get k) → (∀ k > t, s k = 0) → (∀ k, v.get k ≤ m) →
      p.Runs s (update s t (s t + f v)) (w v) (cost m)

namespace Computed

open CounterProgram

variable {f g : Env → ℕ} {w w' : Env → List Bool}

theorem skip : Computed (fun _ => 0) fun _ => [] := fun _ _ _ =>
  ⟨.skip, _, .const 0, fun _ _ _ _ _ _ => by simpa using Runs.skip⟩

theorem one : Computed (fun _ => 1) fun _ => [] := fun _ t _ => ⟨inc t, _, .const 1, fun _ _ _ _ _ _ => .inc t⟩

theorem print (b : Bool) : Computed (fun _ => 0) fun _ => [b] := fun _ _ _ =>
  ⟨.print b, _, .const 0, fun _ _ _ _ _ _ => by simpa using Runs.print b⟩

/-- A variable is counted down into two counters, and restored from the second. -/
theorem head : Computed Stream'.head fun _ => [] := fun place t below => by
  refine ⟨.seq (times (place.get 0) (.seq (inc t) (inc (t + 1)))) (times (t + 1) (inc (place.get 0))), fun m => 3 * m,
    by fun_prop, fun s v m holds empty small => ?_⟩
  have := below 0; have := holds 0; have := small 0
  have copy := runs_times (k := place.get 0) (T := 2) (v.get 0)
    (fun i => update (update (update s (place.get 0) (v.get 0 - i)) t (s t + i)) (t + 1) i) (fun _ => []) (by grind)
    fun i _ => ((Runs.inc t).seq (.inc (t + 1))).congr (fun _ => rfl) (by grind) rfl le_rfl
  refine (copy.seq (runs_times_inc (by omega))).congr ?_ ?_ (by simp) ?_ <;> grind

theorem tail (h : Computed f w) : Computed (fun v => f v.tail) fun v => w v.tail := fun place t below =>
  let ⟨p, cost, poly, run⟩ := h place.tail t fun _ => below _
  ⟨p, cost, poly, fun s v m holds empty small => run s v.tail m (fun _ => holds _) empty fun _ => small _⟩

theorem seq (hf : Computed f w) (hg : Computed g w') : Computed (fun v => f v + g v) fun v => w v ++ w' v := by
  intro place t below
  obtain ⟨p, cost, poly, run⟩ := hf place t below
  obtain ⟨q, cost', poly', run'⟩ := hg place t below
  refine ⟨.seq p q, _, poly.add poly', fun s v m holds empty small => ?_⟩
  refine ((run s v m holds empty small).seq (run' _ v m ?_ ?_ small)).congr ?_ ?_ rfl le_rfl <;> grind

/-- The two numbers go to the counters `t + 1` and `t + 2`, which are counted down together. -/
theorem sub (hf : Computed f fun _ => []) (hg : Computed g fun _ => []) :
    Computed (fun v => f v - g v) fun _ => [] := by
  intro place t below
  obtain ⟨p, cost, poly, run⟩ := hf place (t + 1) (by grind)
  obtain ⟨q, cost', poly', run'⟩ := hg place (t + 2) (by grind)
  refine ⟨.seq p <| .seq q <| .seq (times (t + 2) (dec (t + 1))) (times (t + 1) (inc t)), _, (poly.add poly').add poly,
    fun s v m holds empty small => ?_⟩
  have first := run s v m holds (by grind) small
  have := first.le (t + 1)
  refine (first.seq <| (run' _ v m ?_ ?_ small).seq <| (runs_times_dec (by omega)).seq
    (runs_times_inc (by omega))).congr ?_ ?_ rfl ?_ <;> grind

attribute [local grind =] Stream'.get_zero_cons Stream'.get_succ_cons in
/-- A `for` loop counts the remaining rounds in `t + 1`, its index in `t + 2`, and its sum in `t + 3`. -/
theorem loop (hf : Computed f fun _ => []) (hg : Computed g w) :
    Computed (fun v => ∑ i ∈ range (f v), g (v.cons i)) fun v => (List.range (f v)).flatMap fun i => w (v.cons i) := by
  intro place t below
  obtain ⟨p, cost, poly, run⟩ := hf place (t + 1) (by grind)
  obtain ⟨q, cost', poly', run'⟩ := hg (place.cons (t + 2)) (t + 3) (by rintro (_ | k) <;> grind)
  refine ⟨.seq p <| .seq (times (t + 1) (.seq q (inc (t + 2)))) <|
      .seq (times (t + 3) (inc t)) (times (t + 2) (dec (t + 1))),
    fun m => cost m + 2 * (cost m * (cost' (m + cost m) + 1)),
    poly.add ((PolyBounded.const 2).mul (poly.mul (poly'.comp (PolyBounded.id.add poly)).succ)),
    fun s v m holds empty small => ?_⟩
  have first := run s v m holds (by grind) small
  have rounds : f v ≤ cost m := by simpa using first.le (t + 1)
  let state (i : ℕ) := update (update (update s (t + 1) (f v - i)) (t + 2) i) (t + 3) (∑ j ∈ range i, g (v.cons j))
  have round (i : ℕ) (hi : i < f v) : (q.seq (inc (t + 2))).Runs (update (state i) (t + 1) (f v - i - 1))
      (state (i + 1)) (w (v.cons i)) (cost' (m + cost m) + 1) := by
    simp only [state, sum_range_succ]
    refine ((run' _ (v.cons i) _ ?_ (by grind) ?_).seq (.inc _)).congr (fun _ => rfl) (by grind) (by simp) le_rfl <;>
      rintro (_ | k) <;> grind
  have all := runs_times (f v) state _ (by grind) round
  have := all.le (t + 3)
  have := Nat.mul_le_mul_right (cost' (m + cost m) + 1) rounds
  simp only [state, sum_range_zero] at *
  refine (first.seq <| (all.congr ?_ (fun _ => rfl) rfl le_rfl).seq <| (runs_times_inc (by omega)).seq
    (runs_times_dec (by omega))).congr (fun _ => rfl) ?_ (by simp) ?_ <;> grind

end Computed

/-- A string that is printed by nested loops. -/
structure Printable (w : Env → List Bool) : Prop where
  computed : Computed (fun _ => 0) w

/-- A function of a unary number whose code is printed by nested loops is computable in logarithmic space. -/
theorem Printable.logSpace {β : ℕ → Type} [∀ n, Coded (β n)] {f : ∀ n, β n}
    (h : Printable fun v => encode (f v.head)) : LogSpace f := by
  obtain ⟨p, cost, poly, run⟩ := h.computed (fun _ => 0) 1 fun _ => Nat.one_pos
  obtain ⟨M, hM⟩ := p.exists_machine
  obtain ⟨c, hc⟩ := polyBounded_iff_le_pow.1 (PolyBounded.id.add poly).succ
  have small (n : ℕ) : n + cost n < 2 ^ (c * (codeLength n).log2 + c) := by
    have : n + 2 ≤ 2 ^ ((codeLength n).log2 + 1) :=
      Nat.lt_of_le_of_lt (by grind [codeLength, length_encode]) Nat.lt_log2_self
    rw [← Nat.mul_succ, pow_mul']
    exact (hc n).trans (Nat.pow_le_pow_left this c)
  choose time outputs space using fun n =>
    hM n _ _ _ _ (run (CounterProgram.start n) (fun _ => n) n (fun _ => rfl) (fun _ pos => update_of_ne (by omega) ..)
      fun _ => le_rfl) (small n)
  exact ⟨M, time, c, outputs, space⟩

end MatchingSDP.LogSpace
