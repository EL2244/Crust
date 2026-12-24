import MonotoneMatching.LowerBound
import MonotoneMatching.Circuits.Building
import Shared.Complexity.Boolean.Compose

/-!
# A test of the model of circuits

The circuits of the paper have unbounded fan-in, and their input gates are counted. The monotone circuits of the shared library,
`InSize .monotone`, have fan-in two, and their inputs and constants are free. Each kind simulates the other, and the lower bound
for matching holds for both.
-/

namespace MonotoneMatching

open Complexity (InSize MapInSize Source GateSet Circuit)

variable {ι : Type} {f : (ι → Bool) → Bool}

/-- **A circuit of the shared library is a monotone circuit,** with one more gate for each variable and each constant. -/
theorem exists_circuit_of_inSize [Fintype ι] {s : ℕ} (h : InSize .monotone f s) :
    ∃ C : MonotoneCircuit ι, (∀ x, C.Accepts {i | x i} ↔ f x) ∧ C.size ≤ s + Fintype.card ι + 2 := by
  classical
  obtain ⟨D, gates, small, computes⟩ := h
  obtain ⟨C, decides, size⟩ := exists_circuit_of_gates (ι := ι) (G := Source ι D.size)
    (gate := fun
      | .input i => .input i
      | .const b => if b then .and ∅ else .or ∅
      | .gate j => if D.gate j = .and 2 then .and (Set.range (D.arg j)) else .or (Set.range (D.arg j)))
    (rank := fun | .gate j => j + 1 | _ => 0)
    (value := fun X w => D.wire (fun i => decide (i ∈ X)) w)
    (output := D.out ())
    (acyclic := by
      rintro (i | b | j) w child
      · cases child
      · cases b <;> cases child
      · obtain ⟨a, ha⟩ : w ∈ Set.range (D.arg j) := by dsimp only at child; split_ifs at child <;> exact child
        cases w with
        | gate i => exact Nat.succ_lt_succ (D.acyclic j a i ha)
        | _ => exact Nat.succ_pos _)
    (consistent := by
      rintro X (i | b | j)
      · simp
      · cases b <;> simp
      have all (g : Complexity.Gate) (h : g = .and 2) (y) : g.fn y ↔ ∀ a, y a := by subst h; exact @decide_eq_true_iff _ (_)
      have any (g : Complexity.Gate) (h : g = .or 2) (y) : g.fn y ↔ ∃ a, y a := by subst h; exact @decide_eq_true_iff _ (_)
      rw [show D.wire _ (.gate j) = _ from D.value_eq _ j]
      by_cases isAnd : D.gate j = .and 2
      · simp only [ite_eq_left isAnd, all _ isAnd, Gate.GivesOne, Set.forall_mem_range]
      · simp only [ite_eq_right isAnd, any _ ((gates j).resolve_left isAnd), Gate.GivesOne, Set.exists_range_iff])
  refine ⟨C, fun x => (decides _).trans ?_, by rw [size, Source.card]; omega⟩
  rw [← show D.eval x () = f x from congrFun₂ computes x (), D.eval_eq]
  simp

/-- An AND or an OR of `k` variables takes at most `k` gates of fan-in two. -/
theorem inSize_and_or :
    ∀ k : ℕ, InSize .monotone (Complexity.Gate.and k).fn k ∧ InSize .monotone (Complexity.Gate.or k).fn k
  | 0 => ⟨(InSize.const true).congr fun _ => by simp [Complexity.Gate.and],
      (InSize.const false).congr fun _ => by simp [Complexity.Gate.or]⟩
  | k + 1 => by
    have single {g : Complexity.Gate} (h : GateSet.monotone g) : InSize .monotone g.fn 1 := (Complexity.InSizeDepth.gate h).size
    have first_rest {rest : (Fin k → Bool) → Bool} (h : InSize .monotone rest k) :
        MapInSize .monotone (fun x : Fin (k + 1) → Bool => ![x 0, rest fun i => x i.succ]) k :=
      ((MapInSize.sumElim (h.rename Fin.succ) (InSize.input (s := 0) 0)).reindex ![.inr (), .inl ()]).congr fun _ a => by
        fin_cases a <;> rfl
    obtain ⟨and, or⟩ := inSize_and_or k
    exact ⟨((single (.inl rfl)).comp (first_rest and)).congr fun x => by simp [Complexity.Gate.and, Fin.forall_fin_succ],
      ((single (.inr rfl)).comp (first_rest or)).congr fun x => by simp [Complexity.Gate.or, Fin.exists_fin_succ]⟩

/-- **A monotone circuit of size `s` becomes a circuit of the shared library with `s²` gates.** -/
theorem MonotoneCircuit.inSize (C : MonotoneCircuit ι) (computes : ∀ x, C.Accepts {i | x i} ↔ f x) :
    InSize .monotone f (C.size * C.size) := by
  classical
  have : Nonempty (Fin C.size) := ⟨C.output⟩
  let value (x : ι → Bool) (g : Fin C.size) : Bool := C.Fires {i | x i} g
  -- Every gate is an AND or an OR of exactly `s` wires, some of which are constant.
  have wide (g : Fin C.size) : ∃ (gate : Complexity.Gate) (arg : Fin gate.arity → ι ⊕ Bool ⊕ Fin C.size),
      InSize .monotone gate.fn C.size ∧ (∀ a g', arg a = .inr (.inr g') → g' ∈ (C.gate g).children) ∧
      ∀ x, value x g = gate.fn fun a => (arg a).elim x (Sum.elim id (value x)) := by
    cases h : C.gate g with
    | input i =>
      exact ⟨.and C.size, fun _ => .inl i, (inSize_and_or _).1, nofun, fun x => decide_eq_decide.2 <|
        (fires_input h).trans (forall_const (Fin C.size)).symm⟩
    | and s =>
      refine ⟨.and C.size, fun (a : Fin C.size) => .inr (if a ∈ s then .inr a else .inl true), (inSize_and_or _).1,
        by grind [Gate.children], fun x => decide_eq_decide.2 ((fires_and h).trans (forall_congr' fun a => ?_))⟩
      by_cases child : a ∈ s <;> simp [child, value]
    | or s =>
      refine ⟨.or C.size, fun (a : Fin C.size) => .inr (if a ∈ s then .inr a else .inl false), (inSize_and_or _).2,
        by grind [Gate.children], fun x => decide_eq_decide.2 ((fires_or h).trans (exists_congr fun a => ?_))⟩
      by_cases child : a ∈ s <;> simp [child, value]
  choose gate arg narrow child consistent using wide
  obtain ⟨D, number, size, gates, -, -, eval⟩ := Circuit.exists_of_graph gate arg (fun _ : Unit => .inr (.inr C.output)) Fin.val
    (fun g a g' h => C.acyclic g g' (child g a g' h)) value fun x g => consistent g x
  refine MapInSize.change_gates (B := fun g => InSize .monotone g.fn C.size)
    ⟨D, fun j => gates j ▸ narrow _, by simp [size], eval.trans (funext₂ fun x _ => ?_)⟩ fun _ h => h
  exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (computes x))

open Classical in
/-- **Theorem 1.1 for the circuits of the shared library.** -/
theorem matching_lower_bound_inSize : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s,
    InSize .monotone (fun x : Fin n × Fin n → Bool => decide (HasPerfectMatching {e | x e})) s →
      (2 : ℝ) ^ (c * n) - (n * n + 2) ≤ s := by
  obtain ⟨c, hc, n₀, hard⟩ := matching_lower_bound
  refine ⟨c, hc, n₀, fun n hn s h => ?_⟩
  obtain ⟨C, computes, size⟩ := exists_circuit_of_inSize h
  have small : (C.size : ℝ) ≤ s + n * n + 2 := by exact_mod_cast size.trans_eq (by simp)
  linarith [hard n hn C fun X => by simpa using computes fun e => decide (e ∈ X)]

end MonotoneMatching
