import MatchingSDP.Definitions
import MatchingSDP.LogSpace.Arithmetic
import Shared.Complexity.PolyTime.Calculus.List

/-!
# Graphs that are computable in logarithmic space

If adjacency in a family of graphs is given by a formula of bounded arithmetic, then a Turing machine prints the graphs
in logarithmic space. The formula becomes a nest of `for` loops (`LogSpace/Arithmetic`), these become a program with
polynomially bounded counters (`LogSpace/Loops`), the counters are kept in binary on stacks
(`LogSpace/CounterPrograms`), and the stacks are the tapes of a machine (`LogSpace/StackPrograms`). Here two more loops
print the adjacency matrix.
-/

namespace MatchingSDP.LogSpace

open Complexity

/-- The code of a table lists its entries in order, each after its index. -/
theorem encode_table {β : Type} [Coded β] {n : ℕ} (f : ℕ → β) : encode (fun i : Fin n => f i) =
    ((List.range n).flatMap fun i => [true, true] ++ (encode i ++ encode (f i))) ++ [false] := by
  have increasing : StrictMono (enc : ℕ → Tree) := strictMono_nat_of_lt_succ fun i => by
    show encode i < encode (i + 1)
    induction i with
    | zero => decide
    | succ i ih => exact .cons (.cons ih)
  have order : allOf (Fin n) = List.finRange n :=
    sorted_eq ((List.pairwise_lt_finRange n).imp fun lt => increasing lt) (by simp)
  show (Tree.ofList (((allOf (Fin n)).map fun i => (⟨i, f i⟩ : Σ _ : Fin n, β)).map enc)).word = _
  rw [order, ← List.map_coe_finRange_eq_range]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, Tree.ofList, Tree.word, ih, List.flatMap_cons, List.append_assoc _ _ [false]]
    rfl

namespace Printable

variable {f : Env → ℕ} {w w' : Env → List Bool}

theorem congr (h : Printable w) (eq : ∀ v, w v = w' v) : Printable w' := funext eq ▸ h

theorem append (h : Printable w) (h' : Printable w') : Printable fun v => w v ++ w' v := ⟨h.computed.seq h'.computed⟩

theorem const : ∀ w : List Bool, Printable fun _ => w
  | [] => ⟨.skip⟩
  | b :: w => append (w := fun _ => [b]) ⟨.print b⟩ (const w)

theorem flatMap (w : Env → ℕ → List Bool) (hf : Elementary f) (h : Printable fun v => w v.tail v.head) :
    Printable fun v => (List.range (f v)).flatMap (w v) :=
  ⟨by convert hf.computed.loop h.computed using 2; exacts [by simp, rfl]⟩

theorem number (hf : Elementary f) : Printable fun v => encode (f v) := by
  refine ((flatMap (fun _ _ => [true, false]) hf (const _)).append (const [false])).congr fun v => ?_
  induction f v with
  | zero => rfl
  | succ n ih => simp [encode_succ, ← ih, List.range_succ_eq_map, List.flatMap_map]

/-- The codes of `false` and `true` are those of 0 and 1. -/
theorem bit {p : Env → Prop} {_ : DecidablePred p} (hp : Testable p) : Printable fun v => encode (decide (p v)) :=
  (number hp.indicator).congr fun v => by by_cases h : p v <;> simp only [h] <;> rfl

theorem table {β : Env → Type} [∀ v, Coded (β v)] (entry : ∀ v, ℕ → β v) (hf : Elementary f)
    (h : Printable fun v => encode (entry v.tail v.head)) : Printable fun v => encode fun i : Fin (f v) => entry v i :=
  ((flatMap (fun v i => [true, true] ++ (encode i ++ encode (entry v i))) hf
    ((const _).append ((number .head).append h))).append (const _)).congr fun _ => (encode_table _).symm

end Printable

open Classical in
/-- A family of graphs is computable in logarithmic space if nested loops test adjacency. -/
theorem computableInLogSpace_of_testable (Γ : ℕ → SimpleGraph ℕ)
    (test : ∀ {n x y : Env → ℕ}, Elementary n → Elementary x → Elementary y →
      Testable fun v => (Γ (n v)).Adj (x v) (y v)) :
    ComputableInLogSpace fun n => (Γ n).comap Fin.val :=
  Printable.logSpace <| .table (fun v x (y : Fin v.head) => decide ((Γ v.head).Adj x y)) .head <|
    .table (fun v y => decide ((Γ v.tail.head).Adj v.head y)) (by loops) (.bit (by loops))

end MatchingSDP.LogSpace
