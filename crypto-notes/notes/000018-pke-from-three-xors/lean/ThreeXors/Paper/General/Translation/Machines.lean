import ThreeXors.Paper.General.Statements
import ThreeXors.Statements.GeneralTheorem
import Bridges.ThreeXors.Machines
import Shared.Complexity.PolyTime.Bridge

/-! # From stack machines to Turing machines, in time 2^O(n)

The proof gives stack machines that read a few numbers and a string, and halt within 2^O(n) steps. That is polynomial
time if the input has at least 2^n bits. In the library's calculus of polynomial time, `PTime e f` says that `f c` is
computed in polynomial time from the code `e c`. -/

namespace ThreeXors.Paper
open Complexity Cryptography Bridges
variable {α : Type} {e : α → Complexity.Tree}

/-- What a stack machine writes within polynomially many steps is computed in polynomial time. -/
theorem ptime_of_machine (M : Machine) {x y : α → List Bool} {T : α → ℕ} (hx : PTime e x) (time : PBound e T)
    (runs : ∀ c, (M.after (x c) (T c)).l = none ∧ (M.after (x c) (T c)).stk M.k₁ = (y c).map M.out) : PTime e y := by
  classical
  have finite {X : Type} : ThreeXors.Finite X → _root_.Finite X
    | ⟨l, all⟩ => .of_surjective l.get fun a => List.get_of_mem (all a)
  obtain ⟨_, _, _⟩ := M.finite.imp finite (And.imp finite finite)
  refine ptime_of_stackMachine M.prog M.main M.init M.inp (Bool.injective_iff.2 M.readable) hx time fun c => ?_
  have run := runs c
  rwa [after_eq M] at run

/-- The index `i c` is a valid one, its numbers are computed in polynomial time, and 2^n is polynomially bounded. -/
structure IsWithinReach {ι : Type} (e : α → Complexity.Tree) (Ok : ι → Prop) (args : ι → List ℕ) (n : ι → ℕ)
    (i : α → ι) : Prop where
  valid : ∀ c, Ok (i c)
  numbers : PTime e fun c => args (i c)
  time : PBound e fun c => 2 ^ n (i c)

namespace IsWithinReach
variable {ι : Type} {Ok : ι → Prop} {args : ι → List ℕ} {n : ι → ℕ} {i : α → ι}

/-- A machine that is given the parameters, and an argument from which it can write 2^(a₀ n) in unary, has the index
within its reach. -/
theorem of_long_argument [Coded α] {X : α → Type} [∀ a, Coded (X a)] {a₀ : ℕ} (valid : ∀ a, Ok (i a))
    (numbers : PTime enc fun a => args (i a)) (pos : 0 < a₀) (long : PTime (ext enc X) fun p => 2 ^ (a₀ * n (i p.1))) :
    IsWithinReach (ext enc X) Ok args n fun p => i p.1 :=
  ⟨fun p => valid p.1, numbers.weaken,
    long.pbound.of_le fun _ => Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ pos)⟩

/-- A call to one of the machines of the general construction. -/
theorem call (h : IsWithinReach e Ok args n i) {a b : ι → ℕ} {f : ∀ i, Str (a i) → Str (b i)}
    (runs : Generic.Runs Ok args n (a := a) (b := b) f) (length : PTime e fun c => b (i c))
    {x : ∀ c, Str (a (i c))} (hx : PTime e x) : PTime e fun c => f (i c) (x c) := by
  obtain ⟨M, k, runs⟩ := runs
  have numbers := h.numbers
  have input : PTime e fun c => ((args (i c)).flatMap fun k => List.replicate k true ++ [false]) ++ toList (x c) := by
    ptime
  have time : PBound e fun c => 2 ^ (k * n (i c)) := (h.time.pow k).of_le fun _ => (pow_mul' ..).le
  refine (ptime_ofList length (ptime_of_machine M input time fun c => ?_)).congr fun c =>
    (ofList_toList (f (i c) (x c))).symm
  have run := runs (i c) (h.valid c) (x c)
  rwa [str_eq (x c), str_eq (f (i c) (x c))] at run

end IsWithinReach
end ThreeXors.Paper
