import RamSpace.IndexTapes.Statement

/-!
# Turing machines with tapes of higher dimension

This is the model of Remark 7.4. The cells of a tape are the points of `ℤ ^ r`, and there are no jumps.
-/

namespace RamSpace

open Complexity
open RandomAccessTM (Letter)

/-- What a machine does in one step. -/
structure GridTM.Step (states tapes symbols dimension : ℕ) where
  /-- The next state, or the answer with which the machine halts. -/
  next : Fin states ⊕ Bool
  write : Fin tapes → Letter symbols
  /-- After writing, each coordinate of each head changes by at most one. -/
  move : Fin tapes → Fin dimension → Move

/-- The action depends on the state and on the cells under the heads. -/
structure GridTM where
  (states tapes symbols dimension : ℕ)
  start : Fin states
  /-- The tape that holds the input at the start. -/
  input : Fin tapes
  /-- The axis along which the input is written, beginning at the origin. -/
  axis : Fin dimension
  action : Fin states → (Fin tapes → Letter symbols) → GridTM.Step states tapes symbols dimension

namespace GridTM

structure Config (T : GridTM) where
  state : Fin T.states ⊕ Bool
  tape : Fin T.tapes → (Fin T.dimension → ℤ) → Letter T.symbols
  head : Fin T.tapes → Fin T.dimension → ℤ

/-- The configuration after `t` steps. -/
def run (T : GridTM) (x : List Bool) : (t : ℕ) → T.Config
  | 0 =>
    { state := .inl T.start
      tape := fun k z => if k = T.input ∧ 0 ≤ z T.axis ∧ ∀ i ≠ T.axis, z i = 0 then x[(z T.axis).toNat]?.map .inl else none
      head := fun _ _ => 0 }
  | t + 1 =>
    let c := T.run x t
    match c.state with
    | .inr _ => c
    | .inl q =>
      let a := T.action q fun k => c.tape k (c.head k)
      { state := a.next
        tape := fun k => Function.update (c.tape k) (c.head k) (a.write k)
        head := fun k i => c.head k i + (a.move k i).offset }

open Classical in
/-- The machine decides the language `K` in time `t(n)`. -/
def Decides (T : GridTM) (K : Lang) (t : ℕ → ℕ) : Prop := ∀ x, (T.run x (t x.length)).state = .inr (decide (x ∈ K))

end GridTM

/-- **Remark 7.4.** Time `t ≥ n` on a Turing machine with tapes of any dimension fits in space `O(t^(2/3) · log² t)`. -/
def GridSimulation : Prop :=
  ∀ (T : GridTM) (K : Lang) (t : ℕ → ℕ), (∀ n, n ≤ t n) → T.Decides K t →
    K ∈ DSPACE fun n => ⌈(t n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (t n) ^ 2⌉₊

end RamSpace
