import RamSpace.Definitions

/-!
# Random-access Turing machines

Williams's question was phrased for this model (Section 7.3). Each tape has an index tape beside it. Besides moving to an
adjacent cell, its head can jump in one step to the address that is written there.
-/

namespace RamSpace

open Complexity Filter

/-- A cell is blank (`none`), or it holds a bit or one of `k` further symbols. -/
abbrev RandomAccessTM.Letter (k : ℕ) : Type := Option (Bool ⊕ Fin k)

/-- What a machine does in one step. -/
structure RandomAccessTM.Action (states tapes symbols : ℕ) where
  /-- The next state, or the answer with which the machine halts. -/
  next : Fin states ⊕ Bool
  write : Fin tapes → Letter symbols
  /-- After writing, each head moves, or it jumps (`none`) to the address that its index tape held before this step. -/
  move : Fin tapes → Option Move
  indexWrite : Fin tapes → Letter symbols
  /-- After writing, each index head moves, or (`none`) its tape is erased and it returns to the first cell. -/
  indexMove : Fin tapes → Option Move

/-- The action depends on the state and on the cells under the heads of the tapes and of the index tapes. -/
structure RandomAccessTM where
  (states tapes symbols : ℕ)
  start : Fin states
  /-- The tape that holds the input at the start. -/
  input : Fin tapes
  /-- Whether addresses are written with the most significant bit first (Remark 7.3). -/
  highFirst : Bool
  action : Fin states → (cells indexCells : Fin tapes → RandomAccessTM.Letter symbols) →
    RandomAccessTM.Action states tapes symbols

namespace RandomAccessTM

structure Config (T : RandomAccessTM) where
  state : Fin T.states ⊕ Bool
  tape : Fin T.tapes → ℤ → Letter T.symbols
  head : Fin T.tapes → ℤ
  index : Fin T.tapes → ℕ → Letter T.symbols
  indexHead : Fin T.tapes → ℕ

/-- The binary number in the first `n` cells of an index tape, least significant bit first. Every symbol other than 1
counts as 0. -/
def address {k : ℕ} (index : ℕ → Letter k) (n : ℕ) : ℕ := Nat.ofBits fun i : Fin n => index i = some (.inl true)

/-- The number `a`, followed by the bits of the list up to the first symbol other than 0 and 1. -/
def leadingBits {k : ℕ} : List (Letter k) → (a : ℕ) → ℕ
  | some (.inl b) :: l, a => leadingBits l (2 * a + b.toNat)
  | _, a => a

/-- The binary number from the cell 0 up to the first symbol other than 0 and 1, most significant bit first. -/
def highAddress {k : ℕ} (index : ℕ → Letter k) (n : ℕ) : ℕ := leadingBits ((List.range n).map index) 0

/-- The address in the first `n` cells of an index tape, in the order of bits that the machine uses. -/
def target (T : RandomAccessTM) (index : ℕ → Letter T.symbols) (n : ℕ) : ℕ :=
  if T.highFirst then highAddress index n else address index n

/-- The configuration after `t` steps. By then only the first `t` cells of an index tape can have been written. -/
def run (T : RandomAccessTM) (x : List Bool) : (t : ℕ) → T.Config
  | 0 =>
    { state := .inl T.start
      tape := fun k i => if k = T.input ∧ 0 ≤ i then x[i.toNat]?.map .inl else none
      head := fun _ => 0
      index := fun _ _ => none
      indexHead := fun _ => 0 }
  | t + 1 =>
    let c := T.run x t
    match c.state with
    | .inr _ => c
    | .inl q =>
      let a := T.action q (fun k => c.tape k (c.head k)) fun k => c.index k (c.indexHead k)
      { state := a.next
        tape := fun k => Function.update (c.tape k) (c.head k) (a.write k)
        head := fun k => match a.move k with
          | some m => c.head k + m.offset
          | none => T.target (c.index k) t
        index := fun k => match a.indexMove k with
          | some _ => Function.update (c.index k) (c.indexHead k) (a.indexWrite k)
          | none => fun _ => none
        indexHead := fun k => match a.indexMove k with
          | some m => (c.indexHead k + m.offset).toNat
          | none => 0 }

open Classical in
/-- The machine decides the language `K` in time `t(n)`. -/
def Decides (T : RandomAccessTM) (K : Lang) (t : ℕ → ℕ) : Prop := ∀ x, (T.run x (t x.length)).state = .inr (decide (x ∈ K))

end RandomAccessTM

/-- **Theorem 7.1 and Remark 7.3.** Time `t ≥ n` on a random-access Turing machine fits in space `O(t^(2/3) · log² t)`. -/
def RandomAccessSimulation : Prop :=
  ∀ (T : RandomAccessTM) (K : Lang) (t : ℕ → ℕ), (∀ n, n ≤ t n) → T.Decides K t →
    K ∈ DSPACE fun n => ⌈(t n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (t n) ^ 2⌉₊

/-- **Its corollary.** Some language in linear space is not decided in time `O(n^(3/2 - ε))`, for any `ε > 0`, by any
random-access Turing machine. -/
def RandomAccessLowerBound : Prop :=
  ∃ K ∈ DSPACE fun n => n, ∀ (T : RandomAccessTM) (t : ℕ → ℕ) (ε : ℝ), 0 < ε →
    (fun n => (t n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (3 / 2 - ε)) → ¬ T.Decides K t

end RamSpace
