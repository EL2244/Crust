import RamLinearTime.Replay.Records

/-! # The script of a replay

The replayer has to work only on an honest certificate, so the certificate may as well tell it what to do: which blocks to rerun,
and which terms to cancel in which XOR. The labels and the recursion of the paper's procedure Replay have gone into making the plan,
and the program knows nothing of them. -/

namespace RamLinearTime.Replay

/-- What the replayer reads when it is asked about the step `goal`. -/
structure Script where
  machine : Automaton
  (goal base blocks blockLength names : ℕ)
  /-- Not zero if the block `p` is to be rerun. -/
  rerun : (p : ℕ) → ℕ
  /-- The state at the start of the block `p`. -/
  start : (p : ℕ) → ℕ
  tag : (i : ℕ) → ℕ
  /-- The number of records that the block `p` receives in the packet `e`. -/
  inbox : (p e : ℕ) → ℕ
  /-- The entry `f` of the XOR from which the packet `e` is recovered. -/
  coded : (e f : ℕ) → ℕ
  /-- The other terms of that XOR. -/
  terms : (e : ℕ) → List ℕ

/-- The packet `e` is what remains of `coded` when the packets `terms` are cancelled, and these are left over from earlier blocks of the
replay of `q`. -/
structure Computation.Recovers {M : Automaton} (P : Computation M) (q e : ℕ) (coded : ℕ → ℕ) (terms : List ℕ) : Prop where
  coded_eq : ∀ f < P.packetLength, coded f = P.xorAt f (e :: terms)
  leftover : ∀ e' ∈ terms, e' ∈ P.packets ∧ P.writer e' ∈ P.rerun q ∧ P.writer e' < P.reader e
  length_le : terms.length ≤ min P.terms P.names

/-- The script is an honest one for replaying the block `q`. -/
structure Script.Honest (D : Script) {M : Automaton} (P : Computation M) (q : ℕ) : Prop where
  machine : D.machine = M
  base : D.base = P.base
  blocks : D.blocks = P.blocks
  blockLength : D.blockLength = P.blockLength
  names : D.names = P.names
  rerun : ∀ p < P.blocks, D.rerun p ≠ 0 ↔ p ∈ P.rerun q
  start : ∀ p < P.blocks, D.start p = M.state (p * P.blockLength)
  tag : ∀ i < P.steps, D.tag i = P.tag i
  inbox : ∀ p < P.blocks, ∀ e < P.names, D.inbox p e = (P.inbox p e).length
  recovers : ∀ e ∈ P.packets, P.reader e ∈ P.rerun q → P.Recovers q e (D.coded e) (D.terms e)

/-- Each item of the script can be read in constant time. -/
structure Script.AtHand {α : Type} (C : ConstTime α) (D : α → Script) : Prop where
  machine : C.Steps fun a => (D a).machine
  goal : C.Num fun a => (D a).goal
  base : C.Num fun a => (D a).base
  blocks : C.Num fun a => (D a).blocks
  blockLength : C.Num fun a => (D a).blockLength
  names : C.Num fun a => (D a).names
  rerun : ∀ ⦃p⦄, C.Num p → C.Num fun a => (D a).rerun (p a)
  start : ∀ ⦃p⦄, C.Num p → C.Num fun a => (D a).start (p a)
  tag : ∀ ⦃i⦄, C.Num i → C.Num fun a => (D a).tag (i a)
  inbox : ∀ ⦃p e⦄, C.Num p → C.Num e → C.Num fun a => (D a).inbox (p a) (e a)
  coded : ∀ ⦃e f⦄, C.Num e → C.Num f → C.Num fun a => (D a).coded (e a) (f a)
  terms : ∀ ⦃e⦄, C.Num e → C.List fun a => (D a).terms (e a)

end RamLinearTime.Replay
