import WalkingOut.Definitions.Walk

/-! # What need not be secret (Sections 3.1 and 8.5) -/

noncomputable section
namespace WalkingOut
open Complexity Cryptography

/-! ## Levels and effective masks -/

/-- The level at which a run ends, from 0 at the top to `L` at the bottom. A relay gets one step further when `a = 1`,
that is, when its guess is wrong. -/
def Strategy.level (L : ℕ) (a : Bool) : Strategy → ℕ
  | .stop j => j
  | .relay j => if a then j else j - 1
  | .read | .dummy => L

section
variable {F : Type} [Field F] {n k : ℕ}

/-- The matrix of the effective mask of request `t`, as in equation (8.1). It is Bob's own mask, except on a relayed
request, where it is a product of masks of both parties. Every request is a stair under this mask
(`Security.transcript_of_a_real_run` and `Security.effectiveMask_eq`). -/
def effectiveMask : Bool × AliceMasks F n k → BobCoins F n k → Fin (k + 1) → Matrix (Fin n) (Fin n) F
  | (a, h), (A, plan, g, _), t =>
    let alices := (h (before t) (correctIndex A (before t) (g (before t)))).matrix
    if plan.strategy = .relay t then (if a then (g (before t)).matrix * alices else alices) * (g t).matrix
    else (g t).matrix

variable (F n k)

/-- What is revealed: the level (as a string with a single 1), the effective masks and, unless the level is 0, Alice's
bit and all her masks. -/
abbrev Revealed : Type :=
  (Fin (k + 1) → Bool) × (Fin (k + 1) → Matrix (Fin n) (Fin n) F) × Option (Bool × AliceMasks F n k)

instance [Finite F] [Bits F] : Bits (Revealed F n k) := inferInstance

/-- A run in which Eve is given all of that beside the transcript. -/
def revealingRun [Finite F] [Fact (k ≤ n)] : Law (Outcome (CodeTranscript F n k × Revealed F n k)) :=
  law fun (((a, h), (A, plan, g, coin)) : (Bool × AliceMasks F n k) × BobCoins F n k) =>
    let o := (onCodes F n k).play (a, h) (A, plan, g, coin)
    let level := plan.strategy.level k a
    let extra := (fun l : Fin (k + 1) => decide (level = l), effectiveMask (a, h) (A, plan, g, coin),
      if level = 0 then none else some (a, h))
    ⟨(o.view, extra), o.alice, o.bob⟩

end

/-! ## Parties with small memory -/

/-- A protocol in which each party keeps only `m` bits between its turns. The parties alternate, and Bob begins. A turn
reads the public messages so far, the party's `m` bits and fresh coins from `C`. It gives a message and `m` new bits. -/
structure Forgetful (m : ℕ) (C M : Type) where
  messages : ℕ
  turn : (i : ℕ) → (Fin i → M) × Str m × C → M × Str m
  aliceKey : (Fin messages → M) × Str m → Bool
  bobKey : (Fin messages → M) × Str m → Bool

namespace Forgetful
variable {m : ℕ} {C M : Type} (P : Forgetful m C M)

/-- The first `i` messages, and what Alice and Bob then remember. Both start with zeros. -/
def after [Finite C] [Nonempty C] : (i : ℕ) → Law ((Fin i → M) × Str m × Str m)
  | 0 => .pure (Fin.elim0, 0, 0)
  | i + 1 => (after i).bind fun (sent, alice, bob) => law fun coins : C =>
    let (message, kept) := P.turn i (sent, if Even i then bob else alice, coins)
    (Fin.snoc sent message, if Even i then (alice, kept) else (kept, bob))

/-- The distribution of the transcript and the two keys. -/
def run [Finite C] [Nonempty C] : Law (Outcome (Fin P.messages → M)) :=
  (P.after P.messages).map fun (sent, alice, bob) => ⟨sent, P.aliceKey (sent, alice), P.bobKey (sent, bob)⟩

/-- A message has at most `T` bits, and every turn and both keys have circuits of size `T`. -/
def Sized [Bits C] [Bits M] (T : ℕ) : Prop :=
  len M ≤ T ∧ (∀ i < P.messages, HasCirc (P.turn i) T) ∧ HasCirc P.aliceKey T ∧ HasCirc P.bobKey T

end Forgetful

end WalkingOut
