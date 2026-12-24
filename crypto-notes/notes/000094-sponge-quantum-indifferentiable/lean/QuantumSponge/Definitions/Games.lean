import QuantumSponge.Definitions.Model

/-! # Security games

The challenger of a single-stage game makes hash queries, exchanges classical or quantum messages with one adversary that keeps
its state, and outputs a bit. Both are algorithms of the same kind as a distinguisher. For either of them, a `call` hands the
message register `Q` to the other and waits for it to come back. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
variable {Q F Kind : Type} [Fintype Q] [Fintype F] {R : Kind → Type} [∀ κ, Fintype (R κ)]

/-- An adversary that queries its oracle on the register `F`. It starts when it receives the first message. -/
abbrev Adversary (Q F : Type) [Fintype Q] [Fintype F] : Type 1 := Distinguisher Q (fun _ : Unit => F) (Q × Unit)

/-- The largest number of queries in any one run. -/
def Adversary.queries (A : Adversary Q F) : ℕ := A.cost 0 fun _ => 1

/-- Applies `M` to the first of two registers. -/
def applyFirst {W W' V : Type} [Fintype W] (M : Matrix W' W ℂ) (ψ : Ket (W × V)) : Ket (W' × V) :=
  fun x => (M *ᵥ fun w => ψ (w, x.2)) x.1

/-- Applies `O` to the first of three registers. -/
def applyQuery {W V : Type} (O : Op F) (ψ : Ket ((F × W) × V)) : Ket ((F × W) × V) :=
  fun x => (O *ᵥ fun f => ψ ((f, x.1.2), x.2)) x.1.1

/-- The message passes from the holder of `W` to the holder of `V`. -/
def handOver {W V : Type} (ψ : Ket ((Q × W) × V)) : Ket ((Q × V) × W) := fun x => ψ ((x.1.1, x.2), x.1.2)

namespace Distinguisher

/-- The adversary runs with the oracle `O` until it replies, and then the game goes on as `rest` says. If it halts instead, the
game's output is 0. -/
def untilReply {W : Type} (O : Op F)
    (rest : ∀ (V : Type) [Fintype V], Distinguisher Q (fun _ : Unit => F) (Q × V) → Ket ((Q × V) × W) → ℝ) :
    {V : Type} → [Fintype V] → Distinguisher Q (fun _ : Unit => F) V → Ket (V × W) → ℝ
  | _, _, output _, _ => 0
  | _, _, measure M _ next, ψ => ∑ i, (next i).untilReply O rest (applyFirst (M i) ψ)
  | _, _, call next, ψ => rest _ next ψ
  | _, _, hash _ next, ψ => next.untilReply O rest (applyQuery O ψ)

/-- The probability that the challenger, with the hash queries `H`, outputs 1 against a waiting adversary with the oracle `O`. -/
def playFrom (H : ∀ κ, Op (R κ)) (O : Op F) : {W : Type} → [Fintype W] → Distinguisher Q R W →
    ∀ (V : Type) [Fintype V], Distinguisher Q (fun _ : Unit => F) (Q × V) → Ket (W × V) → ℝ
  | _, _, output b => fun _ _ _ ψ => if b then normSq ψ else 0
  | _, _, measure M _ next => fun V _ A ψ => ∑ i, (next i).playFrom H O V A (applyFirst (M i) ψ)
  | _, _, call next => fun _ _ A ψ =>
    A.untilReply O (fun V _ A' χ => next.playFrom H O V A' (handOver χ)) (handOver ψ)
  | _, _, hash κ next => fun V _ A ψ => next.playFrom H O V A (applyQuery (H κ) ψ)

/-- The probability that `A`, with the oracle `O`, wins the game. -/
def success (game : Distinguisher Q R Unit) (H : ∀ κ, Op (R κ)) (A : Adversary Q F) (O : Op F) : ℝ :=
  game.playFrom H O Unit A (ket ((), ()))

end Distinguisher

end QuantumSponge
