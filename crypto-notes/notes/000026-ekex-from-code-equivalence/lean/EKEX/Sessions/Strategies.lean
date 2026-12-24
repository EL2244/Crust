import EKEX.Definitions.Attackers
import EKEX.Sessions.Accepted
import EKEX.Sessions.HashInputs

/-! # What the game needs to know about Eve, and her setting in one batch -/

noncomputable section
namespace EKEX
open Complexity Function
variable {In : Type} {n : ℕ}

/-- Session `j` answers a Reveal with `reveal` and a Test with `test`. -/
def Keys.set (keys : Keys n) (j : Fin n) (reveal test : Option Key) : Keys n :=
  update keys j fun b => if b then test else reveal

/-- The properties of any attacker that makes at most `q` queries and asks for keys only of the sessions in `asked`. -/
structure Strategy.Ordinary (eve : Strategy In n) (q : ℝ) (asked : Finset (Fin n)) : Prop where
  nonneg : ∀ H x keys, 0 ≤ eve H x keys
  le_one : ∀ H x keys, eve H x keys ≤ 1
  /-- She gets a Test or a Reveal of a session but not both, so the effect of the one does not depend on the other. -/
  separable : ∀ H x (keys : Keys n) j r t t',
    eve H x (keys.set j r t) - eve H x (keys.set j r t') = eve H x (keys.set j none t) - eve H x (keys.set j none t')
  ignores : ∀ H x, DependsOn (eve H x) asked
  /-- She hardly notices a random change of the hash function that is unlikely to affect any given input. -/
  insensitive : ∀ H x keys (changed : Law Hash) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
    (∀ p, (changed.pr fun H' => H' p ≠ H p) ≤ δ ^ 2) →
      (changed.ex fun H' => |eve H' x keys - eve H x keys|) ≤ 2 * q * δ

/-- Everything about the game is fixed except the hash function and the accepted batch of one session. -/
structure Setting (P : Protocol) (In : Type) [Bits In] (n : ℕ) : Type 1 where
  /-- The number and the salt of that batch. -/
  batch : Fin 8
  salt : Salt
  /-- The inputs at which all other tags and keys are computed. -/
  Point : Type
  [finite : Fintype Point]
  few : Fintype.card Point ≤ 2 ^ 36
  points : Point → Block
  apart : ∀ a (x : Fin P.runs → Bool), points a ≠ keyInput batch salt x
  /-- How the messages of the batch are encoded. -/
  length : ℕ
  short : length ≤ 2 ^ 60
  encode : P.Messages → Fin length → Bool
  efficient : HasCirc encode (2 ^ 86)
  /-- Eve's input and keys are wired from the hash values at those inputs, the encoded batch, and its tags and key. -/
  shown : (Point → Block) × (Fin length → Bool) × Block → In × Keys n
  wired : IsProj shown

attribute [instance] Setting.finite

namespace Setting
variable {P : Protocol} [Bits In] (C : Setting P In n)

/-- The input that gives the key, if Bob's string is `x`. -/
def target (x : Fin P.runs → Bool) : Block := keyInput C.batch C.salt x

def view (H : Hash) (m : P.Messages) (y : Block) : In × Keys n := C.shown (fun a => H (C.points a), C.encode m, y)

@[simp] theorem view_update (H : Hash) (x : Fin P.runs → Bool) (z : Block) : C.view (update H (C.target x) z) = C.view H := by
  funext m y
  simp only [view, target, update_of_ne (C.apart _ x)]

/-- By how much Eve prefers the real key to a random one, if the batch has the messages `m` and Bob's string is `x`. -/
def gain (eve : Strategy In n) (m : P.Messages) (x : Fin P.runs → Bool) : ℝ :=
  (unif Hash).ex fun H => (unif Key).ex fun k =>
    uncurry (eve H) (C.view H m (H (C.target x))) - uncurry (eve H) (C.view H m ((H (C.target x)).withKey k))

/-- Equivalently, Eve is shown the same uniform tags and key in both games, and only the hash function differs, at the one
input `C.target x`. -/
theorem gain_eq (eve : Strategy In n) (m : P.Messages) (x : Fin P.runs → Bool) :
    C.gain eve m x = (unif Hash).ex fun H => (unif Block).ex fun y => (unif Key).ex fun k =>
      uncurry (eve (update H (C.target x) y)) (C.view H m y) -
        uncurry (eve (update H (C.target x) (y.withKey k))) (C.view H m y) := by
  rw [gain, ex_reprogram (C.target x)]
  refine Law.ex_congr _ fun H => ?_
  simp only [view_update, update_self, Law.ex_sub]
  rw [sub_right_inj]
  refine (Block.ex_swap_key _).symm.trans ?_
  simp only [Block.withKey_withKey_key]

end Setting

/-- The mean of a function of a batch's messages and Bob's string, counted as 0 unless the batch is accepted. -/
def Protocol.onAccepted (P : Protocol) (φ : P.Messages → (Fin P.runs → Bool) → ℝ) : ℝ :=
  P.batch.ex fun B => if P.Accepts B then φ B.messages B.bobString else 0

namespace Protocol
variable (P : Protocol) {φ ψ : P.Messages → (Fin P.runs → Bool) → ℝ}

theorem onAccepted_mono (h : ∀ m x, φ m x ≤ ψ m x) : P.onAccepted φ ≤ P.onAccepted ψ :=
  Law.ex_mono _ fun B => by split_ifs; exacts [h _ _, le_rfl]

theorem onAccepted_add : (P.onAccepted fun m x => φ m x + ψ m x) = P.onAccepted φ + P.onAccepted ψ :=
  (Law.ex_congr _ fun B => by split_ifs <;> simp).trans (Law.ex_add _ _ _)

theorem onAccepted_ex {α : Type} (μ : Law α) (φ : α → P.Messages → (Fin P.runs → Bool) → ℝ) :
    (P.onAccepted fun m x => μ.ex fun a => φ a m x) = μ.ex fun a => P.onAccepted (φ a) := by
  unfold onAccepted
  rw [Law.ex_comm μ]
  exact Law.ex_congr _ fun B => by split_ifs <;> simp

theorem onAccepted_linear {α : Type} (s : Finset α) (w : α → ℝ) (φ : α → P.Messages → (Fin P.runs → Bool) → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : (P.onAccepted fun m x => ∑ a ∈ s, w a * φ a m x + c) ≤ ∑ a ∈ s, w a * P.onAccepted (φ a) + c := by
  calc _ ≤ P.batch.ex fun B => ∑ a ∈ s, w a * (if P.Accepts B then φ a B.messages B.bobString else 0) + c :=
        Law.ex_mono _ fun B => by split_ifs <;> simp [hc]
    _ = _ := by simp only [Law.ex_add, Law.ex_const, Law.ex_sum, Law.ex_const_mul, onAccepted]

end Protocol
end EKEX
