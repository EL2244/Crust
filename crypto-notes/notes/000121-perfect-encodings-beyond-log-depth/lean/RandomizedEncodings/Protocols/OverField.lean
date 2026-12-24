import RandomizedEncodings.Garbling.Circuits
import RandomizedEncodings.Protocols.Degree

/-! # Protocols whose coins and messages are vectors over a field

Writing the vectors in bits gives a protocol in the sense of the statements, with the same views. -/

noncomputable section

namespace RandomizedEncodings.Protocols

open Complexity

variable {K τ μ ι : Type} [Field K] {ℓ k n d parties rounds coins length : ℕ}

/-- An additive way of writing the vectors indexed by `τ` in `n` bits. -/
abbrev Code (K τ : Type) [Field K] (n : ℕ) : Type := (τ → K) ≃+ (Fin n → F2)

namespace Code

def write (code : Code K τ n) : (τ → K) ≃ Str n := code.toEquiv.trans (.piCongrRight fun _ => boolEquiv)

theorem write_zero (code : Code K τ n) (i : Fin n) : code.write 0 i = false :=
  congrArg (fun v : Fin n → F2 => F2.toBool (v i)) (map_zero code)

variable [Fintype ι]

theorem degree_write [Fintype τ] (code : Code K τ n) {F : (ι → Bool) → τ → K}
    (h : ∀ i, HasCubeDegreeLE (fun x => F x i) d) : BitsOfDegree (fun x => code.write (F x)) d := fun j =>
  (degree_map_pi ((Pi.evalAddMonoidHom _ j).comp code.toAddMonoidHom) h).congr fun _ => (F2.ofBool_toBool _).symm

theorem degree_read (code : Code K τ n) (w : Fin n → ι) (i : τ) :
    HasCubeDegreeLE (fun x : ι → Bool => code.write.symm (fun j => x (w j)) i) 1 :=
  degree_map_pi (F := fun x j => F2.ofBool (x (w j))) ((Pi.evalAddMonoidHom _ i).comp code.symm.toAddMonoidHom)
    (bitsOfDegree_wiring w)

end Code

/-- What a party sends to each party in each round, given its input, its coins and the messages that it has got, and
what it outputs. -/
structure FieldProtocol (K τ μ : Type) (ℓ k parties rounds : ℕ) where
  send : Fin rounds → Fin parties → Str ℓ → (τ → K) → (Fin rounds → Fin parties → μ → K) → Fin parties → μ → K
  output : (Fin rounds → Fin parties → μ → K) → Str k

/-- The messages in a view. -/
def inbox (message : Code K μ length) (v : ViewBit ℓ coins rounds parties length → Bool) (round : Fin rounds)
    (sender : Fin parties) : μ → K := message.write.symm fun i => v (.inr (.inr (round, sender, i)))

/-- The view that consists of an input, coins and messages. -/
def viewOf (message : Code K μ length) (x : Str ℓ) (r : Str coins) (got : Fin rounds → Fin parties → μ → K) :
    ViewBit ℓ coins rounds parties length → Bool :=
  Sum.elim x (Sum.elim r fun b => message.write (got b.1 b.2.1) b.2.2)

@[simp] theorem inbox_viewOf (message : Code K μ length) (x : Str ℓ) (r : Str coins)
    (got : Fin rounds → Fin parties → μ → K) : inbox message (viewOf message x r got) = got :=
  funext fun round => funext fun sender => message.write.symm_apply_apply (got round sender)

/-- The coins of all the parties, as vectors. -/
def tapes (tape : Code K τ coins) : (Fin parties × Fin coins → Bool) ≃ (Fin parties → τ → K) :=
  (Equiv.curry _ _ _).trans (.piCongrRight fun _ => tape.write.symm)

namespace FieldProtocol

variable (P : FieldProtocol K τ μ ℓ k parties rounds) (owner : Fin ℓ → Fin parties) (z : Str ℓ)

/-- The messages that the party `p` has got after `t` rounds. -/
def got (r : Fin parties → τ → K) (t : ℕ) (p : Fin parties) (round : Fin rounds) (sender : Fin parties) : μ → K :=
  if round < t then P.send round sender (inputsOf owner {sender} z) (r sender) (got r round sender) p else 0
termination_by t

/-- The protocol, written in bits. -/
abbrev inBits (tape : Code K τ coins) (message : Code K μ length) : Protocol ℓ k parties rounds where
  coins := coins
  length := length
  send round p v b := message.write
    (P.send round p (fun i => v (.inl i)) (tape.write.symm fun i => v (.inr (.inl i))) (inbox message v) b.1) b.2
  output _ v := P.output (inbox message v)

theorem view_inBits (tape : Code K τ coins) (message : Code K μ length) (r : Fin parties × Fin coins → Bool) (t : ℕ)
    (p : Fin parties) : (P.inBits tape message).view owner z r t p =
      viewOf message (inputsOf owner {p} z) (fun i => r (p, i)) (P.got owner z (tapes tape r) t p) := by
  induction t using Nat.strong_induction_on generalizing p with
  | _ t ih =>
    funext b
    rcases b with i | i | ⟨round, sender, i⟩ <;> rw [Protocol.view]
    · rfl
    · rfl
    · show _ = message.write (P.got owner z (tapes tape r) t p round sender) i
      rw [got]
      split_ifs with h
      · simp only [ih _ h, inbox_viewOf]
        rfl
      · exact (message.write_zero i).symm

end FieldProtocol

end RandomizedEncodings.Protocols
