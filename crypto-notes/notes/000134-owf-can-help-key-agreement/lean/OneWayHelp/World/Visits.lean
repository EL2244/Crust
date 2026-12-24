import OneWayHelp.World.Implementation

/-!
# What a query reads

Every query to the helper contains a secret key of one party and a public key of the other. Apart from `dec`, which
searches the session, its answer depends only on what this pair is shown.
-/

noncomputable section
namespace OneWayHelp
variable {κ : Param}

/-- A secret key of Alice or of Bob, with a public key of the other party. -/
abbrev Visit (κ : Param) : Type := (KeyA κ × PublicKey κ) ⊕ (KeyB κ × PublicKey κ)

/-- The keys in a query. A call of a key generator is counted with the public key zero. -/
def visit (x : Query (Helper κ)) : Visit κ :=
  Sum.map
    (Sum.elim (fun a : KeyA κ => (a, 0)) <| Sum.elim id <| Sum.elim id
      fun q : KeyA κ × PublicKey κ × Reply κ => (q.1, q.2.1))
    (Sum.elim (fun b : KeyB κ => (b, 0)) <| Sum.elim id <| Sum.elim id
      fun q : KeyB κ × PublicKey κ × (Index κ → Option (Block κ)) => (q.1, q.2.1)) x

namespace Layer

/-- The two layers show the same things to a visit. -/
def AgreeOn (Z' Z : Layer κ) : Visit κ → Prop
  | .inl q => Z'.keyA q.1 = Z.keyA q.1 ∧ Z'.answerA q.1 q.2 = Z.answerA q.1 q.2
  | .inr q => Z'.keyB q.1 = Z.keyB q.1 ∧ Z'.answerB q.1 q.2 = Z.answerB q.1 q.2

/-- The helper with another function in place of `dec`. -/
def withDec (Z : Layer κ) (dec : KeyA κ × PublicKey κ × Reply κ → Option (KeyB κ)) : Helper κ :=
  { Z.toHelper with dec := dec }

/-- The answer to a query is determined by its visit and by at most one value of `dec`. -/
theorem ask_congr (x : Query (Helper κ)) : ∃ m : Reply κ, ∀ (Z' Z : Layer κ) dec' dec, Z'.AgreeOn Z (visit x) →
    (∀ q, visit x = .inl q → dec' (q.1, q.2, m) = dec (q.1, q.2, m)) →
      ask (Z'.withDec dec') x = ask (Z.withDec dec) x := by
  rcases x with (a | q | q | q) | (b | q | q | q)
  · exact ⟨0, fun _ _ _ _ h _ => congrArg (fun k : _ × SecretA κ => Sum.inl (Sum.inl (k.1, k.2.2.1))) h.1⟩
  · exact ⟨0, fun _ _ _ _ h _ => congrArg (fun y : AnswerA κ => Sum.inl (Sum.inr (Sum.inl y.1))) h.2⟩
  · exact ⟨0, fun _ _ _ _ h _ => congrArg (fun y : AnswerA κ => Sum.inl (Sum.inr (Sum.inr (Sum.inl y.2)))) h.2⟩
  · exact ⟨q.2.2, fun _ _ _ _ _ h => congrArg (fun b => Sum.inl (Sum.inr (Sum.inr (Sum.inr b)))) (h (q.1, q.2.1) rfl)⟩
  · exact ⟨0, fun _ _ _ _ h _ => congrArg (fun k : _ × AddressB κ => Sum.inr (Sum.inl (k.1, k.2.1))) h.1⟩
  · exact ⟨0, fun _ _ _ _ h _ => congrArg (fun y : AnswerB κ => Sum.inr (Sum.inr (Sum.inl y.1))) h.2⟩
  · exact ⟨0, fun _ _ _ _ h _ => congrArg (fun y => Sum.inr (Sum.inr (Sum.inr (Sum.inl (required y))))) h.2⟩
  · exact ⟨0, fun _ _ _ _ h _ =>
      congrArg (fun y => Sum.inr (Sum.inr (Sum.inr (Sum.inr (replyTo y fun j => (q.2.2 j).getD 0))))) h.2⟩

end Layer
end OneWayHelp
