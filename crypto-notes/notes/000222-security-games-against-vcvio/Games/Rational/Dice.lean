import Faest.Spec.Prob
import Games.Rational.Game
/-! The maps between programs with finite rational coins and programs with dice, in core Lean. -/
namespace Games.Rational
variable {Q A α β X Y M S : Type} {R : Q → Type}

/-- Draws from weighted atoms with dice. `m` is the mass that is left, and `z` runs if no atom is drawn. -/
def roll {S : Faest.Sig} (k : β → Faest.Prog S α) (z : Faest.Prog S α) : List (β × Rat) → Rat → Faest.Prog S α
  | [], _ => z
  | (b, p) :: l, m => .unif ((p / m).den - 1) fun i => if (i.val : Int) < (p / m).num then k b else roll k z l (m - p)

/-- A program of the note as a program with dice. It reads answers through `e` and returns `a₀` where a coin stops the run. -/
def toDice (e : ∀ q, R q → A) (a₀ : α) : Prog Q A α → Faest.Prog ⟨Q, R⟩ α
  | .ret a => .pure a
  | .ask q k => .query q fun r => toDice e a₀ (k (e q r))
  | .coin d k => roll (fun b => toDice e a₀ (k b)) (.pure a₀) d.atoms 1

/-- A program with dice as a program of the note. It stops on an answer that `d` does not read. -/
def ofDice (d : ∀ q, A → Option (R q)) : Faest.Prog ⟨Q, R⟩ α → Prog Q A α
  | .pure a => .ret a
  | .unif n k => .coin (unif (List.finRange (n + 1))) fun i => ofDice d (k i)
  | .query q k => .ask q fun a => match d q a with
    | some r => ofDice d (k r)
    | none => .coin (unif ([] : List Empty)) nofun

/-- The answers to a forger: from the oracle (left) or from the signer (right). -/
abbrev Answer (X Y M S : Type) : X ⊕ M → Type
  | .inl _ => Y
  | .inr _ => S
/-- The same as the note types them, and back. -/
def tag : ∀ q, Answer X Y M S q → Y ⊕ S
  | .inl _ => .inl
  | .inr _ => .inr
def untag : ∀ q, Y ⊕ S → Option (Answer X Y M S q)
  | .inl _ => Sum.getLeft?
  | .inr _ => Sum.getRight?

/-- A bound on the queries of a program with dice is a budget of its form in the note. -/
theorem ofDice_atMost (d : ∀ q, A → Option (R q)) (w : Q → Bool) (p : Faest.Prog ⟨Q, R⟩ α) (n) (h : p.AtMost w n) :
    (ofDice d p).Budget (fun q => (w q).toNat) n := by
  induction p generalizing n with
  | pure a => trivial
  | unif m k ih => exact fun b _ => ih b _ (h b)
  | query q k ih =>
    have : (w q).toNat ≤ n ∧ ∀ r, (k r).AtMost w (n - (w q).toNat) := by
      cases e : w q <;> simpa [Faest.Prog.AtMost, e] using h
    simp only [ofDice, Budget]
    refine ⟨this.1, fun a => ?_⟩
    cases d q a with
    | some r => exact ih r _ (this.2 r)
    | none => exact nofun

end Games.Rational
