import Validator.Statement
/-! The finder's lists are short: the claim. A long enough list would hold a collision for free. -/
open Classical
namespace ByteValidator
variable (V : Validator)
/-- Whenever V accepts, with a mints and actions: public strings lie in a short list, and a + 1 of the notes named show a loss, or a pair. -/
def PublicListed : Prop := ∀ c files r g bs, V.run c files r g bs ≠ none → ∃ ch ∈ parse c bs,
  ∀ cl : List Note, let a := ch.mints.length + (ch.forms.map (·.n)).sum
  (∃ L : List Str, L.length ≤ 105 * a + 2 ^ 13 * (cl.length + 6) ∧ ∀ s, ch.Pub c cl s → s ∈ L) ∧
  ((∀ o ∈ cl, o.Fits) → ch.Sup c cl ∨ ch.Dbl c cl →
    ∃ cl' ⊆ cl, cl'.length ≤ a + 1 ∧ (ch.Sup c cl' ∨ ch.Dbl c cl' ∨ Pair (·.take 62) (ch.Pub c cl')))
/-- Off a pair on 60 bytes, any run shows few strings beside the public ones; unless the run is wide, the rows and their strings are few. -/
def FinderListed : Prop := ∀ (Γ : Game V) T N (ω : Tape T) (τ : Fin N → Tape T),
  (Pair (·.take 60) (Γ.Known ω) ∨ {s | Γ.Known ω s ∧ ¬ ∃ ch ∈ Γ.chain ω, ch.Pub Γ.c (Γ.claims ω) s}.encard ≤ 2 ^ 33 * 2 ^ 44) ∧
  (Γ.Wide ω τ ∨ {a | Γ.Row ω τ a}.encard ≤ 2 ^ 61 ∧ {s | Spelled 0 (Γ.Row ω τ) s}.encard ≤ 2 ^ 61)
def Listed : Prop := PublicListed V ∧ FinderListed V
end ByteValidator
