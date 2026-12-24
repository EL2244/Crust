import Validator.Statement
import ClearCoins.ClearCoins
/-! Clear coins. Game, finder and header are those of the main statement; gaps are taken on Grab; pairs also list Clear (2^11 strings a form).
No signer is modelled and no forgery is bounded: who holds the signing key takes the coin, ring or not; there the claim is that V ran slh.
A V that shuts both routes meets the claim. The prototype makes no address with an unused key half.
Grab does not see a deposit's change, fee or names: only Dev binds them.
Not modelled: that clear coins can move, ripeness, second evidence, a signer's screen, whole calls, a reading in bits. -/
open Classical
namespace ByteValidator
variable {V : Validator} {U T N : ℕ} (P : Play V U) (ω : Tape T) (τ : Fin N → Tape T)
def Play.Grab : Prop := ∃ o R, P.Ends ω o R ∧ o.N.Fits ∧ ∀ ch ∈ parse o.c o.bs,
  o.N.Grab o.c o.bs ch fun Y m => ∃ u, Y = P.Y u ∧ ∀ n, P.Marks ω n → n.u ≠ u ∨ n.m ≠ m
def Play.Pairs : Prop := ∃ o R, P.Ends ω o R ∧ let C := o.N.Clear o.c o.bs; Pair nmf (fun s => C s ∨ P.Known ω s) ∨
  Pair (·.take 60) fun s => C s ∨ (∃ ω', P.Seen ω τ true ω' ∧ P.Known ω' s) ∨ Spelled 0 (P.Row ω τ) s
def Owned (W : Warden) : Prop := (∀ c files r g bs, W.run c files r g bs ≠ none → ∀ ch ∈ parse c bs, ch.Even) ∧
  ∀ U (X : World W U) M, 0 < X.N → X.Z.Tries M → let T : ℝ := X.T; let p := fun n => X.pr n Play.Grab
  p 0 ≤ |p 1 - p 2| + 2 * X.pr 3 Play.Shade + |p 3 - p 4| + |p 5 - p 6| + M * U / 2 ^ 119 + T / 2 ^ 125 + 128 * (T + U + 1) ^ 2 / 2 ^ 256 +
    1 / 2 ^ 110 + 1025 * T / X.N + X.avg 6 fun P ω τ => if P.Pairs ω τ then 1 else 0
end ByteValidator
