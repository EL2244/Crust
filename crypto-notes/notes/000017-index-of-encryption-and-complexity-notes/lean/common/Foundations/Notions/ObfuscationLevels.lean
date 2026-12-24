import Foundations.Notions.Obfuscation

/-! # Indistinguishability obfuscation by circuit families of polynomial size -/

noncomputable section
namespace Notions
open Crypto Fin Filter

/-- Each input length `A log t` has an obfuscator, and one polynomial, independent of `A`, bounds the sizes of
obfuscation and of evaluation. -/
def ShortInputObfuscation : Prop :=
  ∃ c, ∀ A, ∃ O : Obfuscator fun t => A * t.log2,
    O.Secure PolySize (· ^ c) ∧ ∀ᶠ t in atTop, HasCircuit (O.eval t) (t ^ c)

/-- There is a polynomial-size obfuscator for all circuits with `t` inputs, `t` gates and `t` outputs that
preserves the function and makes circuits with equal truth tables indistinguishable at size `2 ^ t`. -/
def Obfuscation : Prop :=
  ∃ O : Obfuscator fun t => t, (PolySize O.obf ∧ PolySize O.eval) ∧
    (∀ t (c : Description t t t) ρ x, O.eval t (append (O.obf t (append c ρ)) x) = c.run x) ∧
    ∀ᶠ t in atTop, ∀ c c' : Description t t t, c.run = c'.run →
      Indistinguishable (fun ρ => O.obf t (append c ρ)) (fun ρ => O.obf t (append c' ρ)) (2 ^ t)

end Notions
