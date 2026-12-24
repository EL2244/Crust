import ThreeXors.Background.Library
import ThreeXors.Background.Arithmetic.SubexponentialSize
import Foundations.PolyTime.Search.Field
import Foundations.Prob.Bernoulli
import Foundations.Prob.Bias
import Foundations.Prob.Given
import Foundations.Prob.ParityGap

/-! Defines `CodesAt δ`: for all large n, some distribution on keys of polynomial length gives a table on n bits
that is pseudorandom against circuits of size about 2^(n^δ). A branching program and a circuit of polynomial size
compute each entry from the key and the point. -/

open scoped Classical

noncomputable section
namespace Pke.WeakPrfs
open Filter Notions Pke.IndependentFactors

def CodesAt (δ : ℝ) : Prop := ∃ c : ℕ, 2 ≤ c ∧ ∀ᶠ n : ℕ in atTop, ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (dk : Ω → V (n ^ c))
  (ev : V (n ^ c) → V n → F2), HasProg (fun p : V (n ^ c) × V n => ev p.1 p.2) (n ^ c) ∧
    HasCirc (fun p : V (n ^ c) × V n => ev p.1 p.2) (n ^ c) ∧ Pseudorandom (level δ n) (1 / level δ n) fun ω => ev (dk ω)

end Pke.WeakPrfs
