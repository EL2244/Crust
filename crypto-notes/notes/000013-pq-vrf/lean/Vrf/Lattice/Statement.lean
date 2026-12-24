import Vrf.Lattice.Statement.Attempt
import Vrf.Lattice.Statement.Lies
import Vrf.Lattice.Statement.Many
import Vrf.Lattice.Statement.Smooth
import Vrf.Lattice.Statement.Wide
import Vrf.Math.Torus.Statement
/-! # The claims on the lattice VRF, at categories 1, 3 and 5 and at the set of proofs.md, section 9 -/
namespace Vrf.Lattice
open Claims
/-- A claim on each of the four sets. -/
def Sets (claim : Params → Prop) : Prop := claim cat1 ∧ claim cat3 ∧ claim cat5 ∧ claim tight
/-- The same, with a number for each set. -/
def Each {α : Type} (claim : Params → α → Prop) (a b c d : α) : Prop := claim cat1 a ∧ claim cat3 b ∧ claim cat5 c ∧ claim tight d

def Lemma1 : Prop := Torus.Lemma1
def Lemma2 : Prop := Binding.ByLength ∧ Binding.Pinned ∧ Each Exceptions 2751 2449 1934 2751
def Theorem1 : Prop := Sets fun P => ∀ rule, Unique P rule ∧ NoForks P rule
def HonestKeys : Prop := Sets fun P => NoLiesAnySeed P ∧ ∀ rule, NoLies P rule
def Theorem2 : Prop := Sets fun P => Independent P ∧ ∀ rule, Unbiased P rule ∧ UnbiasedLate P rule
def Lemma3 : Prop := DigitsMove ∧ StretchMoves
def Lemma4 : Prop := FanMoves ∧ SameMessage
def Lemma5 : Prop := Draw.ByWeight ∧ Sets WalkEnds ∧ Each ShortKeys 134.5 128.1 131 134.5
def Lemma6 : Prop := Each Precision 103.1 102.3 102 135
def Lemma7 : Prop := Each (fun P e => Unpredictable P e ∧ Tags P e) 1020 1530 2040 1020
def Lemma8 : Prop := SmoothSets
def Theorem3 : Prop := (AllSized ∧ Decodes ∧ Correct ∧ NoFalseProof) ∧
  (Each Walk.Attempt 103.1 102.3 102 135 ∧ Walk.Survival ∧ Each Succeeds 0.174 0.282 0.175 0.152) ∧
  Each (fun P e => Unclear P e ∧ UnclearAt P e) 132.5 194.5 258.5 156.5 ∧
  Each (fun P e => Complete P e ∧ NoGaps P e) 132 128 130 134
/-- A claim at each set and modulus Q′ = 2^logD·q, with the exponents of the root and of the last term. -/
def Moduli (claim : (S : Step6) → [NeZero S.P.q] → ℕ → ℕ → Prop) : Prop :=
  claim ⟨cat1, 144, 11180⟩ 135 99 ∧ claim ⟨cat1, 132, 10830⟩ 135 90 ∧ claim ⟨cat3, 140, 15390⟩ 199 98 ∧
  claim ⟨cat3, 128, 14900⟩ 199 93 ∧ claim ⟨cat5, 148, 20480⟩ 255 98 ∧ claim ⟨cat5, 136, 19860⟩ 255 93 ∧
  claim ⟨tight, 172, 13220⟩ 135 129
def Theorem4 : Prop := Moduli fun S _ root last => S.Secrecy root last ∧ S.Pseudorandom root last ∧ S.Lifts ∧ Step6.TestLifts S.P
def Theorem5 : Prop := Moduli fun S _ root last => S.Unaltered root last ∧ S.Lifts
def ManyKeys : Prop := Moduli fun S _ root last => S.ManyPseudorandom root last ∧ S.ManyUnaltered root last ∧ Step6.ManyLifts S.P
/-- The rows of `Moduli`, with the bounds E and the last terms for Gaussian noise of deviation 3.2. -/
def WideModuli (claim : (S : Step6) → [NeZero S.P.q] → ℕ → ℕ → Prop) : Prop :=
  claim ⟨cat1, 144, 43800⟩ 135 99 ∧ claim ⟨cat1, 132, 42400⟩ 135 88 ∧ claim ⟨cat3, 140, 60400⟩ 199 98 ∧
  claim ⟨cat3, 128, 58400⟩ 199 92 ∧ claim ⟨cat5, 148, 80400⟩ 255 98 ∧ claim ⟨cat5, 136, 77900⟩ 255 91 ∧
  claim ⟨tight, 172, 51900⟩ 135 127
/-- Theorems 4 and 5, if the M further samples of step 6 carry that noise. -/
def WideNoise : Prop := WideModuli fun S _ root last => let ψ := Common.gauss 3.2
  S.SecrecyWith ψ root last ∧ S.PseudorandomWith ψ root last ∧ S.UnalteredWith ψ root last ∧ S.Lifts ∧ Step6.TestLifts S.P

/-! ## Steps whose numbers the page gives -/
/-- The streams of the model are long enough, and give the laws that the proofs take. -/
def Draws : Prop := Streams.Sets ∧ Streams.Plant ∧ Streams.Key ∧ Streams.Coins
/-- The last step of Theorem 3, with the rate, the exponent of Lemma 7, and the exponents of the two chances. -/
def Failures : Prop := Exhausted cat1 0.174 1020 1129 132 ∧ Exhausted cat3 0.282 1530 1957 128 ∧ Exhausted cat5 0.175 2040 1136 130 ∧
  Exhausted tight 0.152 1020 974 134
/-- The search for a failing input, with the chance of a bad key apart. -/
def GapsSplit : Prop := NoGapsBut cat1 134.4 132.4 ∧ NoGapsBut cat3 128 194.4 ∧ NoGapsBut cat5 130.9 258.4 ∧ NoGapsBut tight 134.4 156.4
/-- Claims, fragile values and the numbers of step 6 of Theorem 4. -/
def Rescaling : Prop := Digits ∧ Claims.Unclear ∧ Steady ∧ Rare ∧ Numbers ∧ NoClaim ∧ Meets ∧ ValueIsDot
end Vrf.Lattice
