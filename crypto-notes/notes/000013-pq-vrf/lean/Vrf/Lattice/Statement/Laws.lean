import Vrf.Lattice.Statement.Moves
import Vrf.Lattice.Statement.Draw
import Vrf.Math.Edges.Statement
/-! # The walk, its precision, and unpredictable responses (proofs.md, sections 3 and 4) -/
noncomputable section
namespace Vrf.Lattice
open Classical Common Core Vrf.Streams Streams
variable (P : Params)

/-- ρ(y). -/
def weight (y : State P) : ℝ := Real.exp (-(inner y y : ℤ) / (2 * P.S))
/-- A key is short if N ≤ S/α², for a = α². -/
def Secrets.Short {P : Params} (a : ℝ) (S : Secrets P) : Prop := a * S.norm ≤ P.S
/-- α² for μ = 1 + 2^-7 and for μ = 1 + 2^-8, rounded up. -/
def Params.a : ℝ := if P.logμ = 7 then 1.4167164944 else 1.5603791612
/-- A key is short but for a chance 2^-e. -/
def ShortKeys (e : ℝ) : Prop := mass (idealSecrets P) {S | ¬ S.Short P.a} ≤ 2⁻¹ ^ e
/-- The exact walk under the bits `ch`: the series are summed to infinity, and the coin is a real number. -/
def exactWalk {P : Params} (S : Secrets P) (ch : Fin P.T → ℤ) : State P → PMF (Option (State P)) :=
  Math.Edges.walk (move S) (fun j y => Math.Edges.exact P.S S.norm P.μ (inner y (move S j))) (ch · ≠ 0)
/-- True with the chance r. -/
def chanceOf (r : ℝ) : PMF Bool := PMF.bernoulli (min 1 r.toNNReal) (min_le_left _ _)
/-- The end of a walk, drawn with no key: a state by weight, kept with the chance (2·Pr[even])^-T·μ^-(odd coefficients of c). -/
def ends : PMF (Option (State P)) := do
  let γ := gauss √(P.var / P.κ)
  let y ← Draw.parts P γ (gauss √P.var) (gauss √(P.var * P.L1.Λ)) (gauss √(P.var * P.L2.Λ))
  let keep ← chanceOf (1 / ((2 * mass γ {a | Even a}) ^ P.T * P.μ ^ (Finset.univ.filter fun j => Odd (y.1 j)).card))
  pure (if keep then some y else none)
/-- **Lemma 5.** Under a short key and a uniform answer of the hash, the exact walk ends by the law `ends`, which has the
stated masses. The challenge is then c modulo 2, and the rest of the answer is uniform. -/
def WalkEnds : Prop := (∀ y, (ends P (some y)).toReal =
    weight P y / (2 ^ P.T * P.μ ^ (Finset.univ.filter fun j => Odd (y.1 j)).card * ∑' y', if ∀ j, Even (y'.1 j) then weight P y' else 0)) ∧
  ∀ S : Secrets P, S.Short P.a →
    (do let y ← Draw.exact P; let s ← unif P.Stream; let e ← exactWalk S (challenge s) y; pure (e.map (·, s)) : PMF _) =
    (do let e ← ends P; let s ← unif P.Stream; pure (e.map fun y => (y, overBits s fun j => decide (Odd (y.1 j)))))
/-- **Lemma 6,** in two parts with η₁ + η₂ ≤ 2^-e: the draw, and the walk from any state under any bits. -/
def Precision (e : ℝ) : Prop := ∃ η₁ η₂ : ℝ, η₁ + η₂ ≤ 2⁻¹ ^ e ∧ Draw.Close P η₁ ∧
  ∀ rule, Precise P rule → ∀ S : Secrets P, S.Short P.a → S.s0.inner S.s0 = P.weight → ∀ ch y,
    statDist ((each P.T fun _ => anyWord P.coin).map fun u => walk rule S ch u y) (exactWalk S ch y) ≤ η₂

/-! ## Responses stay unpredictable -/
/-- The matrices A_1 to A_6 and A_7, and the vector b, as the hash draws them. -/
def sharedLaw : PMF (Shared P) := (unif (Fin 6 → P.Stream)).map (Shared.draw P)
def bindingLaw : PMF (Mat 1 P.bind P.n6) := (unif P.Stream).map (Mat.draw _ _ _ P.q)
def inputLaw : PMF (Vec P.n6) := (unif P.Stream).map (inputVec P)
/-- A state by weight, for a fixed c. -/
def withC (c : Fin P.T → ℤ) : PMF (State P) := (Draw.exact P).map fun y => (c, y.2)
/-- The result of layer 1. -/
def State.first {P : Params} (y : State P) (K : Head P) : Vec P.n1 :=
  ((P.L1.digits (masked y.2.2.1) (K.K1.phase (low y.1) y.2.1)).run ()).1
def Agree4 {n : ℕ} (z z' : Vec n) : Prop := ∀ i k, z i k ≡ z' i k [ZMOD 4]
/-- The chance of an event of the key and two states with the same c. -/
def twice (S : Secrets P) (c : Fin P.T → ℤ) (E : Head P → Binding P → State P → State P → Prop) : ℝ :=
  mass (do pure (← sharedLaw P, ← bindingLaw P, ← withC P c, ← withC P c))
    {r | E (.make r.1 S) (.make r.2.1 S) r.2.2.1 r.2.2.2}
/-- **Lemma 7.** -/
def Unpredictable (e : ℕ) : Prop := ∀ S c, let ε : ℝ := 2⁻¹ ^ e; let v (K : Head P) (y : State P) := y.stretch K
  twice P S c (fun _ _ y y' => Agree4 y.2.1 y'.2.1) ≤ ε ∧ twice P S c (fun K _ y y' => Agree4 (y.first K) (y'.first K)) ≤ ε ∧
  twice P S c (fun K _ y y' => v K y = v K y') ≤ ε ∧
  (∀ j < 4, twice P S c (fun K _ y y' => fan3 K (low c) (v K y) j = fan3 K (low c) (v K y') j) ≤ ε) ∧
  (∀ j < 16, twice P S c (fun K _ y y' => fan4 K (low c) (v K y) j = fan4 K (low c) (v K y') j) ≤ ε) ∧
  (∀ j < 64, twice P S c (fun K _ y y' => fan5 K (low c) (v K y) j = fan5 K (low c) (v K y') j) ≤ ε) ∧
  (∀ j < P.T, twice P S c (fun K _ y y' => Agree4 (y.expand K j) (y'.expand K j)) ≤ ε) ∧
  twice P S c (fun K K7 y y' => bindCells K7 c (y.expand K) = bindCells K7 c (y'.expand K)) ≤ ε
/-- The largest chance of a value of an attempt's binding cells. -/
def heaviest {P : Params} (K : Head P) (K7 : Binding P) : ENNReal := ⨆ t, (Draw.exact P).map (fun y => bindCells K7 y.1 (y.expand K)) t
/-- The remark after Lemma 7: its mean over the matrices is at most 2^-(e/2), and it passes 2^-((e - 170)/2) for a share 2^-170 at most. -/
def Tags (e : ℕ) : Prop := ∀ S, let keys : PMF _ := do pure (Head.make (← sharedLaw P) S, Binding.make (← bindingLaw P) S)
  mean keys (fun k => heaviest k.1 k.2) ≤ 2⁻¹ ^ (e / 2) ∧ mass keys {k | 2⁻¹ ^ ((e - 170) / 2) < heaviest k.1 k.2} ≤ 2⁻¹ ^ 170
end Vrf.Lattice
