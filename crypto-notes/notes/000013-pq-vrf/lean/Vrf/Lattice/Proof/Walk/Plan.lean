import Vrf.Lattice.Statement.Attempt
import Vrf.Lattice.Proof.Draw.Plan
import Vrf.Aborts.Statement
/-! # The end of the walk, and attempts in the form of Vrf.Aborts, step by step -/
noncomputable section
namespace Vrf.Lattice.Walk
open Classical Common Core Vrf.Streams Streams
variable (P : Params)

/-- What Lemma 5 uses of the parameters. -/
structure Fits : Prop where
  (var : 0 < P.var) (κ : 0 < P.κ) (μ : P.logμ ≤ 8) (bits : P.T ≤ 8 * P.stream)

/-! ## Survival -/
/-- The Gaussian of a coefficient of c, and its chance of an even value. -/
def wide : PMF ℤ := gauss √(P.var / P.κ)
def evenShare : ℝ := mass (wide P) {a | Even a}
/-- A coefficient of c at the end of a walk: the Gaussian, with odd values kept by the chance 1/μ. -/
def damped : PMF ℤ := (given (both (wide P) (chanceOf P.μ⁻¹)) fun a => Even a.1 ∨ a.2).map Prod.fst
/-- The end of a walk that survives. -/
def survivor : PMF (State P) :=
  Draw.parts P (damped P) (gauss √P.var) (gauss √(P.var * P.L1.Λ)) (gauss √(P.var * P.L2.Λ))
/-- The chance of survival, exactly and against ((1 + 1/μ)/2)^T. -/
def Survives : Prop := ∀ P, Fits P → let e := evenShare P; let s := ((1 + P.μ⁻¹) / 2) ^ P.T
  1 / 2 ≤ e ∧ survival P = ((e + (1 - e) / P.μ) / (2 * e)) ^ P.T ∧ survival P ≤ s ∧
  (4 * P.κ ≤ P.var → (1 - 5 * P.T * TableGauss.ripple (P.var / P.κ / 4)) * s ≤ survival P)

/-! ## Attempts -/
/-- What an attempt reads beside the secrets. -/
structure Known where
  (K : Head P) (K7 : Binding P) (pk : Bytes) (x : Input) (b : Vec P.n6) (claim : Bytes)
abbrev Request := Secrets P × Known P
variable {P}
/-- Honest key material from any matrices, under small and short secrets, with a clear claim. -/
def Honest (r : Request P) : Prop := r.1.Small ∧ r.1.Short P.a ∧ r.1.s0.inner r.1.s0 = P.weight ∧
  (∃ A A7, r.2.K = .make A r.1 ∧ r.2.K7 = .make A7 r.1) ∧
  (∃ n, 1 ≤ n ∧ n ≤ P.longest ∧ r.2.claim = prefixClaim P (dot P r.2.b r.1.k) n) ∧ Clear P r.2.claim
/-- The input of H(1, first message) for a state. -/
def Known.point (u : Known P) (y : State P) : Bytes := hashIn P u.pk u.x 1 (y.message u.K u.K7 u.b u.claim)
def Known.judge (u : Known P) : Option (State P) → Verdict P := Lattice.judge u.K u.K7 u.b u.claim
def point (r : Request P) : State P → Bytes := r.2.point
def shown : Verdict P → Bool | .passed .. => true | _ => false
variable (P)
/-- The prover as specified, on uniform coins. -/
def specified (rule : Rule) : Aborts.Prover P.Stream (Request P) (State P) (Verdict P) where
  start _ := (unif P.Stream).map (drawState P)
  verdict r y s := (each P.T fun _ => anyWord P.coin).map fun u => r.2.judge (walk rule r.1 (challenge s) u y)
/-- The exact prover. -/
def exact : Aborts.Prover P.Stream (Request P) (State P) (Verdict P) where
  start _ := Draw.exact P
  verdict r y s := (exactWalk r.1 (challenge s) y).map r.2.judge
variable {P}
/-- An attempt simulated with no secret: the end is drawn directly, and the hash is set at the first message of a shown end. -/
def simulate (u : Known P) : PMF (Verdict P × Option (Bytes × P.Stream)) := do
  let v := u.judge (← ends P); let s ← unif P.Stream
  pure (v, match v with | .passed y _ => some (u.point y, overBits s fun j => decide (Odd (y.1 j))) | _ => none)
/-- Step 4 of Theorem 4: exact attempts have the simulator's law. -/
def Simulated : Prop := ∀ P : Params, P.Sized → P.logμ ≤ 8 → ∀ r : Request P, Honest r →
  (exact P).joint point shown r = simulate r.2
/-- A stream gives the state and, independently, the coins of the walk: an attempt of the scheme is one of `specified`. -/
def Splits : Prop := ∀ P, Long P →
  Draw.drawn P = both ((unif P.Stream).map (drawState P)) (each P.T fun _ => anyWord P.coin)
/-- The premise of Vrf.Aborts.Claim on each honest request, but for the spread of the points. -/
def Ready (P : Params) (e : ℝ) : Prop := ∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧ η₁ + η₂ ≤ 2⁻¹ ^ e ∧ ∀ rule, Precise P rule →
  ∀ r : Request P, Honest r → statDist ((specified P rule).start r) ((exact P).start r) ≤ η₁ ∧
    (∀ y s, statDist ((specified P rule).verdict r y s) ((exact P).verdict r y s) ≤ η₂) ∧
    (exact P).joint point shown r = simulate r.2
end Vrf.Lattice.Walk
