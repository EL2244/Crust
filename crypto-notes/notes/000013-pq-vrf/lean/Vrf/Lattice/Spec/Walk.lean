import Vrf.Lattice.Spec.Coder
import Common.Dist
/-! # SPEC.md section 7: states, the draw, the walk, the bound and the guard -/
namespace Vrf.Lattice
open Common (Bytes)
variable (P : Params)

/-- θ_i = ⌊2^127·Pr[|y| ≥ i]⌋, for coins of 16 bytes. -/
noncomputable def threshold (ν : ℝ) (i : ℕ) : ℕ :=
  ⌊2 ^ (8 * P.coin - 1) * ((Common.gauss √ν).toOuterMeasure {y | (i : ℤ) ≤ |y|}).toReal⌋₊
/-- Gauss(ν) on the integer u. -/
noncomputable def gaussOf (ν : ℝ) (u : ℕ) : ℤ := (-1) ^ u * ({i | 1 ≤ i ∧ u / 2 < threshold P ν i}.ncard : ℕ)

/-- (c, z, m_1, m_2). The last block of m_i belongs to step 3 of Stretch. -/
abbrev State := (Fin P.T → ℤ) × Vec P.n0 × Blocks (P.L1.ℓ + 1) P.n1 × Blocks (P.L2.ℓ + 1) P.n2
variable {P}
/-- X^j·V. -/
def move (S : Secrets P) (j : Fin P.T) : State P := (Pi.single j 1, fun i => X ^ j.val * S.s0 i,
  fun d i => X ^ j.val * Fin.snoc (α := fun _ => Vec P.n1) S.e1 S.s1 d i,
  fun d i => X ^ j.val * Fin.snoc (α := fun _ => Vec P.n2) S.e2 S.s2 d i)
def Vec.inner {n : ℕ} (a b : Vec n) : ℤ := ∑ i, ∑ k, a i k * b i k
def inner (y y' : State P) : ℤ := P.κ * P.L1.Λ * P.L2.Λ * ∑ j, y.1 j * y'.1 j + P.L1.Λ * P.L2.Λ * y.2.1.inner y'.2.1 +
  P.L2.Λ * ∑ d, (y.2.2.1 d).inner (y'.2.2.1 d) + P.L1.Λ * ∑ d, (y.2.2.2 d).inner (y'.2.2.2 d)
def Params.S (P : Params) : ℕ := P.var * P.L1.Λ * P.L2.Λ
/-- N = ⟨V, V⟩. -/
def Secrets.norm (S : Secrets P) : ℤ := P.κ * P.L1.Λ * P.L2.Λ + P.L1.Λ * P.L2.Λ * S.s0.inner S.s0 +
  P.L2.Λ * (∑ d, (S.e1 d).inner (S.e1 d) + S.s1.inner S.s1) + P.L1.Λ * (∑ d, (S.e2 d).inner (S.e2 d) + S.s2.inner S.s2)

variable (P)
/-- Coin number i of an attempt's stream. -/
def coin (s : P.Stream) (i : ℕ) : ℕ := word s (P.coin * i) P.coin
/-- The number of draws of Gauss in an attempt. -/
def Params.draws : ℕ := P.T + 256 * P.n0 + 512 * ((P.L1.ℓ + 1) * P.n1 + (P.L2.ℓ + 1) * P.n2)
/-- Step 1. -/
noncomputable def drawState (s : P.Stream) : State P :=
  let g (i : ℕ) := gaussOf P P.var (coin P s i)
  let mask (lam start i : ℕ) := g (start + 2 * i) + lam * g (start + 2 * i + 1)
  (fun j => 2 * gaussOf P (P.var / (4 * P.κ)) (coin P s j), .of _ g P.T, .of _ _ (mask P.L1.lam (P.T + 256 * P.n0)),
    .of _ _ (mask P.L2.lam (P.T + 256 * P.n0 + 512 * (P.L1.ℓ + 1) * P.n1)))

/-! ## The walk -/
inductive Step | away | back | drop deriving DecidableEq
noncomputable def Params.μ : ℝ := 1 + 2⁻¹ ^ P.logμ
noncomputable def g (N I n : ℤ) : ℝ := Real.exp (-(n ^ 2 * N + 2 * n * |I|) / (2 * P.S))
noncomputable def away (N I : ℤ) : ℝ := ∑ n ∈ Finset.range 24, (-1) ^ n * g P N I (n + 1)
noncomputable def back (N I : ℤ) : ℝ :=
  if -N ≤ I ∧ I < N then ∑ n ∈ Finset.range 24, (-1) ^ n * g P N I (-(n + 1)) else 1 - away P N I
noncomputable def Step.of (u a b : ℝ) : Step := if u < a then .away else if u < a + b then .back else .drop
/-- How an implementation decides a step from N, I and the coin. -/
abbrev Rule := (N I : ℤ) → ℕ → Step
/-- "The three numbers must be right to within 2^-114", for coins of 16 bytes. -/
def Precise (rule : Rule) : Prop := ∀ (N I : ℤ) (u : ℕ), ∃ u' a b : ℝ, let η : ℝ := 2⁻¹ ^ (8 * P.coin - 14)
  |u' - u * P.μ / 256 ^ P.coin| ≤ η ∧ |a - away P N I| ≤ η ∧ |b - back P N I| ≤ η ∧ rule N I u = .of u' a b
/-- The rule with no error. -/
noncomputable def exactRule : Rule := fun N I u => .of (u * P.μ / 256 ^ P.coin) (away P N I) (back P N I)
variable {P}
/-- Step 3, with the challenge bits `ch` and the coins `u`. -/
def walk (rule : Rule) (S : Secrets P) (ch : Fin P.T → ℤ) (u : Fin P.T → ℕ) (y : State P) : Option (State P) :=
  (List.finRange P.T).foldlM (init := y) fun y j => if ch j = 0 then some y else
    let I := inner y (move S j); let ε : ℤ := if 0 ≤ I then 1 else -1
    match rule S.norm I (u j) with
    | .away => some (y + ε • move S j)
    | .back => some (y - ε • move S j)
    | .drop => none

/-! ## The bound and the guard -/
def Bounded (y : State P) : Prop := (∀ j, |y.1 j| ≤ 8) ∧ ∀ i k, |y.2.1 i k| ≤ P.Z
/-- Stretch with the state's masks. -/
def State.stretch (y : State P) (K : Head P) : Vec P.n2 :=
  ((Lattice.stretch K (masked y.2.2.1) (masked y.2.2.2) (low y.1) y.2.1).run ()).1
/-- The vectors z_j of a state. -/
def State.expand (y : State P) (K : Head P) : ℕ → Vec P.n6 := fan K (low y.1) (y.stretch K)
def State.message (y : State P) (K : Head P) (K7 : Binding P) (b : Vec P.n6) (claim : Bytes) : Bytes :=
  firstMessage K7 b claim y.1 (y.expand K)
/-- h(j, τ). -/
def odds (c : R) (j τ : ℕ) : ℕ := (Finset.univ.filter fun n : Fin 256 => n.val % τ = j % τ ∧ c n % 2 = 1).card
/-- a keeps h from the ends of W. -/
def Keeps (a h W : ℤ) : Prop := h ≤ a ∧ a < W - h
/-- The first two guards, at one layer of Fan with the input z. -/
def FanGuard (q Δ p τ : ℕ) {r n n' : ℕ} (K : Layer r n n') (c : R) (z : ℕ → Vec n') : Prop :=
  (∀ j < τ, ∀ a i k, Keeps (fanPhase q τ K c z j a i k % Δ) (odds c j τ) Δ) ∧
  ∀ j < r * τ, ∀ i k, Keeps (fanLayer q Δ τ K c z j i k) (odds c j (r * τ)) p
/-- Step 5. -/
def Guard (y : State P) (K : Head P) (K7 : Binding P) (b : Vec P.n6) (claim : Bytes) : Prop :=
  let c := low y.1; let z := y.stretch K; let U : ℤ := P.unit claim.length
  FanGuard P.q P.Δ P.p 1 K.K3 c (fun _ => z) ∧ FanGuard P.q P.Δ P.p 4 K.K4 c (fan3 K c z) ∧
  FanGuard P.q P.Δ P.p 16 K.K5 c (fan4 K c z) ∧ FanGuard P.q P.Δ P.p 64 K.K6 c (fan5 K c z) ∧
  ∀ j : Fin P.T, (∀ i k, Keeps (bindPhase K7 (y.1 j) (fan K c z j) i k % P.Δ) (y.1 j % 2) P.Δ) ∧
    ∀ i, Keeps (valuePhase b claim (y.1 j) (fan K c z j) i % (P.G * U)) (y.1 j % 2 * (U / 2)) (P.G * U)
end Vrf.Lattice
