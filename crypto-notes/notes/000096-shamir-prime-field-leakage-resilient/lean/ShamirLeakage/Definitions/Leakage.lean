import Mathlib
import Shared.Probability.Definitions
import Shared.Algebra.Codes.Defs

/-!
# Shamir's scheme, and adversaries who learn a little about every share

A `Law α` is a probability distribution of finite support, `law X` is the distribution of a function `X` of uniform
coins, and `statDist` is statistical distance.
-/

noncomputable section

namespace ShamirLeakage

variable {F : Type} {n m : ℕ}

/-! ## Secret sharing -/

/-- A way to share a secret among `n` parties: for each secret, the distribution of the vector of shares. -/
abbrev Scheme (F : Type) (n : ℕ) := F → Law (Fin n → F)

/-- The evaluation points of Shamir's scheme are distinct and nonzero. Modulo `p` such points exist just if `n < p`. -/
def ValidPoints [Zero F] (z : Fin n → F) : Prop := Function.Injective z ∧ ∀ i, z i ≠ 0

/-- Shamir's scheme with threshold `t`. Party `i` receives the value at `z i` of a polynomial of degree less than `t`,
whose constant term is the secret and whose other coefficients are uniform. -/
def shamir [Field F] [Finite F] (t : ℕ) (z : Fin n → F) : Scheme F n :=
  fun s => law fun (a : Fin (t - 1) → F) i => s + ∑ j, a j * z i ^ (j.val + 1)

/-! ## Local leakage -/

/-- For each party, an arbitrary function of its share with `m` bits of output. -/
abbrev Leakage (F : Type) (n m : ℕ) := Fin n → F → Fin m → Bool

/-- The best advantage in telling the secret `s` from the secret `s'`, given the leakage from every share. -/
def Scheme.advantage (S : Scheme F n) (L : Leakage F n m) (s s' : F) : ℝ :=
  statDist ((S s).map fun x i => L i (x i)) ((S s').map fun x i => L i (x i))

/-- `(θ, m, ε)`-local leakage resilience, as Benhamouda, Degwekar, Ishai and Rabin define it. The adversary sees the
whole shares of at most `θ` parties, and her leakage functions may depend on them. -/
def Scheme.Resilient (S : Scheme F n) (θ m : ℕ) (ε : ℝ) : Prop :=
  ∀ Θ : Finset (Fin n), Θ.card ≤ θ → ∀ (L : (Θ → F) → Leakage F n m) (s s' : F),
    let view (x : Fin n → F) := (fun j : Θ => x j, fun i => L (fun j => x j) i (x i))
    statDist ((S s).map view) ((S s').map view) ≤ ε

/-- The paper's `c_m`: the distance from the centre of the unit circle to the centre of mass of one of `2 ^ m` equal
arcs. For one bit it is `2 / π`. -/
def arcFactor (m : ℕ) : ℝ := 2 ^ m / Real.pi * Real.sin (Real.pi / 2 ^ m)

/-! ## Adaptive leakage -/

/-- A deterministic adaptive adversary. At each step she takes a party's whole share, or asks for one bit of her choice
about a party's share, and what she does next depends on the answer. -/
inductive Adversary (F : Type) (n : ℕ)
  | stop
  | corrupt (i : Fin n) (next : F → Adversary F n)
  | ask (i : Fin n) (question : F → Bool) (next : Bool → Adversary F n)

/-- The shares that the adversary receives, in order, when the vector of shares is `x`. -/
def Adversary.shares (x : Fin n → F) : Adversary F n → List F
  | stop => []
  | corrupt i next => x i :: (next (x i)).shares x
  | ask i question next => (next (question (x i))).shares x

/-- The bits that the adversary receives, in order, when the vector of shares is `x`. -/
def Adversary.bits (x : Fin n → F) : Adversary F n → List Bool
  | stop => []
  | corrupt i next => (next (x i)).bits x
  | ask i question next => question (x i) :: (next (question (x i))).bits x

/-- No randomized adaptive adversary who makes at most `θ` corruptions and asks at most `q` questions has advantage more
than `ε`. Her view consists of her coins and all the answers. -/
def Scheme.AdaptivelyResilient (S : Scheme F n) (θ : ℕ) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) (coins : Law Ω) (A : Ω → Adversary F n),
    (∀ ω s, ∀ x ∈ (S s).support, ((A ω).shares x).length ≤ θ ∧ ((A ω).bits x).length ≤ q) →
    let view (s : F) := coins.bind fun ω => (S s).map fun x => (ω, (A ω).shares x, (A ω).bits x)
    ∀ s s', statDist (view s) (view s') ≤ ε

/-! ## Codes -/

/-- A uniform word of the coset, through `y`, of the generalized Reed–Solomon code of dimension `k` with evaluation
points `z` and column multipliers `v`. -/
def grsCoset [Field F] [Finite F] (k : ℕ) (z v y : Fin n → F) : Law (Fin n → F) :=
  law fun (a : Fin k → F) i => y i + v i * ∑ j, a j * z i ^ j.val

/-- For `t ≤ n`, the code is maximum distance separable of dimension `t`: its projection to any `t` coordinates is a
bijection. -/
def IsMDS [Field F] (code : LinearCode F (Fin n)) (t : ℕ) : Prop :=
  ∀ T : Finset (Fin n), T.card = t → Function.Bijective fun (x : code) (i : T) => x.val i

end ShamirLeakage
