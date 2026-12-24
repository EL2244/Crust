import PlantedClique.TensorPca.Precision.Sampler
import PlantedClique.TensorPca.Protocol
import PlantedClique.Signs.Completion

/-!
# One run, in finite precision (our version of Construction 14.15)

This is Construction 14.5 with the noise, the secret vectors and the messages rounded at random. Each message has at
least `w` places fewer than the one before it, so that earlier rounding errors hardly ever change it. The noise and the
secret vectors have `S` places, which is more than any message has. The filter is finite already, and is not rounded.

The paper also fixes the arithmetic between two roundings. We use exact formulas there, since a machine can evaluate
them to any precision. But it has to do so on all inputs, so the three operations that are not continuous everywhere,
the direction, the sign and the polar factor, are changed where they are unstable.
-/

noncomputable section

namespace PlantedClique.Pca.Rounded

open CliqueToHypergraph Matrix

variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C] {k n w S : ℕ}

/-! ## Stable operations -/

/-- The direction of `x`, provided that its length is at least `1 / 2 ^ S`. -/
protected def unit (S : ℕ) (x : I → ℝ) : I → ℝ := (2 ^ S / max 1 (2 ^ S * l2Norm x)) • x

/-- A coin that is certain to show the sign of `y`, provided that `|y|` is at least `1 / 2 ^ S`. -/
protected def sign (S : ℕ) (y : ℝ) : Law Bool := coin (2 ^ S * y)

/-- The matrix (ZᵀZ)^(-1/2), provided that ZᵀZ is within 1/4 of the identity. -/
protected def whitening [DecidableEq J] (Z : Matrix I J ℝ) : Matrix J J ℝ :=
  cfc (fun x => (√(1 - x))⁻¹) (shrink (1 - Zᵀ * Z))

/-- The polar factor of `Z`, provided that its singular values are close to those of a tall Gaussian matrix. -/
protected def polar [DecidableEq J] (Z : Matrix I J ℝ) : Matrix I J ℝ :=
  ((√(Fintype.card I))⁻¹ • Z) * Rounded.whitening ((√(Fintype.card I))⁻¹ • Z)

/-! ## Random vectors and noise -/

/-- A uniform unit vector, to `S` places. -/
protected def sphere (S : ℕ) (I : Type) [Fintype I] : Law (Digits S I) :=
  (roundedGaussian S I).bind fun g => rounded S (Rounded.unit S (entries g))

/-- The matrix `A` plus Gaussian noise, to `L` places. -/
protected def withNoise (S L : ℕ) (A : Matrix I J ℝ) : Law (Digits L (I × J)) :=
  (roundedGaussian S (I × J)).bind fun G => roundedMatrix L (A + mat (entries G))

/-! ## The turns -/

/-- The basis that the coins `o` and `G` give to a speaker who holds `v`. -/
protected def basis [DecidableEq I] [DecidableEq J] (v : I → ℝ) (o : Digits S J) (G : Digits S (I × J)) :
    Matrix I J ℝ :=
  Rounded.polar (spanning (Rounded.unit S v) (entries o) (mat (entries G)))

variable (J) in
/-- A random basis of a subspace that contains `v`, to `L` places, and the coordinates of `v` in it, to `S` places. -/
protected def announce [DecidableEq I] [DecidableEq J] (S L : ℕ) (v : I → ℝ) : Law (Digits L (I × J) × Digits S J) :=
  (Rounded.sphere S J).bind fun o => (roundedGaussian S (I × J)).bind fun G =>
    (roundedMatrix L (Rounded.basis v o G)).prod (rounded S ((Rounded.basis v o G)ᵀ *ᵥ v))

/-- The basis that leaves `t` turns to go, as it is sent. -/
abbrev Sent (n w t : ℕ) : Type := Digits ((t + 1) * w) (Fin (n ^ (t + 1)) × Fin (n ^ t))

/-- A secret vector with `n ^ t` entries, as a party holds it. -/
abbrev Held (n S t : ℕ) : Type := Digits S (Fin (n ^ t))

/-- One turn. The speaker projects the secret `x` onto the last basis `B`, and announces a subspace that contains it. -/
def speak (n w S t : ℕ) (B : Sent n w (t + 1)) (x : Held n S (t + 2)) : Law (Sent n w t × Held n S t) :=
  Rounded.announce (Fin (n ^ t)) S ((t + 1) * w) ((mat (entries B))ᵀ *ᵥ entries x)

/-- The last `t` turns, and then the signs of the numbers of the last speaker and of the last listener. Only one
dimension is left by then, so each of the two sums has one term. -/
protected def turns (n w S t : ℕ) (σ : State (Sent n w) (Held n S) t) : Law (Turns (Sent n w) t × Bool × Bool) :=
  (takeTurns (speak n w S) t σ).bind fun (sent, B, x, y) =>
    (Rounded.sign S (∑ i, entries y i)).bind fun α =>
      (Rounded.sign S (∑ i, ((mat (entries B))ᵀ *ᵥ entries x) i)).map fun β => (sent, α, β)

/-! ## One node -/

/-- Alice's first message, Bob's reply, and the turns. -/
abbrev Transcript (n w t : ℕ) (C : Type) : Type :=
  Digits ((t + 3) * w) (Fin (n ^ (t + 1)) × C) × Digits ((t + 2) * w) (Fin (n ^ t) × Fin (n ^ (t + 1))) ×
    Turns (Sent n w) t

/-- The conversation at one node, with the signs of the two last numbers. For odd `t` the first sign is Alice's. She
treats the polar factor of Bob's reply as if he had sent it as a basis. -/
protected def conversation (n w S t : ℕ) (s : ℝ) (φ ψ : C → ℝ) : Law (Transcript n w t C × Bool × Bool) :=
  (Rounded.sphere S (Fin (n ^ (t + 1)))).bind fun c =>
  (Rounded.withNoise S ((t + 3) * w) (√((n : ℝ) ^ (t + 1)) • vecMulVec (entries c) φ)).bind fun Y =>
  (Rounded.sphere S (Fin (n ^ t))).bind fun d =>
  (Rounded.withNoise S ((t + 2) * w) (s • vecMulVec (entries d) (mat (entries Y) *ᵥ ψ))).bind fun X =>
  (roundedMatrix ((t + 1) * w) (Rounded.polar (mat (entries X))ᵀ)).bind fun B =>
  (Rounded.turns n w S t (B, c, d)).map fun r => ((Y, X, r.1), r.2)

/-! ## All nodes -/

/-- The number of turns is odd, so Alice speaks last as well as first. -/
theorem turnCount_odd (hk : 1 ≤ k) : turnCount k % 2 = 1 := by
  have := Nat.one_le_pow 2 k hk
  rw [turnCount]
  omega

/-- The number `w = 900 M` of places that are given up with each message. The paper makes do with `n`, since it shows
that Bob's last number is rarely below `2 ^ (-n)` in absolute value. Our bound in `Stability` is only `512 ^ (-M)`. -/
def lostPlaces (k n : ℕ) : ℕ := 900 * n ^ (turnCount k + 1)

/-- The number `S` of places of the noise and of the secret vectors. -/
def places (k n : ℕ) : ℕ := (turnCount k + 4) * lostPlaces k n

/-- What Eve sees of one node. -/
abbrev NodeView (k n : ℕ) : Type := Transcript n (lostPlaces k n) (turnCount k) (Triple (side k n))

/-- What Eve sees of a run. -/
abbrev View (k n : ℕ) : Type := Fin k → NodeView k n

instance : Complexity.Bits (View k n) := inferInstance

/-- The parties draw their signals, multiply them by the signs `a` and `b`, and converse at all nodes in parallel. -/
protected def exchange (H : Network k) (n : ℕ) (r : ℝ) (a b : Fin k → Bool) :
    Law (Fin k → NodeView k n × Bool × Bool) :=
  ((Rounded.sphere (places k n) (Fin (side k n))).iid H.Edge).bind fun x =>
  ((Rounded.sphere (places k n) (Fin (side k n))).iid H.Edge).bind fun y => Law.pi fun u =>
    Rounded.conversation n (lostPlaces k n) (places k n) (turnCount k) (bobStrength k n / 3)
      ((r * sgn (a u)) • nodeTensor H (fun e => entries (x e)) u) (sgn (b u) • nodeTensor H (fun e => entries (y e)) u)

/-- The transcript and the outputs `A` and `B`. A party's output is the sign that it has written, times the signs of its
last numbers. Signs are Booleans, so `==` is their product. -/
def conclude {V : Type} (τ : Bool) (a b : Fin k → Bool) (o : Fin k → V × Bool × Bool) : (Fin k → V) × Bool × Bool :=
  (fun u => (o u).1, τ == signProduct fun u => a u == (o u).2.1, signProduct fun u => b u == (o u).2.2)

/-- Our version of **Construction 14.15.** One run gives the transcript, Alice's output and Bob's output. -/
def run (H : Network k) (n : ℕ) : Law (View k n × Bool × Bool) :=
  (aliceFilter k n).bind fun (r, τ) => (unif _).bind fun a => (unif _).bind fun b =>
    (Rounded.exchange H n r a b).map (conclude τ a b)

end PlantedClique.Pca.Rounded
