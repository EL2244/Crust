import PlantedClique.Parameters
import PlantedClique.Turns
import PlantedClique.Signs.Definitions
import PlantedClique.Signs.Completion

/-!
# The conversation on one edge (Construction 9.3)

Alice has a signal φ, and Bob has a signal ψ and a signed strength θ. A state consists of a public matrix B and two
secret vectors x and y, and its *value* is yᵀ B x, normalized. The first two messages put a multiple of θ ⟨φ, ψ⟩ into
the mean of the value. Each round passes the value on to vectors that are `n` times shorter, and at the end Alice draws
a sign whose mean is the value divided by ν.

The rounds are counted down, and each vector and matrix has its own size, where the paper pads them all to M × M. The
completion (A, A′) is exact, as `Signs/Completion.lean` explains.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Matrix

namespace Params

variable (L : Params)

/-! ## Secrets and messages -/

/-- The coordinates that remain when there are `t` turns to go. -/
abbrev Dim (t : ℕ) : Type := Fin (L.n ^ t)

/-- A secret vector is kept as `K` signs for each entry, and `rowSum` gives the vector. -/
abbrev Secret (t : ℕ) : Type := L.Dim t × Fin L.K → Bool

/-- Bob's reply and the messages of the rounds are matrices of signs, `n` times as wide as they are high. -/
abbrev Message (t : ℕ) : Type := L.Dim t × L.Dim (t + 1) → Bool

/-- A fresh secret vector, and a noisy copy of it. Only the copy enters the party's next message. Its extra noise will
absorb the difference between sums of signs and Gaussians. -/
def fresh (t : ℕ) : Law (L.Secret t × (L.Dim t → ℝ)) :=
  (unif (L.Secret t)).bind fun x => (noisyCopy L.K' (rowSum x)).map fun c => (x, c)

/-! ## The first two messages -/

/-- The cells of one edge. -/
abbrev Cell : Type := Fin L.m × Fin L.m

/-- Alice's first message has `K'` signs for each entry of an m² × m² matrix. -/
abbrev First : Type := (L.Dim (L.R + 1) × L.Cell) × Fin L.K' → Bool

/-- **Step 1.** Alice sends her signal `φ` along the secret direction `c`. -/
def first (c : L.Dim (L.R + 1) → ℝ) (φ : L.Cell → ℝ) : Law L.First :=
  (noise L.K (L.Dim (L.R + 1) × L.Cell)).bind fun G => spread L.K' (L.ρ • outer c φ + G)

/-- The factor by which Bob scales his reply, if his signed strength is `θ`. -/
abbrev replyScale (θ : ℝ) : ℝ := θ * L.ρ / (L.ν ^ 2 * L.m)

/-- **Step 2.** Bob sends a vector `ξ` along the secret direction `d`, at the signed strength `θ`. -/
def reply (θ : ℝ) (d : L.Dim L.R → ℝ) (ξ : L.Dim (L.R + 1) → ℝ) : Law (L.Message L.R) :=
  signs (L.replyScale θ • outer d ξ)

/-- Alice's first message `Y`, and the state (X, x₀, y₀) after Bob's reply. His vector ξ is her matrix applied to his
signal. -/
def opening (φ ψ : L.Cell → ℝ) (θ : ℝ) : Law (L.First × State L.Message L.Secret L.R) :=
  (L.fresh (L.R + 1)).bind fun alice => (L.fresh L.R).bind fun bob =>
    (L.first alice.2 φ).bind fun Y => (L.reply θ bob.2 (mat (rowSum Y) *ᵥ ψ)).map fun X => (Y, X, alice.1, bob.1)

end Params

/-! ## The rounds -/

variable {I J J' : Type} [Fintype I] [Fintype J] [Fintype J'] [DecidableEq J]

/-- The paper's α, which makes the next formula a reflection. -/
def gain (ω : J' → ℝ) : ℝ := 2 / (1 + ω ⬝ᵥ ω)

/-- The paper's W. The bias of a round is too strong to be simply added to noise. Instead, append `x` to `G` as an extra
column, reflect every row in the hyperplane orthogonal to (ω, -1), and drop that column again. The result has the mean
α x ωᵀ, but it looks like pure noise to anyone who knows nothing of `x`. -/
def reflect (G : Matrix I J' ℝ) (x : I → ℝ) (ω : J' → ℝ) : Matrix I J' ℝ := G + gain ω • vecMulVec (x - G *ᵥ ω) ω

namespace Params

variable (L : Params) {t : ℕ}

/-- The paper's A₀: a message, scaled so that its norm is almost always small. -/
def scaled (B : L.Message t) : Matrix (L.Dim t) (L.Dim (t + 1)) ℝ :=
  (L.ν * √(L.n ^ (t + 1) : ℕ))⁻¹ • mat fun q => sgn (B q)

/-- The paper's ω: a noisy copy, scaled to a length of about 1 / ν. -/
def direction (c : L.Dim t → ℝ) : L.Dim t → ℝ := (L.ν * √(L.n ^ t : ℕ))⁻¹ • c

/-- The matrix Msg(A W + A′ G₂)ᵀ, which is biased in the direction ω (A x)ᵀ. -/
def tell (A : Matrix J I ℝ) (x : I → ℝ) (ω : J' → ℝ) : Law (J' × J → Bool) :=
  (noise L.K (I × J')).bind fun G => (noise L.K (J × J')).bind fun G₂ =>
    message L.K' L.ν fun q => (A * reflect (mat G) x ω + complement A * mat G₂) q.2 q.1

/-- **Step 3.** One round. The speaker has heard `B` and holds `x`. The result is a message and a shorter secret. -/
def speak (t : ℕ) (B : L.Message (t + 1)) (x : L.Secret (t + 2)) : Law (L.Message t × L.Secret t) :=
  (L.fresh t).bind fun new => (L.tell (shrink (L.scaled B)) (rowSum x) (L.direction new.2)).map fun Z => (Z, new.1)

/-! ## The whole conversation -/

/-- **Step 4.** The value yᵀ B x of the state (B, x, y), normalized. -/
def value (σ : State L.Message L.Secret t) : ℝ := L.ν * (rowSum σ.2.2 ⬝ᵥ L.scaled σ.1 *ᵥ rowSum σ.2.1) / √(L.n ^ t : ℕ)

/-- What Eve sees of one edge: the first two messages, the rounds, and Bob's last secret. -/
abbrev View : Type := L.First × L.Message L.R × Turns L.Message L.R × L.Secret 1

/-- **Steps 3 and 4.** The rounds follow the opening. Their number is odd, so it is Bob's turn afterwards. He reveals
his last secret, and Alice computes the value and draws her sign. Here `r.1` holds the messages of the rounds, and `r.2`
is the last state (B, x, y), whose x is Bob's. -/
def finish (o : L.First × State L.Message L.Secret L.R) : Law (L.View × Bool) :=
  (takeTurns L.speak L.R o.2).bind fun r =>
    (randomSign (L.value r.2 / L.ν)).map fun a => ((o.1, o.2.1, r.1, r.2.2.1), a)

/-- The transcript of one edge, and Alice's sign for it. -/
def edge (φ ψ : L.Cell → ℝ) (θ : ℝ) : Law (L.View × Bool) := (L.opening φ ψ θ).bind L.finish

/-- What the analysis of an edge needs of its inputs. The last condition holds with overwhelming probability, and the
others always. -/
structure Typical (φ ψ : L.Cell → ℝ) (θ : ℝ) : Prop where
  alice : ∀ q, |φ q| ≤ 1
  bob : ∀ q, |ψ q| ≤ 1
  length : ψ ⬝ᵥ ψ = (L.s : ℝ) ^ 2
  strength : |θ| ≤ 1
  overlap : |φ ⬝ᵥ ψ| ≤ L.ν

end Params

end PlantedClique
