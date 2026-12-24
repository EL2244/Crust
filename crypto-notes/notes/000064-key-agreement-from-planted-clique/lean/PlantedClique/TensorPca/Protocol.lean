import PlantedClique.Filter
import PlantedClique.TensorPca.Networks
import PlantedClique.TensorPca.Turns.Definitions

/-!
# Sections 14.1 to 14.3. One run, in exact arithmetic

Each party writes a sign into a signal, which has one tensor for each node of a network. At every node they hide their
tensors in noise, along secret directions. Bob's reply brings the two directions into one space, and the parties take
turns at cutting this space down, until each holds one number. The product of these *last numbers* is the inner product
of the directions, and its sign is slightly correlated with the inner product of the two tensors. Around the network,
the inner products of the tensors multiply to a square times the signs of the two signals.

The parameters below are the paper's, but three details of the run differ.
* An edge vector is one uniform unit vector of dimension `m`, and not a tensor product of `p` shorter ones.
* A party gives each node a uniform sign, and the sign of its signal is their product. This yields the same law as
  giving that sign to one node, because negating an edge vector negates both its ends.
* Alice's filter is that of Definition 9.1, and removes the degrees from `k + 1` to `k + D`. The one of Section 14.3
  removes all degrees up to `2 D` other than `k`. The degrees below `k` vanish anyway, by parity.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Matrix

/-! ## Parameters -/

/-- The side `m = n ^ p` of the tensors, where `p = 30 k²`. -/
def side (k n : ℕ) : ℕ := n ^ (30 * k ^ 2)

/-- The number `T - 1` of turns, where `T = 3 p`. -/
def turnCount (k : ℕ) : ℕ := 90 * k ^ 2 - 1

/-- A tensor has `M = m³ = n ^ T` entries. -/
theorem side_pow_three {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : side k n ^ 3 = n ^ (turnCount k + 1) := by
  have := Nat.one_le_pow 2 k hk
  rw [side, turnCount, ← pow_mul]
  exact congrArg (n ^ ·) (by omega)

/-- Alice's filter, with `D = 30 p` steps. It gives her a strength `r` of at most `ρ = n⁻⁴`, and a sign `τ`. -/
def aliceFilter (k n : ℕ) : Law (ℝ × Bool) := filterLaw k (900 * k ^ 2) (1 / (n : ℝ) ^ 4)

/-- Bob's strength `r'`. His reply uses a third of it. -/
def bobStrength (k n : ℕ) : ℝ := 1 / (n : ℝ) ^ (4 * k)

/-- The order `κ = (ρ r') ^ k` of the correlation between the two outputs. -/
def kappa (k n : ℕ) : ℝ := 1 / (n : ℝ) ^ (4 * k * (k + 1))

/-! ## Signals -/

variable {Ω C : Type} [MeasurableSpace Ω] {k m n t : ℕ}

/-- Given a vector on each edge, the node `u` receives the tensor product of the three vectors at `u`. -/
def nodeTensor (H : Network k) (x : H.Edge → Fin m → ℝ) (u : Fin k) (i : Triple m) : ℝ := ∏ l, x (H.edge u l) (i l)

@[fun_prop] theorem measurable_nodeTensor (H : Network k) {x : Ω → H.Edge → Fin m → ℝ} (hx : Measurable x) (u : Fin k) :
    Measurable fun ω => nodeTensor H (x ω) u := by
  unfold nodeTensor; fun_prop

/-- A signal of sign +1, as in **Definition 14.4** but with uniform unit vectors on the edges. -/
def signal (H : Network k) (m : ℕ) : Random (Fin k → Triple m → ℝ) :=
  ((sphere (Fin m)).iid H.Edge).map fun x u => nodeTensor H x u

/-! ## One node -/

/-- The messages at one node, and the numbers with which the parties end. -/
structure Outcome (n t : ℕ) (C : Type) where
  /-- Alice's first message. -/
  Y : Matrix (Fin (n ^ (t + 1))) C ℝ
  /-- Bob's reply. -/
  X : Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ
  /-- The messages of the turns. -/
  bases : Bases n t
  /-- Alice's last number. -/
  α : ℝ
  /-- Bob's last number. -/
  β : ℝ

namespace Outcome

instance : MeasurableSpace (Outcome n t C) := .comap (fun o => (o.Y, o.X, o.bases, o.α, o.β)) inferInstance

private theorem fields : Measurable fun o : Outcome n t C => (o.Y, o.X, o.bases, o.α, o.β) := comap_measurable _

@[fun_prop] theorem measurable_Y : Measurable fun o : Outcome n t C => o.Y := fields.fst
@[fun_prop] theorem measurable_X : Measurable fun o : Outcome n t C => o.X := fields.snd.fst
@[fun_prop] theorem measurable_bases : Measurable fun o : Outcome n t C => o.bases := fields.snd.snd.fst
@[fun_prop] theorem measurable_α : Measurable fun o : Outcome n t C => o.α := fields.snd.snd.snd.fst
@[fun_prop] theorem measurable_β : Measurable fun o : Outcome n t C => o.β := fields.snd.snd.snd.snd

@[fun_prop] theorem measurable_mk {Y : Ω → Matrix (Fin (n ^ (t + 1))) C ℝ}
    {X : Ω → Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ} {Us : Ω → Bases n t} {α β : Ω → ℝ} (hY : Measurable Y)
    (hX : Measurable X) (hU : Measurable Us) (hα : Measurable α) (hβ : Measurable β) :
    Measurable fun ω => mk (Y ω) (X ω) (Us ω) (α ω) (β ω) :=
  measurable_comap_iff.2 (hY.prodMk (hX.prodMk (hU.prodMk (hα.prodMk hβ))))

end Outcome

/-- The matrix `A` plus standard Gaussian noise. -/
def withNoise {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ) : Random (Matrix I J ℝ) :=
  (gaussianMatrix I J).map (A + ·)

@[fun_prop] theorem measurable_withNoise {I J : Type} [Fintype I] [Fintype J] {A : Ω → Matrix I J ℝ}
    (hA : Measurable A) : Measurable fun ω => withNoise (A ω) := by
  unfold withNoise; fun_prop

variable [Fintype C]

/-- The conversation at one node. Alice sends `Y`, Bob replies with `X`, and then come `t` turns, of which Alice takes
the first. Their tensors `φ` and `ψ` are treated as vectors. Hers includes her strength, and he replies at the strength
`s`. The vectors `c` and `d` are their secret directions, and `polar X` is the paper's `F`. -/
def conversation (n t : ℕ) (s : ℝ) (φ ψ : C → ℝ) : Random (Outcome n t C) :=
  (sphere _).bind fun c : Vec n (t + 1) =>
  (withNoise (√((n : ℝ) ^ (t + 1)) • vecMulVec c φ)).bind fun Y =>
  (sphere _).bind fun d : Vec n t =>
  (withNoise (s • vecMulVec d (Y *ᵥ ψ))).bind fun X =>
  (turns (polar X *ᵥ c) d).map fun Us => ⟨Y, X, Us, (polar X *ᵥ c) ⬝ᵥ Us.line, d ⬝ᵥ Us.line⟩

@[fun_prop] theorem measurable_conversation (n t : ℕ) (s : ℝ) {φ ψ : Ω → C → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) : Measurable fun ω => conversation n t s (φ ω) (ψ ω) := by
  unfold conversation; fun_prop

/-! ## All nodes -/

/-- The outcomes at all nodes. -/
abbrev Outcomes (k n : ℕ) := Fin k → Outcome n (turnCount k) (Triple (side k n))

/-- The parties draw their signals, give the nodes the signs `σ` and `σ'`, and converse at all nodes in parallel.
Alice's strength is `r`, so `r = 0` gives a null run. -/
def exchange (H : Network k) (n : ℕ) (r : ℝ) (σ σ' : Fin k → Bool) : Random (Outcomes k n) :=
  (signal H (side k n)).bind fun φ => (signal H (side k n)).bind fun ψ => .pi fun u =>
    conversation n (turnCount k) (bobStrength k n / 3) ((r * sgn (σ u)) • φ u) (sgn (σ' u) • ψ u)

/-- **Construction 14.5,** with the three changes above. This is the mean over one run of `f o a b`, where `o` lists the
outcomes and `a` and `b` are the parties' signs. Bob's is the sign of his signal, and Alice's is `τ` times the sign of
hers. -/
def runMean (H : Network k) (n : ℕ) (f : Outcomes k n → ℝ → ℝ → ℝ) : ℝ :=
  (aliceFilter k n).ex fun (r, τ) => (unif _).ex fun σ => (unif _).ex fun σ' =>
    (exchange H n r σ σ').ex fun o => f o (sgn τ * ∏ u, sgn (σ u)) (∏ u, sgn (σ' u))

/-- The product of the signs of a party's last numbers. The party outputs this times its own sign. -/
def productOfSigns (x : Fin k → ℝ) : ℝ := ∏ u, sgn (0 ≤ x u)

end PlantedClique.Pca
