import BeyondAlekhnovich.Definitions

/-! # A kinder world: pads and labels

The paper's Section 2 shows how two secret-key objects combine into a public key. This file defines the two objects.

The scheme of that section is also the scheme of note 000053 on LPN beyond Alekhnovich's barrier, and we take these definitions from
there:
- `Mat N` is the type of binary N × N matrices, and `combine T s` is T(s) = Σ sᵢ Tᵢ;
- `IsBorderNoise u v E` says that the list E is a product of inner dimension u + v;
- `HidesSecret` is the goal, that (T, T(s) + E) be pseudorandom when T, s and E are independent;
- `scheme` is the three-line scheme, and `LPN` is that note's assumption.

The security parameter λ is written n, and the paper's hidden bit c₁ is c₀. Attackers are circuits, and so are the reductions. These
can take pads and hint problems as advice, so only the product of a pad, which the scheme uses, needs an efficient sampler. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Filter Complexity Cryptography BeyondAlekhnovich

/-! ## Pads -/

/-- The factor P = (P₁, P₂), which all the members of a product share. -/
abbrev Left (N r : ℕ) : Type := Matrix (Fin N) (Fin r) F2 × Matrix (Fin r) (Fin N) F2

/-- The factor Q, with a pair (Q₁, Q₂) for each of M members. -/
abbrev Right (M N r : ℕ) : Type := Fin M → Matrix (Fin r) (Fin N) F2 × Matrix (Fin N) (Fin r) F2

/-- The **product** PQ is a list of M matrices. Its inner dimension is 2r. -/
def product {M N r : ℕ} : Left N r × Right M N r → Fin M → Mat N :=
  fun (P, Q) j => P.1 * (Q j).1 + (Q j).2 * P.2

/-- A **pad** consists of a key ψ of k bits, a tuple G of k elements of V, and the factors of a product. They are drawn together,
and may be correlated in any way. -/
structure Pad (k : ℕ) (V Factors : Type) : Type where
  key : Str k
  tuple : Fin k → V
  factors : Factors

/-- The pair (G, Y) with Y = G(ψ) + PQ, which is to be pseudorandom. -/
def Pad.view {k : ℕ} {V Factors : Type} [AddCommGroup V] [Module F2 V] (mul : Factors → V) (p : Pad k V Factors) :
    (Fin k → V) × V :=
  (p.tuple, combine p.tuple p.key + mul p.factors)

/-- There are pads with keys of k bits, for lists of M matrices of size N × N and products of inner dimension 2r. All four sizes
are functions of the security parameter. Of a pad, only the product has to be drawn in polynomial time. -/
def PadsExist (k M N r : ℕ → ℕ) : Prop :=
  ∃ pad : ∀ n, Law (Pad (k n) (Fin (M n) → Mat (N n)) (Left (N n) (r n) × Right (M n) (N n) (r n))),
    Samplable (fun n => (pad n).map fun p => product p.factors) ∧
    Polynomially fun n => Pseudorandom ((pad n).map (Pad.view product))

/-- **The kind assumption.** For every θ there is a length k = n^a of keys such that pads with r = N / n^θ exist for every
polynomial J = n^d and every large enough power N = n^m. The order matters. If k could depend on J and N, then pads
would exist unconditionally. If k were fixed before θ, or N before J, then linear algebra would break them. -/
def LowRankPadsExist : Prop :=
  ∀ θ : ℕ, ∃ a : ℕ, ∀ d : ℕ, ∀ᶠ m : ℕ in atTop, PadsExist (· ^ a) (· ^ d + 1) (· ^ m) (· ^ (m - θ))

/-! ## Labels -/

/-- Two objects for each bit of c. The one that the bit selects comes from `selected`, and the other from `other`. -/
def select {I α : Type} (c : I → F2) (selected other : I → α) : I → F2 → α :=
  fun v β => if β = c v then selected v else other v

/-- A **hint problem** with the hidden bits c₀, …, c_h and labels of k bits. The public circuit is `eval g`, where the string g is
drawn together with c. It computes the selected labels from c. -/
structure HintProblem (h k : ℕ) : Type where
  codeLength : ℕ
  draw : Law (Str codeLength × Str (h + 1))
  eval : Str codeLength → Str (h + 1) → Fin (h + 1) → Str k

/-- What the attacker sees, namely g and both labels of every hidden bit, and the bit c₀ that it is to guess. -/
def HintProblem.game {h k : ℕ} (H : HintProblem h k) : Law ((Str H.codeLength × (Fin (h + 1) → F2 → Str k)) × F2) := do
  let (g, c) ← H.draw
  let other ← unif (Fin (h + 1) → Str k)
  pure ((g, select c (H.eval g c) other), c 0)

/-- The string g has at most s bits, and a circuit with s gates computes the selected labels from g and c. -/
def HintProblem.HasSize {h k : ℕ} (H : HintProblem h k) (s : ℕ) : Prop :=
  H.codeLength ≤ s ∧ HasCirc (Function.uncurry H.eval) s

/-- **The assumption on labels.** For some polynomial number of hidden bits, and for labels of every polynomial length, there is a hint
problem of polynomial size in which no circuit of polynomial size guesses c₀ with noticeable advantage. -/
def HardHintProblemsExist : Prop :=
  ∃ σ : ℕ, ∀ a : ℕ, ∃ (H : ∀ n, HintProblem (n ^ σ) (n ^ a)) (b : ℕ),
    (∀ᶠ n in atTop, (H n).HasSize (n ^ b)) ∧ Polynomially fun n S ε => Unpredictable (H n).game S (1 / 2 + ε)

end ThreeXors.KinderWorld
