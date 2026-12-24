import MinRankToLPN.Conventions

/-!
# Pads whose noise is a sum of long products (the objects of Proposition 10.1)

A pad and its public vectors are written together as one pseudorandom tensor `T i (a, ℓ)`. The tuple `i` names a vector, and a
position consists of a tuple `a` of column indices and a slice index `ℓ`. A secret is a tuple of vectors from hidden subspaces, one
for each mode of `i`. Contracting with it leaves a sum of `r` products, whose `u`-th factor reads only `a u` and `ℓ`.

`TablesExist` does the work of Proposition 10.1, and is not its printed statement. The sizes are arbitrary powers of `q`, and the entries
lie in the field itself: the users of a table make vectors of `m` entries out of them. `ShareSecrets` corresponds to property (i), and it
implies the analogue of (ii) (`Pads.exists_hasFactors`). The last two clauses of `HasTables` are (iv). Property (iii) is not needed,
since merging adds a uniform constant to every factor.
-/

noncomputable section
namespace MinRankToLPN
open Complexity PlainMinRank Module

/-- A tensor, with the factors of `r` products of length `g + 1`. -/
structure Table (K : Type) (g r : ℕ) (I B S : Type) where
  tensor : (Fin (g + 1) → I) → (Fin (g + 1) → B) × S → K
  factor : Fin (g + 1) → Fin r → B → S → I → K

variable {K I B S : Type} [Field K] [Algebra F2 K] [Fintype I] {g r : ℕ}

/-- The paper's Δ: the difference between the tensor and its products, contracted with the vectors `y u`. -/
def Table.remainder (T : Table K g r I B S) (y : Fin (g + 1) → I → F2) (c : (Fin (g + 1) → B) × S) : K :=
  ∑ i : Fin (g + 1) → I, (∏ u, y u (i u)) • (T.tensor i c + ∑ ι, ∏ u, T.factor u ι (c.1 u) c.2 (i u))

/-- The tables have common hidden subspaces `V₀` and `V u`, of dimension at least `v`. On these the remainder, as a linear form in the
first vector, lies in the span of `w` fixed forms. -/
def ShareSecrets {copies : ℕ} (T : Fin copies → Table K g r I B S) (v w : ℕ) : Prop :=
  ∃ (V₀ : Submodule F2 (I → F2)) (V : Fin g → Submodule F2 (I → F2)) (J : Fin w → I → K),
    v ≤ finrank F2 V₀ ∧ (∀ u, v ≤ finrank F2 (V u)) ∧
    ∀ j c (y : Fin g → I → F2), (∀ u, y u ∈ V u) → ∃ z ∈ Submodule.span K (Set.range J),
      ∀ y₀ ∈ V₀, (T j).remainder (Fin.cons y₀ y) c = ∑ i, y₀ i • z i

variable (K I B S) in
/-- There are tables that share their secrets, and yet look like independent tables with pseudorandom tensors, even to someone who
knows any function of the factors. -/
def HasTables [Finite K] [Finite B] [Finite S] (𝒟 : Tests) (ε : ℝ) (g r copies v w : ℕ) : Prop :=
  ∃ (real : Law (Fin copies → Table K g r I B S)) (ideal : Law (Table K g r I B S)),
    (∀ T ∈ real.support, ShareSecrets T v w ∧ ∀ j, ∀ u ≠ 0, ∀ ι a ℓ i, IsBit ((T j).factor u ι a ℓ i)) ∧
    𝒟.Near ε (ideal.map Table.tensor) (unif _) ∧
    ∀ (W : Type) [AddCommGroup W] (f : (Fin copies → Fin (g + 1) → Fin r → B → S → I → K) → W),
      let view (T : Fin copies → Table K g r I B S) := (f fun j => (T j).factor, fun j => (T j).tensor)
      𝒟.Near ε (real.map view) ((ideal.iid _).map view)

/-- Tables with only `q` products exist for all polynomial sizes. -/
def TablesExist (l : Filter Scale) : Prop :=
  ∀ g copies F b v : ℕ, b ≤ v → ∀ᶠ s in l, ∀ K : BinaryField, K.degree ≤ s.q ^ F →
    ∀ (B S : Type) [Fintype B] [Fintype S], Fintype.card B ≤ s.q ^ b → Fintype.card S ≤ s.q ^ F →
      HasTables K (Fin (s.q ^ (v + 1))) B S s.tests s.ε g s.q copies (s.q ^ v) (s.q ^ (b + 1))

end MinRankToLPN
