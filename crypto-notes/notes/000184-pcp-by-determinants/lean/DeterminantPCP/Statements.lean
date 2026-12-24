import DeterminantPCP.Definitions

/-!
# What is proved

First come three forms of the PCP theorem, and then the facts about determinants and directions from which it is built.
Nothing is assumed. In particular the algebraic-geometry codes are constructed, as in Appendix A.
-/

noncomputable section

namespace DeterminantPCP

open Complexity

/-! ## The PCP theorem -/

/-- **The PCP theorem.** The languages in NP are those whose members have proofs that can be checked with `O(log n)` coins and
`O(1)` queries. -/
def PCPTheorem : Prop := NP = PCP

/-- **Theorem 1.1.** A polynomial-time algorithm turns a circuit into a list of constraints, each on 11 symbols of 184 bits.
If the circuit is satisfiable, some string satisfies them all. If not, every string violates a fraction `2⁻⁵²` of them. -/
def GapTheorem : Prop :=
  ∃ S : BooleanCircuit → ConstraintSystem (Fin 184 → Bool) 11, PolyTime S ∧ ∀ C,
    (C ∈ CircuitSAT → ∃ π, ∀ i, ((S C).constraints.item i).Holds π) ∧
    (C ∉ CircuitSAT → ∀ π, 1 / 2 ^ 52 ≤ (S C).constraints.random.pr fun c => ¬ c.Holds π)

/-- **Theorem 8.2.** Over every field of size `4 ^ j` with `j ≥ 23`, the PCP can be the table of one function on a vector
space of polynomial size. Each query is a uniform point, and the honest proof has degree 10 along directions that mix. As `j`
grows they mix better, while the degree, the number of queries and the gap stay the same. The dimension is at most `9 ℓ⁵ s`,
where `ℓ = 2 ^ j` and `s` bits name the inputs, the gates and the two constants. -/
def AlgebraicPCP : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] (j : ℕ), 23 ≤ j → Fintype.card F = 4 ^ j →
  ∃ (S : BooleanCircuit → AlgebraicSystem F) (e : ℕ), PolyTime S ∧ ∀ C,
    (Fintype.card F ^ (S C).dim ≤ poly e (codeLength C) ∧ (S C).dim ≤ 9 * (2 ^ j) ^ 5 * ((C.1 + C.2.1 + 2).log2 + 1)) ∧
    Evading F (S C).directions.random (5 / 2 ^ j) ∧
    (∀ i, (S C).constraints.random.map (·.point i) = unif (Fin (S C).dim → F)) ∧
    (C ∈ CircuitSAT → ∃ f, (∀ i, DegreeAlong F f 10 ((S C).directions.item i)) ∧ ∀ i, ((S C).constraints.item i).Holds f) ∧
    (C ∉ CircuitSAT → ∀ f, 1 / 2 ^ 52 ≤ (S C).constraints.random.pr fun c => ¬ c.Holds f)

/-! ## The ingredients -/

/-- **Every minor, of any size, has degree at most one along every direction of rank one** (Section 2.2). -/
def MinorsHaveDegreeOne : Prop :=
  ∀ (F : Type) [Field F] (s k : ℕ) (rows columns : Fin k → Fin s) (h : Matrix (Fin s) (Fin s) F),
    h.rank ≤ 1 → DegreeAlong F (fun M : Matrix (Fin s) (Fin s) F => (M.submatrix rows columns).det) 1 h

/-- **There are enough minors to hold the witness** (Definition 6.5). Write any `2 ^ s` values on the diagonal matrices with
entries 0 and 1. Exactly one combination of the principal minors takes these values. Like every such combination, it has
degree at most one along the directions of rank one. -/
def ExtensionByMinors : Prop :=
  ∀ (F : Type) [Field F] (s : ℕ),
    let A (c : Finset (Fin s) → F) (M : Matrix (Fin s) (Fin s) F) :=
      ∑ I, c I * (M.submatrix (fun i : I => i.val) fun i : I => i.val).det
    (∀ witness : Finset (Fin s) → F, ∃! c, ∀ S, A c (Matrix.diagonal fun i => if i ∈ S then 1 else 0) = witness S) ∧
      ∀ c (h : Matrix (Fin s) (Fin s) F), h.rank ≤ 1 → DegreeAlong F (A c) 1 h

/-- **The directions `u vᵀ` of rank one are evading** in the space of all matrices, whatever its size. -/
def RankOneEvades : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (s : ℕ),
    Evading F (law fun ((u, v) : (Fin s → F) × (Fin s → F)) => Matrix.vecMulVec u v) (2 / Fintype.card F)

/-- **So are the directions `u uᵀ` in the space of symmetric matrices** (Section 2.2). -/
def SymmetricRankOneEvades : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (s : ℕ), ∃ (V : Submodule F (Matrix (Fin s) (Fin s) F)) (h : (Fin s → F) → V),
    (∀ M, M ∈ V ↔ M.IsSymm) ∧ (∀ u, (h u).val = Matrix.vecMulVec u u) ∧ Evading F (law h) (2 / Fintype.card F)

/-- **A curve gives the vectors** (Proposition A.1, which is Lemma 6.2 with `ℓ⁵` for `ℓ³`). Over a field of size `ℓ² = 4 ^ j`
with `ℓ ≥ 8`, an algorithm lists at most `ℓ⁵ s` vectors in `F ^ s`, in time polynomial in `s`. They include the standard basis,
and a quadratic form vanishes either on all of them or on at most a fraction `4 / (ℓ - 1)`. -/
def CurveCode : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] (j : ℕ), 3 ≤ j → Fintype.card F = 4 ^ j →
  ∃ u : ∀ s : ℕ, Listing (Fin s → F), PolyTime u ∧ ∀ s, 1 ≤ s →
    s ≤ (u s).last + 1 ∧ (u s).last + 1 ≤ (2 ^ j) ^ 5 * s ∧ (∀ i, ∃ a, (u s).item a = Pi.single i 1) ∧
    ∀ Λ : Matrix (Fin s) (Fin s) F, (∀ a, (u s).item a ⬝ᵥ Λ.mulVec ((u s).item a) = 0) ∨
      (u s).random.pr (fun v => v ⬝ᵥ Λ.mulVec v = 0) ≤ 4 / (2 ^ j - 1)

/-- **A small space has many directions of rank one** (Section 2.3 and Lemma 6.4). Over a field of size `ℓ² = 4 ^ j` with
`ℓ ≥ 8`, there is a space of `s × s` matrices that has dimension at most `ℓ⁵ s`, contains the diagonal matrices, and has
evading directions of rank at most one. -/
def SmallSpace : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (j : ℕ), 3 ≤ j → Fintype.card F = 4 ^ j →
  ∀ s, 1 ≤ s → ∃ (V : Submodule F (Matrix (Fin s) (Fin s) F)) (H : Law V),
    Module.finrank F V ≤ (2 ^ j) ^ 5 * s ∧ (∀ x, Matrix.diagonal x ∈ V) ∧
    Evading F H (5 / 2 ^ j) ∧ ∀ h ∈ H.support, h.val.rank ≤ 1

/-- **Evading directions mix** (Section 2.1 and Lemma 5.4). Take a random point, and a random point on a random line through it.
The chance that both are in a set `S` is little more than it would be for independent points. For this it is enough that
the directions evade the hyperplanes through the origin. -/
def EvadingDirectionsMix : Prop :=
  ∀ (F X : Type) [Field F] [Fintype F] [AddCommGroup X] [Module F X] [Fintype X] (H : Law X) (η : ℝ),
  0 ≤ η → (∀ β : X →ₗ[F] F, β ≠ 0 → H.pr (fun h => β h = 0) ≤ η) → ∀ S : Set X,
    let σ := (unif X).pr (· ∈ S)
    ((unif X).prod ((unif F).prod H)).pr (fun (x, t, h) => x ∈ S ∧ x + t • h ∈ S) ≤ σ ^ 2 + η * (σ * (1 - σ))

/-- **Errors spread** (Lemma 7.1). If a function has low degree along half of some evading directions, and is nonzero at one
point, then it is nonzero almost everywhere. -/
def ErrorsSpread : Prop :=
  ∀ (F X Y : Type) [Field F] [Fintype F] [AddCommGroup X] [Module F X] [Fintype X] [AddCommGroup Y] [Module F Y]
    (H : Law X) (d : ℕ) (f : X → Y),
  Evading F H (1 / 4) → 1 / 2 ≤ H.pr (DegreeAlong F f d) → f ≠ 0 →
    (unif X).pr (fun x => f x = 0) ≤ 2 * d / Fintype.card F

/-- **Evading directions suffice to test the degree** (Lemma 7.2). A function that the test seldom rejects is close to one that
has low degree along most of the directions. No bound depends on the dimensions. -/
def LowDegreeTest : Prop :=
  ∀ (F X Y : Type) [Field F] [Fintype F] [AddCommGroup X] [Module F X] [Fintype X] [AddCommGroup Y] [Module F Y]
    (H : Law X) (d : ℕ) (r : ℝ) (f : X → Y),
  1 / (Fintype.card F - 1) ≤ r → r ≤ 1 / (2 ^ 9 * (d + 2) ^ 3) → Evading F H r → rejection F H d f ≤ r ^ 2 →
    ∃ g : X → Y, (unif X).pr (fun x => f x ≠ g x) ≤ 4 * r ∧ 1 - 4 * (d + 2) * r ≤ H.pr (DegreeAlong F g d)

/-- **A symbol can be recomputed from a few others on a line**, along any direction in which the degree is low. -/
def LocalRecovery : Prop :=
  ∀ (F X Y : Type) [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (d : ℕ) (f : X → Y) (h : X) (t : Fin (d + 1) → F),
  DegreeAlong F f d h → Function.Injective t → predict h t f = f

end DeterminantPCP
