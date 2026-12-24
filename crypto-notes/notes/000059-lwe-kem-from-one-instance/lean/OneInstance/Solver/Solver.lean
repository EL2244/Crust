import OneInstance.Solver.Trials

/-!
# The solver (Section 6.2)

The solver writes its LWE instance as a system of exact equations, whose solution consists of the secret, the noise and a
padding of its own choice. It votes on the padding, and then on each entry of the secret.
-/

noncomputable section
namespace OneInstance
open Matrix

instance : Fact (Nat.Prime 8191) := ⟨by norm_num⟩

/-- How an instance is fitted to a test: it has some spare rows, and its solution is completed by a padding. -/
structure Layout (P : Parameters) where
  /-- The number `r₊` of spare rows. -/
  spare : ℕ
  /-- The length of the padding. -/
  pad : ℕ
  rows_eq : P.n + P.ℓA + spare = P.r₀
  columns_eq : P.n + P.n = P.n₀ + P.r₀ + pad

/-- The paddings are the nondecreasing vectors with entries from `0` to `η`. -/
def paddings (pad η : ℕ) : Finset (Fin pad → Zq) :=
  (Finset.univ.filter fun f : Fin pad → Fin (η + 1) => Monotone f).image fun f i => ((f i).val : Zq)

/-- The guesses for one entry of the secret are the numbers from `-η` to `η`. -/
def guesses (η : ℕ) : Finset Zq := (Finset.range (2 * η + 1)).image fun heads : ℕ => (heads : Zq) - η

namespace Layout
variable {P : Parameters} (K : Layout P)

/-- The samples of the instance are the rows that the test reads, followed by the spare rows. -/
def rows : (Fin P.n ⊕ Fin P.ℓA) ⊕ Fin K.spare ≃ Fin P.r₀ := Fintype.equivOfCardEq (by simpa using K.rows_eq)

/-- The `2n` entries of a solution are those of the secret, the noise and the padding. -/
def columns : Fin P.n ⊕ Fin P.n ≃ (Fin P.n₀ ⊕ Fin P.r₀) ⊕ Fin K.pad := Fintype.equivOfCardEq (by simpa using K.columns_eq)

/-- The column that belongs to the entry `j` of the secret. -/
def column (j : Fin P.n₀) : Fin P.n ⊕ Fin P.n := K.columns.symm (.inl (.inl j))

/-- The system `(H, y_f)`, with `H = (V A₀ | V | H')` and `y_f = V b + H' f`, for the instance `x = (A₀, b)`. -/
def system (V : Matrix (Fin P.r₀) (Fin P.r₀) Zq) (H' : Matrix (Fin P.r₀) (Fin K.pad) Zq)
    (x : System Zq (Fin P.r₀) (Fin P.n₀)) (f : Fin K.pad → Zq) :
    System Zq ((Fin P.n ⊕ Fin P.ℓA) ⊕ Fin K.spare) (Fin P.n ⊕ Fin P.n) :=
  ((fromCols (fromCols (V * x.1) V) H').submatrix K.rows K.columns, (V *ᵥ x.2 + H' *ᵥ f) ∘ K.rows)

/-- Its solution `e_f = (s, e, f)`. The solver does not know it. -/
def solution (s : Fin P.n₀ → Zq) (e : Fin P.r₀ → Zq) (f : Fin K.pad → Zq) : P.Pair := Sum.elim (Sum.elim s e) f ∘ K.columns

/-- Some padding completes the secret and the noise to a secret vector of the scheme. -/
def Fits (s : Fin P.n₀ → Zq) (e : Fin P.r₀ → Zq) : Prop := ∃ f ∈ paddings K.pad P.η, K.solution s e f ∈ P.Ω

/-- The probability that some padding fits. -/
def fitProb : ℝ := (P.lwe.secret.prod P.lwe.error).pr fun (s, e) => K.Fits s e

/-- The number of paddings. -/
def nP : ℕ := (K.pad + P.η).choose P.η

/-- **The solver,** with `R₁` trials for each padding and `R₂` trials for each guess. -/
def solver (R₁ R₂ : ℕ) (D : P.Test) : P.Solver := fun x =>
  (unif _).bind fun V => (unif _).bind fun H' =>
  (vote R₁ (paddings K.pad P.η) fun f => mixed (run D) (K.system V H' x f)).bind fun f =>
  Law.pi fun j => vote R₂ (guesses P.η) fun g => mixed (guessed (K.column j) g (run D)) (K.system V H' x f)

/-- The number of its trials. -/
def trials (R₁ R₂ : ℕ) : ℕ := K.nP * R₁ + (2 * P.η + 1) * P.n₀ * R₂

end Layout

/-! ## The layouts of the three sets (Table 2) -/

def layout₁ : Layout set₁ := { spare := 24, pad := 136, rows_eq := rfl, columns_eq := rfl }
def layout₂ : Layout set₂ := { spare := 34, pad := 120, rows_eq := rfl, columns_eq := rfl }
def layout₃ : Layout set₃ := { spare := 43, pad := 136, rows_eq := rfl, columns_eq := rfl }

end OneInstance
