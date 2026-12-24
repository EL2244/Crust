import BlockCiphers.SumsOfProducts.NumberOnTheForehead.LoweringManyDegrees

/-! The structure `Params` collects the parameters for merging functions: the size of the field, the numbers of
functions and players, the lengths of vectors and the degrees. The predicate `Params.Valid` lists the inequalities
that relate them. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

/-- The parameters. The field has size `2 ^ lam`. We merge `m` functions, each with `q` new players.
There are at most `u` groups, each of at most `g` players. The length of words is at most `Vmax`,
and it grows by the factor `γ`. -/
structure Params where
  (lam L m q g u Vmax γ : ℕ)
  /-- The Frobenius power is `2 ^ a` for an old player and `2 ^ a'` for a new player. -/
  (a a' : ℕ)
  /-- The degree contributed by a single function to the family of a new player. -/
  N : ℕ
  /-- The successive values `D 0, …, D Λ` taken by the degree in the vector of an old player. -/
  (Λ : ℕ) (D : ℕ → ℕ)

namespace Params
variable (p : Params)

/-- The degree in the masks contributed by a single lowering. -/
def E : ℕ := 2 ^ (p.L + 1) * p.g

/-- The logarithm of the number of summands per function. -/
def c₁ : ℕ := p.g * p.lam + p.q * (2 * p.lam + p.g + 1)

/-- The operation count per function. -/
def σ₁ : ℕ := 2 * p.g + 5 * p.q + 1

structure Valid : Prop where
  one_le_L : 1 ≤ p.L
  two_le_m : 2 ≤ p.m
  one_le_q : 1 ≤ p.q
  le_N : p.g * (p.L * width p.Vmax (steps p.L) + 1) ≤ p.N
  load_lt : p.u * p.N < 2 ^ p.a'
  load_le : 2 ^ p.a' * p.Vmax ≤ 2 ^ p.L
  load_field : 2 ^ p.L + 1 < 2 ^ p.lam
  le_D (n : ℕ) : 6 * p.L * (p.L + 1) * 2 ^ p.L ≤ p.D n
  lower_le (n : ℕ) : lower p.L (p.D n) ≤ p.D (n + 1)
  store_lt : p.m * p.D p.Λ < 2 ^ p.a
  store_le : 2 ^ p.a * p.Vmax ≤ p.D 0
  store_field : p.D 0 + 1 < 2 ^ p.lam
  mask_field : p.m * (p.q * p.E) * steps p.L + 1 < 2 ^ p.lam
  rounds : p.g * p.Λ * (2 * p.Λ - 1) ^ p.q < (2 * p.Λ) ^ p.q
  growth : p.lam * (1 + 2 * p.q * p.L * steps p.L * (steps p.L + 1)) ≤ p.γ

end Params

end Pke.Keys.Forehead
