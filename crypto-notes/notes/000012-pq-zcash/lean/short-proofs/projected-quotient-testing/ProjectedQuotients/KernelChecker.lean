import ProjectedQuotients.ParameterRowDefs
/-! The checker that the kernel runs (rational arithmetic). -/
open Finset
namespace ProjQuotientTest
open PolyMultLevels (Points force asc ch)
noncomputable section
-- The falling factorial N (N-1) ... (N-m+1). `force` makes the kernel evaluate its argument first, and
-- `asc 20` multiplies by halving, at most 20 levels deep and then term by term. The depth affects speed
-- only: `asc_eq` holds at every depth, and `dF_eq` proves that `dF` is `Nat.descFactorial`.
def dF (N m : ℕ) : ℕ := if m ≤ N then force (N - m + 1) fun a => asc 20 a m else 0
namespace Row
variable (x : Row)
def N : ℕ := x.A - x.d - 1
def h : ℕ := 2 ^ (x.L * x.s / 2)
def p (m : ℕ) : ℚ := (2 ^ (x.L * m) : ℕ)
def wb : ℚ := (x.Q ^ x.s : ℕ) / (x.Q ^ x.s - x.n : ℕ)
def q1 : ℚ := x.Q / (x.Q - 1)
def capb : ℚ := if x.s = 1 then x.wb else dy x.e₁
def om : ℚ := (if x.s = 1 then 1 else x.wb / dy x.e₁) / x.p (x.s * x.c)
def cell (i u : ℕ) : ℚ := (x.n ^ (2 * i) * x.A ^ u : ℕ) / dF x.N (2 * i + u) *
  min x.capb (x.wb * (x.n ^ u : ℕ) / dF u u / x.p (x.s * (i + u)))
def f (m : ℕ) : ℚ := (x.n ^ m : ℕ) / (x.h ^ m * dF x.N m : ℕ)
def far : ℚ := x.f (min (2 * x.r) x.N) +
  if x.N < 2 * x.r then x.p ((2 - x.s) * x.r) * (x.n ^ x.N : ℕ) / (x.p x.N * dF x.N x.N) else 0
def tail (m : ℕ) : ℚ := if 2 * x.r < m then 0 else ((x.r + 1) ^ 2 : ℕ) * (x.q1 * x.wb * (x.f m + x.far))
def B0 : ℚ := ch x.n (x.d + 1) / ch x.A (x.d + 1)
def La : ℚ := x.B0 * (∑ i ∈ range x.m₀, ∑ u ∈ range (x.m₀ - 2 * i), x.cell i u + x.tail x.m₀)
def ν : ℕ := min x.r (x.A - x.d - 2)
def bin (ν J : ℕ) : ℚ := ch x.n (x.d + J) / ch (x.A - ν - 2) (x.A - x.d - J)
def all (col : ℕ → ℚ) (sp : ℕ → ℕ → ℚ) : ℚ :=
  (x.La * x.La * col (x.d + x.m₁ - 1) + 2 * x.La * (x.B0 * x.tail x.m₁) * col (x.d + 2 * x.r)) / dy x.e₁ ^ 2 +
    (sp x.J₁ x.ν / (dy x.e₂ * x.p (x.s * x.ν)) * x.bin x.ν x.J₁ +
      x.ν * (sp x.J₂ (x.ν - 1) / (dy x.e₂ * x.p (x.s * (x.ν - 1))) * x.bin (x.ν - 1) x.J₂))
def ecl (ℓ tot prod db : ℕ) (t : ℚ) : ℚ := ((db + t * tot) / ℓ) ^ ℓ / prod
def eone (ℓ a db : ℕ) (t : ℚ) : ℚ :=
  (∏ l ∈ range ℓ, ((db + x.c * l) * t.den + t.num.natAbs * a) : ℕ) / ((a * t.den) ^ ℓ : ℕ)
def s1 (ν : ℕ) (col : ℚ) : ℚ := (x.p (ν + 1) / (x.Q - 1)) ^ 2 * col
def sFine (ℓ κ j ν : ℕ) (E : ℚ) : ℚ := (ℓ + 1) * (ν + 2) * x.q1 ^ (ℓ + 2) * x.p (max ν (3 * ν + κ + 1 - j)) * E
def first : Law → Bool
  | .long c₀ => decide (x.r < x.c ∧ 2 * x.A ≤ x.n ∧ x.J₁ = x.ν + 2 ∧ x.J₂ = x.ν + 1 ∧
      2 * x.Q ^ (x.c / 2) < x.Q ^ x.c) &&
      decide (x.all (fun _ => (x.d + 2 * x.r : ℕ) / (x.Q ^ x.c - 2 * x.Q ^ (x.c / 2) : ℕ) + c₀ / x.p x.c)
        (fun _ ν => x.s1 ν (c₀ / x.p x.c)) + 2 * x.p (x.c / 2) / x.p x.c ≤ dy x.t₁)
  | .classes ℓ w' tot prod => decide (0 < prod) &&
      decide (x.all (fun db => ecl ℓ tot prod db ((w' - 1 : ℕ) / x.p x.c + x.om))
        (fun j ν => x.s1 ν (ecl ℓ tot prod (j - 2) ((w' - 1 : ℕ) / x.p x.c))) ≤ dy x.t₁)
  | .unpacked ℓ w' tot prod => decide (0 < prod ∧ x.s = 1) &&
      decide (x.all (fun db => ecl ℓ tot prod db ((w' - 1 : ℕ) / x.p x.c + x.om))
        (fun j ν => x.sFine ℓ (2 * x.c - 2) j ν (ecl ℓ tot prod (j - 2) (w' / x.p x.c))) ≤ dy x.t₁)
  | .one ℓ w' a => decide (0 < a ∧ x.s = 1) &&
      decide (x.all (fun db => x.eone ℓ a db ((w' - 1 : ℕ) / x.p x.c + x.om))
        (fun j ν => x.sFine ℓ (2 * x.c ^ 2 - 2 * x.c) j ν (x.eone ℓ a j (w' / x.p x.c))) ≤ dy x.t₁)
def check : Bool :=
  decide (x.d + 1 + x.r ≤ x.A ∧ x.d + 2 ≤ x.A ∧ 2 ≤ x.c ∧ 2 ≤ x.c' ∧ x.n < x.Q ^ x.s ∧ 1 ≤ x.L ∧ x.s ≤ 2 ∧
    x.h * x.h ≤ x.Q ^ x.s ∧ x.A * x.h ≤ x.Q ^ x.s ∧ x.A ≤ x.Q ∧ x.d + x.m₀ ≤ x.A ∧ 1 ≤ x.ν ∧
    x.ν + 2 ≤ x.J₁ ∧ x.d + x.J₁ ≤ x.A ∧ x.ν + 1 ≤ x.J₂ ∧ x.d + x.J₂ ≤ x.A) &&
  decide (0 < dy x.e₁ ∧ dy x.e₁ ≤ 1 ∧ 0 < dy x.e₂ ∧ x.om ≤ 1) && x.first x.law &&
  decide (ch x.n (x.d + (x.r + 1)) / ch (x.A - (x.r + 1)) x.d / x.p (x.s * (x.r + 1)) + dy x.e₁ + dy x.e₂ +
    x.wb / x.p (x.s * min (x.r₀ + 1) x.c') ≤ dy x.tγ) &&
  decide (((x.pts.fr (x.A - 1)).1 : ℚ) / (x.pts.fr (x.A - 1)).2 ≤ dy x.tq)
end Row
end
end ProjQuotientTest
