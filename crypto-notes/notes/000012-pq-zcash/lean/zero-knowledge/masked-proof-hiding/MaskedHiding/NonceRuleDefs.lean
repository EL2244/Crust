import MaskedHiding.SpanTestDefs
/-! The leaf's nonce rule and good coins.
Steps are counted from the first Q of layer 0: 0-5 Q, 6-11 R(4,3), 12 the coins c_0..c_5, 13-16 the rounds
of step 5, 17 the coins of σ, 18-22 the rounds of step 6, 23 β.  s j = the eight coins of step j.
A Q round uses coins 0, 1 and an R round coin 0.  Bit vectors list the highest bit first. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- fixed data: points ω(0..4) in F, weights a_d of each round, ground bits of each step,
number q of steps before the first Q of layer 0 -/
structure Leaf (F K : Type) [Field F] [Field K] where
  ω : ℕ → F
  inj : ∀ i < 5, ∀ j < 5, ω i = ω j → i = j
  a : ℕ → ℕ → K
  a0 : ∀ j d, a j d ≠ 0
  q : ℕ
  κ : ℕ → ℕ
  κ7 : κ (q + 16) = 7

abbrev Ans (K : Type) := Fin 8 → K

/-- x lies in the field L of 2^64 elements -/
def InL {K : Type} [Field K] (x : K) : Prop := x ^ 2 ^ 64 = x

/-- the least of n independent answers that passes -/
def search {A : Type} (μ : Law A) (P : A → Prop) : ℕ → Law (Option A)
  | 0 => ret none
  | n + 1 => μ.bind fun a => if P a then ret (some a) else search μ P n

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra (ZMod 2) K]

def sdim {n : ℕ} (r : Fin n → K) : ℕ := Module.finrank (ZMod 2) (eqSpan (ZMod 2) r)

namespace Leaf
variable (P : Leaf F K)

/-- Lagrange value Λ_d(x) on ω(0..m-1) -/
def Λ (m : ℕ) (d : Fin m) (x : K) : K :=
  (Lagrange.basis univ (fun i : Fin m => algebraMap F K (P.ω i)) d).eval x

/-- r_5, ..., r_1 -/
def r5 (s : ℕ → Ans K) : Fin 5 → K := ![s 2 1, s 2 0, s 1 1, s 1 0, s 0 1]

/-- eq(r, 2c + u) for c < 64 -/
def eqI (s : ℕ → Ans K) (c : Fin 6 → Bool) (u : Fin 2) : K :=
  eqv (Fin.append (Fin.append ![s 5 1, s 5 0, s 4 1, s 4 0, s 3 1] (Fin.cons (s 3 0) (r5 s))) ![s 0 0])
    (Fin.append (Fin.append (fun _ => false) c) ![decide (u = 1)])

/-- ρ(y), y = 64 y₃ + 16 y₂ + 4 y₁ + y₀ -/
def ρ (s : ℕ → Ans K) (y₃ : Fin 5) (y₂ y₁ y₀ : Fin 4) : K :=
  P.Λ 5 y₃ (s 13 0) * P.Λ 4 y₂ (s 14 0) * P.Λ 4 y₁ (s 15 0) * P.Λ 4 y₀ (s 16 0)

/-- γ(u, y) -/
def γ (s : ℕ → Ans K) (u : Fin 2) (y₃ : Fin 5) (y₂ y₁ y₀ : Fin 4) : K :=
  P.Λ 5 y₃ (s 18 0) * P.Λ 4 y₂ (s 19 0) * P.Λ 4 y₁ (s 20 0) * P.Λ 4 y₀ (s 21 0) * P.Λ 2 u (s 22 0)

/-- the public weight of step 6 at c = 0, with σ_i = c_{i mod 4} c_{4 + i/4}, i = i₀ + 4 i₁ -/
def w0 (s : ℕ → Ans K) (c : Ans K) (y₃ : Fin 5) (y₂ y₁ y₀ : Fin 4) (u : Fin 2) : K :=
  ∑ i₀ : Fin 4, ∑ i₁ : Fin 4, c (Fin.castAdd 4 i₀) * c (Fin.natAdd 4 i₁) *
    (P.ρ s y₃ y₂ y₁ y₀ * eqI s (fun _ => false) u) ^ 2 ^ ((i₀ : ℕ) + 4 * i₁)
/-- its folds -/
def w1 (s : ℕ → Ans K) (x : K) (y₂ y₁ y₀ : Fin 4) (u : Fin 2) : K :=
  ∑ d, P.Λ 5 d x / P.a 18 d * P.w0 s (s 17) d y₂ y₁ y₀ u
def w2 (s : ℕ → Ans K) (x : K) (y₁ y₀ : Fin 4) (u : Fin 2) : K :=
  ∑ d, P.Λ 4 d x / P.a 19 d * P.w1 s (s 18 0) d y₁ y₀ u
def w3 (s : ℕ → Ans K) (x : K) (y₀ : Fin 4) (u : Fin 2) : K :=
  ∑ d, P.Λ 4 d x / P.a 20 d * P.w2 s (s 19 0) d y₀ u
def w4 (s : ℕ → Ans K) (x : K) (u : Fin 2) : K := ∑ d, P.Λ 4 d x / P.a 21 d * P.w3 s (s 20 0) d u
def w5 (s : ℕ → Ans K) (x : K) : K := ∑ d, P.Λ 2 d x / P.a 22 d * P.w4 s (s 21 0) d
/-- α(32) -/
def α32 (s : ℕ → Ans K) : K := P.w5 s (s 22 0)

def N2 (r : Fin 6 → K) (x : K) : Prop :=
  Submodule.span (ZMod 2) (Set.range fun p : Fin 4 × (Fin 6 → Bool) => P.Λ 4 p.1 x * eqv r p.2) = ⊤
def N3 (x' x : K) : Prop :=
  Submodule.span F (Set.range fun p : Fin 4 × Fin 4 => P.Λ 4 p.1 x' * P.Λ 4 p.2 x) = ⊤

/-- the nonce rule: the test of step j on the past s and the new coins c -/
def Test (j : ℕ) (s : ℕ → Ans K) (c : Ans K) : Prop :=
  (j = 0 → sdim ![c 1] = 2) ∧ (j = 1 → sdim ![c 1, c 0, s 0 1] = 8) ∧
  (j = 2 → sdim ![c 1, c 0, s 1 1, s 1 0, s 0 1] = 32) ∧
  (j = 3 → sdim (Fin.cons (c 0) (r5 s) : Fin 6 → K) = 64 ∧
    ∀ l : Fin 6, P.N2 (Fin.cons (c 0) (r5 s)) (c l.succ.succ)) ∧
  (j = 16 → P.N2 (Fin.cons (s 3 0) (r5 s)) (c 0)) ∧
  (j = 17 → P.w0 s c 0 0 0 0 0 ≠ 0) ∧ (j = 18 → P.w1 s (c 0) 0 0 0 0 ≠ 0) ∧
  (j = 19 → P.w2 s (c 0) 0 0 0 ≠ 0) ∧ (j = 20 → P.w3 s (c 0) 0 0 ≠ 0) ∧
  (j = 21 → P.N3 (s 20 0) (c 0) ∧ P.w4 s (c 0) 0 ≠ 0) ∧ (j = 22 → P.w5 s (c 0) ≠ 0)

/-- the coins c pass at step i after the past h; the test index i - q counts from the first Q of layer 0 -/
def Ok (i : ℕ) (h : ℕ → Ans K) (c : Ans K) : Prop :=
  (∀ l, ¬ InL (c l)) ∧ ∀ j, i = P.q + j → P.Test j (fun j => h (P.q + j)) c

/-- the first n steps of h pass -/
def Passing (n : ℕ) (h : ℕ → Ans K) : Prop := ∀ i < n, P.Ok i h (h i)

def cap (i : ℕ) : ℕ := if i = P.q + 16 then 2 ^ 32 else 2 ^ (P.κ i + 8)

/-- the coins of the first n steps under uniform answers (ground bits, coins); none = stop -/
def run [Finite K] : ℕ → Law (Option (ℕ → Ans K))
  | 0 => ret (some 0)
  | i + 1 => (run i).bind fun o => o.elim (ret none) fun h =>
      (search (unif ((Fin (P.κ i) → Bool) × Ans K)) (fun x => (x.1 = fun _ => false) ∧ P.Ok i h x.2)
        (P.cap i)).map (Option.map fun x => Function.update h i x.2)

/-- Good coins: β, α(32), ν(i*) of a layer whose R(4,3) rounds start at any step p, and every eq value
of coins are non-zero; two further conditions hold, the first for any upper digits. -/
def Good (n : ℕ) (h : ℕ → Ans K) : Prop :=
  let s := fun j => h (P.q + j)
  s 23 0 ≠ 0 ∧ P.α32 s ≠ 0 ∧ (∀ p, p + 6 ≤ n → ∏ j : Fin 6, P.Λ 4 3 (h (p + j) 0) ≠ 0) ∧
  (∀ (m : ℕ) (i : Fin m → Fin n) (l : Fin m → Fin 8) b, eqv (fun j => h (i j) (l j)) b ≠ 0) ∧
  (∀ y₃ y₂ y₁, Submodule.span (ZMod 2)
    (Set.range fun p : Fin 4 × (Fin 6 → Bool) => P.ρ s y₃ y₂ y₁ p.1 * eqI s p.2 0) = ⊤) ∧
  Submodule.span F (Set.range fun p : Fin 4 × Fin 4 => P.γ s 0 0 0 p.1 p.2) = ⊤
end Leaf
end MaskedHiding
