import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
/-!
# Statements (finite form)

Definitions, and each claim as a `Prop`.
All probabilities are finite real sums.
-/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-! ## Finite laws -/

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1

/-- Expectation. -/
def Law.E {Ω : Type} [Fintype Ω] (L : Law Ω) (g : Ω → ℝ) : ℝ := ∑ ω, L.p ω * g ω

/-- Independent cells, each with its own law. -/
def Law.pi {X Y : Type} [Fintype X] [Fintype Y] (μ : X → Law Y) : Law (X → Y) where
  p f := ∏ x, (μ x).p (f x)
  nonneg f := prod_nonneg fun x _ => (μ x).nonneg _
  sum_one := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun x y => (μ x).p y]
    simp [Law.sum_one]

def Law.unif (M : Type) [Fintype M] [Nonempty M] : Law M where
  p _ := 1 / Fintype.card M
  nonneg _ := by positivity
  sum_one := by simp

def Law.prod {A B : Type} [Fintype A] [Fintype B] (a : Law A) (b : Law B) : Law (A × B) where
  p x := a.p x.1 * b.p x.2
  nonneg x := mul_nonneg (a.nonneg _) (b.nonneg _)
  sum_one := by rw [Fintype.sum_prod_type]; simp [← mul_sum, Law.sum_one]

/-- Draw `n` independent samples, push each on the front of `acc`, average `G`. -/
def Law.iid {Ω : Type} [Fintype Ω] (L : Law Ω) : ℕ → List Ω → (List Ω → ℝ) → ℝ
  | 0, acc, G => G acc
  | n + 1, acc, G => L.E fun ω => L.iid n (ω :: acc) G

def ind (p : Prop) : ℝ := if p then 1 else 0

/-! ## Oracle algorithms are decision trees -/

inductive Q (X Y α : Type) : Type
  | ret (a : α) : Q X Y α
  | ask (x : X) (k : Y → Q X Y α) : Q X Y α

variable {X Y M R0 R SK PK S : Type}

def Q.run {α : Type} : Q X Y α → (X → Y) → α
  | .ret a, _ => a
  | .ask x k, f => (k (f x)).run f

/-- The cells read, in order, with repeats. -/
def Q.calls {α : Type} : Q X Y α → (X → Y) → List X
  | .ret _, _ => []
  | .ask x k, f => x :: (k (f x)).calls f

/-- At most `n` calls on every branch. -/
def Q.Depth {α : Type} : Q X Y α → ℕ → Prop
  | .ret _, _ => True
  | .ask _ k, n => 1 ≤ n ∧ ∀ y, (k y).Depth (n - 1)

/-- A stateless signature scheme with a deterministic, adaptive verifier, and the oracle law. -/
structure Scheme (X Y M R0 R SK PK S : Type) [Fintype Y] [Fintype R0] [Fintype R] where
  μ : X → Law Y
  coin0 : Law R0
  coin : Law R
  Gen : R0 → Q X Y (SK × PK)
  Sign : SK → M → R → Q X Y S
  Ver : PK → M → S → Q X Y Bool

/-! ## The late-redraw game (no Rewind: a smaller class of forgers, so the lower bounds are stronger) -/

/-- The forger after its last signing call. -/
inductive Late (X Y M S : Type) : Type 1
  | giveup : Late X Y M S
  | out (m : M) (s : S) : Late X Y M S
  | query (x : X) (k : Y → Late X Y M S) : Late X Y M S
  | sample (x : X) (k : Y → Late X Y M S) : Late X Y M S
  | coin (Ω : Type) [Fintype Ω] (L : Law Ω) (k : Ω → Late X Y M S) : Late X Y M S

/-- The forger while it may still sign: no Sample. -/
inductive Early (X Y M S : Type) : Type 1
  | late (a : Late X Y M S) : Early X Y M S
  | query (x : X) (k : Y → Early X Y M S) : Early X Y M S
  | sign (m : M) (k : S → Early X Y M S) : Early X Y M S
  | coin (Ω : Type) [Fintype Ω] (L : Law Ω) (k : Ω → Early X Y M S) : Early X Y M S

/-- At most `T` oracle calls (Query or Sample) on every branch. -/
def Late.Calls : Late X Y M S → ℕ → Prop
  | .giveup, _ => True
  | .out _ _, _ => True
  | .query _ k, T => 1 ≤ T ∧ ∀ y, (k y).Calls (T - 1)
  | .sample _ k, T => 1 ≤ T ∧ ∀ y, (k y).Calls (T - 1)
  | @Late.coin _ _ _ _ _ _ _ k, T => ∀ ω, (k ω).Calls T

/-- At most `N` signing calls and `T` oracle calls on every branch. -/
def Early.Calls : Early X Y M S → ℕ → ℕ → Prop
  | .late a, _, T => a.Calls T
  | .query _ k, N, T => 1 ≤ T ∧ ∀ y, (k y).Calls N (T - 1)
  | .sign _ k, N, T => 1 ≤ N ∧ ∀ s, (k s).Calls (N - 1) T
  | @Early.coin _ _ _ _ _ _ _ k, N, T => ∀ ω, (k ω).Calls N T

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

/-- Winning probability from the late phase; `f` is the current oracle. -/
def winLate (pk : PK) (signed : List M) : Late X Y M S → (X → Y) → ℝ
  | .giveup, _ => 0
  | .out m s, f => ind (m ∉ signed ∧ (sc.Ver pk m s).run f = true)
  | .query x k, f => winLate pk signed (k (f x)) f
  | .sample x k, f => (sc.μ x).E fun y => winLate pk signed (k y) (Function.update f x y)
  | @Late.coin _ _ _ _ _ _ L k, f => L.E fun ω => winLate pk signed (k ω) f

def winEarly (sk : SK) (pk : PK) (f : X → Y) : Early X Y M S → List M → ℝ
  | .late a, signed => sc.winLate pk signed a f
  | .query x k, signed => winEarly sk pk f (k (f x)) signed
  | .sign m k, signed =>
      sc.coin.E fun r => winEarly sk pk f (k ((sc.Sign sk m r).run f)) (m :: signed)
  | @Early.coin _ _ _ _ _ _ L k, signed => L.E fun ω => winEarly sk pk f (k ω) signed

def sk (r0 : R0) (f : X → Y) : SK := ((sc.Gen r0).run f).1
def pk (r0 : R0) (f : X → Y) : PK := ((sc.Gen r0).run f).2

/-- Expectation over the world `w = (r0, f)`. -/
def EW (g : R0 → (X → Y) → ℝ) : ℝ := sc.coin0.E fun r0 => (Law.pi sc.μ).E fun f => g r0 f

/-- The forger sees only `pk` and the answers to its calls. -/
def adv (A : PK → Early X Y M S) : ℝ :=
  sc.EW fun r0 f => sc.winEarly (sc.sk r0 f) (sc.pk r0 f) f (A (sc.pk r0 f)) []

structure Bounds (Q0 qS v : ℕ) : Prop where
  gen : ∀ r0, (sc.Gen r0).Depth Q0
  sign : ∀ k m r, (sc.Sign k m r).Depth qS
  ver : ∀ k m s, (sc.Ver k m s).Depth v

/-! ## Runs and histories -/

/-- `rho = (m, r)`, `m` uniform. -/
def rho : Law (M × R) := (Law.unif M).prod sc.coin

/-- The verifier's tree in the run `ρ` with the keys of `(r0, f)` on the oracle `g`. -/
def verT (r0 : R0) (f : X → Y) (ρ : M × R) (g : X → Y) : Q X Y Bool :=
  sc.Ver (sc.pk r0 f) ρ.1 ((sc.Sign (sc.sk r0 f) ρ.1 ρ.2).run g)
def V (r0 : R0) (f : X → Y) (ρ : M × R) (g : X → Y) : Finset X :=
  ((sc.verT r0 f ρ g).calls g).toFinset
def Acc (r0 : R0) (f : X → Y) (ρ : M × R) (g : X → Y) : Prop := (sc.verT r0 f ρ g).run g = true

/-- Completeness on a uniform message. -/
def alpha : ℝ := sc.EW fun r0 f => sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f)

/-- A history is a list of runs, newest first.  `Lst`: the calls of Gen and Sign, oldest first. -/
def Lst (r0 : R0) (f : X → Y) : List (M × R) → List X
  | [] => (sc.Gen r0).calls f
  | ρ :: l => Lst r0 f l ++ (sc.Sign (sc.sk r0 f) ρ.1 ρ.2).calls f
def Seen (r0 : R0) (f : X → Y) : List (M × R) → Finset X
  | [] => ∅
  | ρ :: l => Seen r0 f l ∪ sc.V r0 f ρ f
def D (r0 : R0) (f : X → Y) (l : List (M × R)) : Finset X :=
  (sc.Lst r0 f l).toFinset ∪ sc.Seen r0 f l
def U (r0 : R0) (f : X → Y) (l : List (M × R)) : Finset X := sc.D r0 f l \ sc.Seen r0 f l
/-- Rank: place (from 1) of the first Gen or Sign call at the cell. -/
def rank (r0 : R0) (f : X → Y) (l : List (M × R)) (x : X) : ℕ := (sc.Lst r0 f l).idxOf x + 1

/-- The oracle of a fresh run on the history: `f` on `D`, the new draw `f'` elsewhere. -/
def fresh (r0 : R0) (f : X → Y) (l : List (M × R)) (f' : X → Y) : X → Y :=
  fun x => if x ∈ sc.D r0 f l then f x else f' x

/-- Average of `φ ρ g` over a fresh run on the history. -/
def EFresh (r0 : R0) (f : X → Y) (l : List (M × R)) (φ : M × R → (X → Y) → ℝ) : ℝ :=
  sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' => φ ρ (sc.fresh r0 f l f')

def beta (r0 : R0) (f : X → Y) (l : List (M × R)) (T : Finset X) : ℝ :=
  sc.EFresh r0 f l fun ρ g => ind (sc.Acc r0 f ρ g ∧ sc.V r0 f ρ g ∩ sc.U r0 f l ⊆ T)

/-- `c` is a function of the history `(r0, l, f on D)`. -/
def OfHist {β : Type} (r0 : R0) (l : List (M × R)) (c : (X → Y) → β) : Prop :=
  ∀ f g, (∀ x ∈ sc.D r0 f l, g x = f x) → c g = c f

/-- Given the history, the next run (with the whole oracle it runs on) is a fresh run. -/
def FreshRunGivenHistory : Prop :=
  ∀ (r0 : R0) (l : List (M × R)) (Φ : (X → Y) → M × R → (X → Y) → ℝ), sc.OfHist r0 l Φ →
    ((Law.pi sc.μ).E fun f => sc.rho.E fun ρ => Φ f ρ f) =
      (Law.pi sc.μ).E fun f => sc.EFresh r0 f l (Φ f)

/-! ## The steps -/

/-- Some `i ≤ N` has `beta(H_(i-1), Seen_N) ≥ ε`. -/
def Ev (ε : ℝ) (r0 : R0) (f : X → Y) (l : List (M × R)) : Prop :=
  ∃ l', l' <:+ l ∧ l'.length < l.length ∧ ε ≤ sc.beta r0 f l' (sc.Seen r0 f l)
def prEv (ε : ℝ) (N : ℕ) : ℝ := sc.EW fun r0 f => sc.rho.iid N [] fun l => ind (sc.Ev ε r0 f l)

def EarlyForgerExists : Prop :=
  ∀ (Q0 qS v N K : ℕ) (ε : ℝ), sc.Bounds Q0 qS v → 0 < ε → 2 * N / ε ≤ Fintype.card M →
    ∃ A : PK → Early X Y M S, (∀ k, (A k).Calls N (N * v + K * (qS + v))) ∧
      sc.prEv ε N * (1 - Real.exp (-(K * ε / 2))) ≤ sc.adv A

/-! ## Inner levels -/

def betaR (r0 : R0) (f : X → Y) (l : List (M × R)) (Sig : Finset ℕ) : ℝ :=
  sc.beta r0 f l ((sc.U r0 f l).filter fun x => sc.rank r0 f l x ∈ Sig)

/-- `Sig_B` for the block of the `n` newest runs. -/
def SigB (r0 : R0) (f : X → Y) : ℕ → List (M × R) → Finset ℕ
  | n + 1, ρ :: l =>
      (if sc.Acc r0 f ρ f then (sc.V r0 f ρ f ∩ sc.U r0 f l).image (sc.rank r0 f l) else ∅)
        ∪ SigB r0 f n l
  | _, _ => ∅

/-- The product in `Y_B`; `e = 0` is allowed (in Lean `c / 0 = 0`). -/
def prodB (c c' : List (M × R) → (X → Y) → ℝ) (e : ℝ) (r0 : R0) (f : X → Y) (Sig : Finset ℕ) :
    ℕ → List (M × R) → ℝ
  | n + 1, ρ :: l =>
      (if sc.Acc r0 f ρ f then c l f / max (sc.betaR r0 f l Sig) e else c' l f)
        * prodB c c' e r0 f Sig n l
  | _, _ => 1

/-- `E[Y_B | H_t] ≤ 1`, tested against every `Z ≥ 0` that is a function of `H_t = l0`. -/
def CondMeanAtMostOne : Prop :=
  ∀ (P : Finset ℕ → ℝ) (supp : Finset (Finset ℕ)) (c c' : List (M × R) → (X → Y) → ℝ) (e : ℝ)
    (r0 : R0) (l0 : List (M × R)) (n : ℕ) (Z : (X → Y) → ℝ),
    (∀ s, 0 ≤ P s) → (∀ s ∉ supp, P s = 0) → ∑ s ∈ supp, P s ≤ 1 → 0 ≤ e →
    (∀ l, sc.OfHist r0 l (c l)) → (∀ l, sc.OfHist r0 l (c' l)) →
    (∀ l f, 0 ≤ c l f) → (∀ l f, 0 ≤ c' l f) →
    (∀ l f, c l f + c' l f * (sc.EFresh r0 f l fun ρ g => ind (¬ sc.Acc r0 f ρ g)) ≤ 1) →
    sc.OfHist r0 l0 Z → (∀ f, 0 ≤ Z f) →
    ((Law.pi sc.μ).E fun f => Z f * sc.rho.iid n l0 fun l =>
        P (sc.SigB r0 f n l) * sc.prodB c c' e r0 f (sc.SigB r0 f n l) n l) ≤ (Law.pi sc.μ).E Z

end Scheme

/-! ## The code -/

def lnp (z : ℝ) : ℝ := max (Real.log z) 0

/-- `P_(a,d)` on subsets of `{1..n}`, used with `n ≤ d`. -/
def code (a : ℝ) (n : ℕ) (s : Finset ℕ) : ℝ :=
  if s ⊆ Icc 1 n then
    ∏ r ∈ Icc 1 n, if r ∈ s then min 1 (a / r) / (1 + min 1 (a / r)) else 1 / (1 + min 1 (a / r))
  else 0

def CodeLemma : Prop :=
  ∀ (a d : ℝ) (n : ℕ), 0 < a → a ≤ d → (n : ℝ) ≤ d →
    ∑ s ∈ (Icc 1 n).powerset, code a n s = 1 ∧
    ∀ s ⊆ Icc 1 n, 0 < code a n s ∧
      -Real.log (code a n s) ≤ ∑ r ∈ s, lnp (r / a) + a * Real.log (2 * d / a)

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

/-! ## `BlockTimeBound` and `NoRewindFloorEndToEnd` -/

def C (a : ℝ) (r0 : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) : ℝ :=
  ∑ x ∈ sc.V r0 f ρ f ∩ sc.U r0 f l, lnp (sc.rank r0 f l x / a)

/-- For every world, history `l`, further run `ρ` and choice of a time in each block. -/
def BlockTimeBound : Prop :=
  ∀ (Q0 qS v J t0 : ℕ) (q θ : ℝ), sc.Bounds Q0 qS v → (qS : ℝ) ≤ q → 1 ≤ t0 → (Q0 : ℝ) ≤ q * t0 →
    0 < θ → θ ≤ 3 * q / 2 →
    ∀ (r0 : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) (past : ℕ → List (M × R)),
      (∀ j < J, past j <:+ l ∧ (past j).length < 2 * (t0 * 2 ^ j)) →
      ∑ j ∈ range J, sc.C (θ * (t0 * 2 ^ j)) r0 f (past j) ρ
        ≤ v * (Real.log (√2 * (3 * q / θ)) ^ 2 / (2 * Real.log 2))

/-- `h' = h + ln(1/alpha)`, `h = v y^2/(2 Lam)`, `y = ln(12 q Lam/(alpha v))`, `Lam = J ln 2`. -/
def hPrime (α q : ℝ) (v J : ℕ) : ℝ :=
  v * Real.log (12 * q * (J * Real.log 2) / (α * v)) ^ 2 / (2 * (J * Real.log 2))
    + Real.log (1 / α)

/-- The probabilistic half of `NoRewindFloorEndToEnd`. -/
def NoRewindFloorEvent : Prop :=
  ∀ (Q0 qS v J t0 : ℕ) (q : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → (qS : ℝ) ≤ q → (v : ℝ) ≤ q →
    1 ≤ J → 1 ≤ t0 → (Q0 : ℝ) ≤ q * t0 → 0 < sc.alpha →
    sc.alpha / (hPrime sc.alpha q v J + 1)
      ≤ sc.prEv (Real.exp (-(hPrime sc.alpha q v J + 1))) (t0 * 2 ^ J)

/-- Theorem 8 together with Lemma 5: the forger, its queries and its success probability. -/
def NoRewindFloorEndToEnd : Prop :=
  ∀ (Q0 qS v J t0 : ℕ) (q : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → (qS : ℝ) ≤ q → (v : ℝ) ≤ q →
    1 ≤ J → 1 ≤ t0 → (Q0 : ℝ) ≤ q * t0 → 0 < sc.alpha →
    2 * (t0 * 2 ^ J : ℕ) * Real.exp (hPrime sc.alpha q v J + 1) ≤ Fintype.card M →
    ∃ A : PK → Early X Y M S,
      (∀ k, (A k).Calls (t0 * 2 ^ J)
        (t0 * 2 ^ J * v + ⌈2 * Real.exp (hPrime sc.alpha q v J + 1)⌉₊ * (qS + v))) ∧
      0.63 * sc.alpha / (hPrime sc.alpha q v J + 1) ≤ sc.adv A

end Scheme
end PlainSigFloors
