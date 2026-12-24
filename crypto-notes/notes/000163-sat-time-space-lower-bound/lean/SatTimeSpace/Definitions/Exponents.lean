import Mathlib
/-!
# The constants, and three systems of rules on exponents
-/
noncomputable section
namespace SatTimeSpace

/-! ## The constants -/

/-- The largest real root of a polynomial that has one. The statement `Values` confirms the digits
below. -/
def largestRoot (p : ℝ → ℝ) : ℝ := sSup {c | p c = 0}

/-- 1.80193…, the exponent of Williams. -/
def c₀ : ℝ := 2 * Real.cos (Real.pi / 7)

/-- 1.86676…, reached by hiding the input. -/
def cHidden : ℝ := largestRoot fun c => c ^ 4 - 2 * c ^ 3 + c - 1

/-- 1.90321…, reached by hiding the input and verifying in batches. -/
def c₁ : ℝ := largestRoot fun c => c ^ 3 + c ^ 2 - 5 * c - 1

/-- c* = 1.90879…, the exponent of the main theorem. -/
def cStar : ℝ := largestRoot fun c => c ^ 2 * (c - 1) ^ 3 - c * (c - 1) - 1

/-! ## The loop on two exponents (Sections 2.2 and 3.5) -/

namespace Loop

inductive Claim where
  | speedup (ν : ℝ)
  | complementation (γ : ℝ)

/-- What the loop establishes, if a segment of r steps is verified in time r^θ(ν, γ). -/
inductive Reaches (c : ℝ) (θ : ℝ → ℝ → ℝ) : Claim → Prop where
  | speedup_one : Reaches c θ (.speedup 1)
  | complementation_one : Reaches c θ (.complementation 1)
  /-- Step (2.1). -/
  | lower {ν γ : ℝ} : Reaches c θ (.speedup ν) → Reaches c θ (.complementation γ) →
      Reaches c θ (.speedup (c * ν / (ν + γ)))
  /-- Step (3.1). -/
  | raise {ν γ η : ℝ} : Reaches c θ (.speedup ν) → Reaches c θ (.complementation γ) →
      1 < η → (c - 1) * η + θ ν γ * (η - 1) ≤ γ → Reaches c θ (.complementation η)

/-- The loop reaches the goal ν < 1/c. -/
def Succeeds (c : ℝ) (θ : ℝ → ℝ → ℝ) : Prop := ∃ ν < 1 / c, Reaches c θ (.speedup ν)

end Loop

/-! ## The system of four rules (Section 11.1) -/

namespace RuleSystem

/-- Informally: each of t^u strings of length t^b is the input of t^v small-space computations of
time t^a, which read few bits in any t^ρ consecutive steps. -/
structure State where
  (u v b a ρ : ℝ)

inductive System where
  | withHiding | withoutHiding

/-- The value of ρ for the machine that a slowdown makes from a universal statement with input
length t^L and time t^τ. The two systems differ only here. -/
def rhoBar (sys : System) (c L τ : ℝ) : ℝ :=
  if L = 0 then c * τ else
    match sys with
    | .withHiding => τ - L
    | .withoutHiding => 0

/-- Definition 11.1: the relation σ ⊩ τ. Informally, all the results are computed in
nondeterministic time t^τ.

The paper's states have nonnegative entries, ρ ≤ a, and ρ = a if b = 0. This need not be imposed:
for c > 1 it passes from the conclusion of each rule to its premises. -/
inductive Derivable (sys : System) (c : ℝ) : State → ℝ → Prop where
  | execution {u v b a ρ τ : ℝ} : u + v + a ≤ τ → Derivable sys c ⟨u, v, b, a, ρ⟩ τ
  | subdivision {u v b a ρ τ : ℝ} (w : ℝ) : 0 ≤ w → w ≤ a →
      Derivable sys c ⟨u, v + w, b, a - w, min ρ (a - w)⟩ τ → Derivable sys c ⟨u, v, b, a, ρ⟩ τ
  | inputRemoval {u v b a ρ τ : ℝ} : ρ = a →
      Derivable sys c ⟨u + v, 0, 0, a, a⟩ τ → Derivable sys c ⟨u, v, b, a, ρ⟩ τ
  | slowdown {u v b a ρ τ : ℝ} (u₁ L τ₁ : ℝ) : 0 ≤ u₁ → b ≤ L → L ≤ τ₁ → u + max b v ≤ u₁ + L →
      Derivable sys c ⟨0, 0, b, a, ρ⟩ τ₁ →
      Derivable sys c ⟨u₁, 0, L, c * τ₁, rhoBar sys c L τ₁⟩ τ → Derivable sys c ⟨u, v, b, a, ρ⟩ τ

/-- The rules derive a speedup τ < 1/c. -/
def Succeeds (sys : System) (c : ℝ) : Prop := ∃ τ < 1 / c, Derivable sys c ⟨0, 0, 0, 1, 1⟩ τ

end RuleSystem

/-! ## The reduced rules of Buss and Williams (Section 11.4) -/

namespace AlternationTrading

/-- The line ⁰Q₁^b₁ ⋯ Q_k^b_k DTS(n^a) is `⟨[b_k, …, b₁], a⟩`, with the last quantifier first. The
quantifiers themselves are not recorded, since they alternate, starting with ∃. -/
structure Line where
  exponents : List ℝ
  time : ℝ

inductive Rule (c : ℝ) : Line → Line → Prop where
  | initialization (a : ℝ) : Rule c ⟨[], a⟩ ⟨[0], a⟩
  | speedup (b : ℝ) (l : List ℝ) (a x : ℝ) : 0 ≤ x → x ≤ a →
      Rule c ⟨b :: l, a⟩ ⟨b :: max x b :: l, a - x⟩
  | slowdown (b' : ℝ) (l : List ℝ) (a : ℝ) :
      Rule c ⟨b' :: l, a⟩ ⟨l, c * max (l.headD 0) (max b' a)⟩

/-- The rules derive DTS(n^a') from DTS(n^a) for some a' < a. -/
def HasRefutation (c : ℝ) : Prop :=
  ∃ a a' : ℝ, 0 ≤ a' ∧ a' < a ∧ Relation.ReflTransGen (Rule c) ⟨[], a⟩ ⟨[], a'⟩

end AlternationTrading

end SatTimeSpace
