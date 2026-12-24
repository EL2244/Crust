import Common.Prog
import Quantum.Textbook.Statement
/-! # The process that bounds every attacker on the secret walk

A table has two streams of uniform indices below t. G counts the inputs that can pass the table. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Quantum.Textbook
variable {t m Q : ℕ}
/-- After the members C of the stream a and the first Q - |C| blind indices are exposed, the other members of a that equal
an exposed index. -/
def passes (a : Fin m → Fin t) (b : Fin Q → Fin t) (C : Finset (Fin m)) : Finset (Fin m) :=
  {n | n ∉ C ∧ ((∃ c ∈ C, a c = a n) ∨ ∃ i : Fin Q, (i : ℕ) < Q - #C ∧ b i = a n)}
/-- The largest count over all choices of at most Q members. -/
def G (a : Fin m → Fin t) (b : Fin Q → Fin t) : ℕ := ({C | #C ≤ Q} : Finset (Finset (Fin m))).sup fun C => #(passes a b C)
variable (t Q) [NeZero t]
/-- The law of G(m). -/
def table (m : ℕ) : PMF ℕ := (unif ((Fin m → Fin t) × (Fin Q → Fin t))).map fun u => G u.1 u.2
/-- The law of G_k(… G_1(m)), for independent tables. -/
def tables : (k m : ℕ) → PMF ℕ
  | 0, m => .pure m
  | k + 1, m => (table t Q m).bind (tables k)
def survives (k q : ℕ) : ℝ := pr (tables t Q k q) (1 ≤ ·)
/-- The chance that at least z of m independent trials succeed, where trial n succeeds with chance min(1, r n / t). -/
def trials (m : ℕ) (r : ℕ → ℕ) (z : ℕ) : ℝ := pr (unif (Fin m → Fin t)) fun u => z ≤ #{n | (u n : ℕ) < r n}

/-- **The three tail bounds.** B is binomial with m trials of chance Q/t. -/
def Tails : Prop := ∀ (t Q m z : ℕ) [NeZero t], Q ≤ t →
  let tail := pr (table t Q m) (z ≤ ·); let B := trials t m (fun _ => Q) z; let c := min Q (min z m)
  tail ≤ t.choose Q * B ∧ tail ≤ (Real.exp 1 * m / c) ^ c * B ∧ tail ≤ trials t m (Q + ·) z
/-- The tails of independent trials, by the mean μ or any larger number: the bounds of walk.py. -/
def Trials : Prop := ∀ (t m z : ℕ) [NeZero t] (r : ℕ → ℕ) (μ : ℝ), ∑ n ∈ range m, (r n : ℝ) / t ≤ μ →
  trials t m r z ≤ μ ^ z / z.factorial ∧ ∀ s : ℝ, 0 ≤ s → trials t m r z ≤ Real.exp (s * μ) / (1 + s) ^ z
/-- The means of the two kinds of trials. -/
def Means : Prop := ∀ t Q m : ℕ, ∑ _n ∈ range m, (Q : ℝ) / t = m * Q / t ∧
  ∑ n ∈ range m, ((Q + n : ℕ) : ℝ) / t = m * (Q + (m - 1) / 2) / t
/-- **The numerical step,** for every q. -/
def Numbers : Prop := ∀ q : ℕ,
  survives (2 ^ 20) (2 ^ 10) 14 q ≤ q / 2 ^ 128 ∧ survives (2 ^ 14) (2 ^ 10) 35 q ≤ q / 2 ^ 128
end Vrf.Hash.Walk
