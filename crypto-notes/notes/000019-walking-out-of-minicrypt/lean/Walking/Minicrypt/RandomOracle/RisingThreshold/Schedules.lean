/-! Schedules: the sequences of rational numbers from which Eve's thresholds are made, and the inequalities that they
must satisfy. -/
namespace HeavyQueries.Scheduling

structure Numbers where
  ε : Nat → Rat
  c : Nat → Rat
  d : Nat → Rat
  lam : Nat → Rat

def Numbers.W (s : Numbers) (j : Nat) : Rat := s.lam j + 2 * s.c j + 2 * s.d j
def Numbers.V (s : Numbers) (N : Nat) : Rat := 2 * s.c N + 2 * s.d N

/-- s is a schedule of length N for μ. -/
structure Schedule (μ : Rat) (N : Nat) (s : Numbers) : Prop where
  range : ∀ j, j ≤ N → 0 < s.ε j ∧ s.ε j < 1 / 2 ∧ 0 ≤ s.c j ∧ 0 ≤ s.d j ∧ 0 ≤ s.lam j
  mono : ∀ j, j < N → s.c j ≤ s.c (j + 1) ∧ s.d j ≤ s.d (j + 1)
  last : 1 ≤ s.lam N
  guess : ∀ j, j ≤ N → 2 * s.ε j ≤ s.lam j
  time : ∀ j, j ≤ N → s.ε j * (1 + s.V N - s.W j) ≤ s.c j * (1 - 2 * s.ε j)
  query : ∀ j, j < N → s.W (j + 1) - s.W j ≤ s.d (j + 1) * s.ε j / μ

end HeavyQueries.Scheduling
