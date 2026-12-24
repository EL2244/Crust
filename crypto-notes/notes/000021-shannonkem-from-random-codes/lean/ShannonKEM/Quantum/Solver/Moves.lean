import Shared.Probability.Basic
/-!
# Adding up hybrid steps

One step of size `ϑ` moves a probability `a` by at most `ϑ`, and by only about `2 ϑ √a` if `a` is small. So
it moves both `a` and `√a` by `ϑ`, apart from a term of order `ϑ²`. These second terms are added up under
the square root, where they matter little.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Real
variable {Φ Ω ι : Type} {ϑ a s b e s' b' p q r : ℝ}

/-- How far a step of size `ϑ`, with the second term `b`, can move the probability `a`. -/
def reach (ϑ b a : ℝ) : ℝ := min ϑ (2 * ϑ * √a + b)

/-- On average over `φ`, the probability `p φ` is within reach of `a`, above and below. -/
structure Moves (ϑ e a : ℝ) (μ : Law Φ) (p : Φ → ℝ) : Prop where
  up : μ.ex (fun φ => max (p φ - a) 0) ≤ reach ϑ e a
  down : μ.ex (fun φ => max (a - p φ) 0) ≤ reach ϑ (2 * ϑ ^ 2) a

theorem Moves.nonneg {μ : Law Φ} {p : Φ → ℝ} (h : Moves ϑ e a μ p) : 0 ≤ ϑ :=
  (μ.ex_nonneg _ fun _ => le_max_right ..).trans (h.up.trans (min_le_left ..))

/-- The reach is concave, so the constants of a test may be averaged. -/
theorem Moves.ex [Nonempty Ω] {μ : Law Φ} (ν : Law Ω) {a : Ω → ℝ} {p : Ω → Φ → ℝ}
    (a0 : ∀ ω, 0 ≤ a ω) (h : ∀ ω, Moves ϑ e (a ω) μ (p ω)) :
    Moves ϑ e (ν.ex a) μ fun φ => ν.ex (p · φ) := by
  have ϑ0 := (h (Classical.choice ‹_›)).nonneg
  have concave (b) : ν.ex (fun ω => reach ϑ b (a ω)) ≤ reach ϑ b (ν.ex a) := by
    have root : ν.ex (fun ω => √(a ω)) ≤ √(ν.ex a) := (le_abs_self _).trans <| abs_le_sqrt <| by
      simpa only [sq_sqrt (a0 _)] using ν.ex_sq_le fun ω => √(a ω)
    refine le_min (ν.ex_le_const fun _ => min_le_left ..)
      ((ν.ex_mono fun _ => min_le_right ..).trans ?_)
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
    linarith [mul_le_mul_of_nonneg_left root ϑ0]
  have convex {b} {d : Ω → Φ → ℝ} (h : ∀ ω, μ.ex (fun φ => max (d ω φ) 0) ≤ reach ϑ b (a ω)) :
      μ.ex (fun φ => max (ν.ex (d · φ)) 0) ≤ reach ϑ b (ν.ex a) := by
    refine le_trans ?_ ((ν.ex_mono h).trans (concave b))
    rw [ν.ex_comm]
    exact μ.ex_mono fun φ =>
      max_le (ν.ex_mono fun _ => le_max_left ..) (ν.ex_nonneg _ fun _ => le_max_right ..)
  exact ⟨by simpa only [Law.ex_sub] using convex fun ω => (h ω).up,
    by simpa only [Law.ex_sub] using convex fun ω => (h ω).down⟩

/-- `p` is not far above `q`, and neither is its square root. This is the paper's relation ⪯. -/
structure Below (s b p q : ℝ) : Prop where
  s_nonneg : 0 ≤ s
  b_nonneg : 0 ≤ b
  nonneg : 0 ≤ q
  le : p ≤ q + s
  sqrt_le : √p ≤ √(q + b) + s

theorem Below.refl (h : 0 ≤ p) : Below 0 0 p p := ⟨le_rfl, le_rfl, h, by simp, by simp⟩

theorem Below.trans (h : Below s b p q) (h' : Below s' b' q r) : Below (s + s') (b + b') p r := by
  obtain ⟨s0, b0, q0, le, root⟩ := h
  obtain ⟨s0', b0', r0, le', root'⟩ := h'
  refine ⟨by positivity, by positivity, r0, by linarith, ?_⟩
  suffices √(q + b) ≤ √(r + (b + b')) + s' by linarith
  refine (sqrt_le_left (by positivity)).2 ?_
  linarith [pow_le_pow_left₀ (sqrt_nonneg q) root' 2, sq_sqrt q0, sq_sqrt (add_nonneg r0 b0'),
    sq_sqrt (show 0 ≤ r + (b + b') by positivity),
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show r + b' ≤ r + (b + b') by linarith)) s0']

/-- At the end the second term comes out of the square root. -/
theorem Below.sqrt_le_add {g : ℝ} (h : Below s b p q) (g0 : 0 ≤ g) (hg : b ≤ g ^ 2) :
    √p ≤ √q + (s + g) := by
  have : √(q + b) ≤ √q + g := (sqrt_le_left (by positivity)).2
    (by linarith [sq_sqrt h.nonneg, mul_nonneg (sqrt_nonneg q) g0])
  linarith [h.sqrt_le]

/-- Among several ways `j` to take a step, one does not go far up and one does not go far down. -/
theorem Moves.exists_below {μ : Law ι} {ν : Law Φ} {p : ι × Φ → ℝ} (h : Moves ϑ e a (μ.prod ν) p)
    (e0 : 0 ≤ e) (a0 : 0 ≤ a) (p0 : ∀ x, 0 ≤ p x) :
    (∃ j, Below ϑ e (ν.ex fun φ => p (j, φ)) a) ∧
      ∃ j, Below ϑ (3 * ϑ ^ 2) a (ν.ex fun φ => p (j, φ)) := by
  have ϑ0 := h.nonneg
  have up := le_min_iff.1 ((Law.ex_mono _ fun x => le_max_left (p x - a) 0).trans h.up)
  have down := le_min_iff.1 ((Law.ex_mono _ fun x => le_max_left (a - p x) 0).trans h.down)
  rw [Law.ex_sub, Law.ex_const, Law.ex_prod] at up down
  obtain ⟨i, low⟩ := μ.exists_le_ex fun j => ν.ex fun φ => p (j, φ)
  obtain ⟨j, high⟩ := μ.exists_ex_le fun j => ν.ex fun φ => p (j, φ)
  refine ⟨⟨i, ϑ0, e0, a0, by linarith [up.1], (sqrt_le_left (by positivity)).2 ?_⟩,
    j, ϑ0, by positivity, ν.ex_nonneg _ fun _ => p0 _, by linarith [down.1], ?_⟩
  · linarith [up.2, sq_nonneg ϑ, sq_sqrt (add_nonneg a0 e0),
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show a ≤ a + e by linarith)) ϑ0]
  · exact sub_le_iff_le_add.1
      ((le_abs_self _).trans (abs_le_sqrt (by linarith [down.2, sq_sqrt a0])))

/-- **The hybrid argument**, in a greedy order. A step has size `ϑ m` if `m` steps are left after it. -/
theorem below_of_steps [Fintype ι] [DecidableEq ι] {value : Finset ι → ℝ} {ϑ e b : ℕ → ℝ}
    (nonneg : 0 ≤ value univ)
    (step : ∀ T m, T.card + (m + 1) = Fintype.card ι →
      (∃ j ∉ T, Below (ϑ m) (e m) (value (insert j T)) (value T)) ∧
      ∃ j ∉ T, Below (ϑ m) (b m) (value T) (value (insert j T))) :
    let total (f : ℕ → ℝ) := ∑ m ∈ range (Fintype.card ι), f m
    Below (total ϑ) (total e) (value univ) (value ∅) ∧
      Below (total ϑ) (total b) (value ∅) (value univ) := by
  suffices ∀ n T, T.card + n = Fintype.card ι →
      Below (∑ m ∈ range n, ϑ m) (∑ m ∈ range n, e m) (value univ) (value T) ∧
      Below (∑ m ∈ range n, ϑ m) (∑ m ∈ range n, b m) (value T) (value univ) from
    this (Fintype.card ι) ∅ (by simp)
  intro n
  induction n with
  | zero =>
    intro T h
    obtain rfl := T.eq_univ_of_card h
    simpa using Below.refl nonneg
  | succ n ih =>
    intro T h
    obtain ⟨⟨i, hi, up⟩, j, hj, down⟩ := step T n h
    have next {j : ι} (hj : j ∉ T) := ih (insert j T) (by rw [card_insert_of_notMem hj]; omega)
    simp only [sum_range_succ]
    exact ⟨(next hi).1.trans up, by rw [add_comm _ (ϑ n), add_comm _ (b n)]; exact down.trans (next hj).2⟩

end ShannonKEM.KEM.Solver
