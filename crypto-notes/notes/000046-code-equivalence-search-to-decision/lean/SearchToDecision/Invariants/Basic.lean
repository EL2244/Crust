import SearchToDecision.Circuits.Threshold
import SearchToDecision.Circuits.Matrices
import SearchToDecision.Analysis.Noise

/-!
# Invariants

An invariant is a real-valued property of a code that a circuit can measure (Section 6.2). This file has the operations that
make new invariants from old ones.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

variable {F ρ ι τ : Type} [Field F] [Fintype F] [Bits F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

/-- An invariant of cost `s` with the marked columns `B`: the mean output of a randomized circuit, which depends only on the code
and is unchanged by the monomial maps that fix `B`. The solver will guess the secret on `B`. -/
structure Machine.Invariant (M : Machine F) (y : Matrix ρ ι F → ℝ) (B : Finset ι) (s : ℝ) : Prop where
  estimates : M.Estimates y s
  rows : RowInvariant y
  marked : Marked y B

namespace Machine.Invariant
variable {M : Machine F} {y z : Matrix ρ ι F → ℝ} {A B : Finset ι} {s t δ : ℝ}

theorem abs_le (hy : M.Invariant y B s) (Y : Matrix ρ ι F) : |y Y| ≤ 1 := hy.estimates.abs_le Y

theorem mono (hy : M.Invariant y B s) (le : s ≤ t) : M.Invariant y B t := ⟨hy.estimates.mono le, hy.rows, hy.marked⟩

theorem mark (hy : M.Invariant y A s) (sub : A ⊆ B) : M.Invariant y B s := ⟨hy.estimates, hy.rows, hy.marked.mono sub⟩

theorem congr (hy : M.Invariant y B s) (same : ∀ Y, z Y = y Y) : M.Invariant z B s := funext same ▸ hy

theorem const {c : ℝ} (hc : |c| ≤ 1) (B : Finset ι) (hs : 0 ≤ s) : M.Invariant (fun _ : Matrix ρ ι F => c) B s :=
  ⟨(Estimates.const hc).mono hs, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## Operations on the values -/

/-- A function of two invariants is an invariant, as soon as a circuit estimates it. -/
theorem map₂ {u : ℝ} (hy : M.Invariant y B s) (hz : M.Invariant z B t) (φ : ℝ → ℝ → ℝ)
    (estimates : M.Estimates (fun Y => φ (y Y) (z Y)) u) : M.Invariant (fun Y => φ (y Y) (z Y)) B u :=
  ⟨estimates, fun S Y hS => congrArg₂ φ (hy.rows S Y hS) (hz.rows S Y hS),
    fun g hg Y => congrArg₂ φ (hy.marked g hg Y) (hz.marked g hg Y)⟩

theorem map (hy : M.Invariant y B s) (φ : ℝ → ℝ) (estimates : M.Estimates (fun Y => φ (y Y)) t) :
    M.Invariant (fun Y => φ (y Y)) B t :=
  hy.map₂ hy (fun a _ => φ a) estimates

theorem ex {Ω : Type*} (μ : Law Ω) {y : Ω → Matrix ρ ι F → ℝ} (hy : ∀ ω, M.Invariant (y ω) B s) :
    M.Invariant (fun Y => μ.ex fun ω => y ω Y) B s :=
  ⟨.ex μ fun ω => (hy ω).estimates, fun S Y hS => μ.ex_congr fun ω => (hy ω).rows S Y hS,
    fun g hg Y => μ.ex_congr fun ω => (hy ω).marked g hg Y⟩

theorem mul (hy : M.Invariant y B s) (hz : M.Invariant z B t) : M.Invariant (fun Y => y Y * z Y) B (s + t + 1) :=
  hy.map₂ hz (· * ·) (hy.estimates.mul hz.estimates)

theorem prod [Fintype τ] {y : τ → Matrix ρ ι F → ℝ} (hy : ∀ i, M.Invariant (y i) B s) :
    M.Invariant (fun Y => ∏ i, y i Y) B (card τ * (s + 1)) :=
  ⟨.prod fun i => (hy i).estimates, fun S Y hS => Finset.prod_congr rfl fun i _ => (hy i).rows S Y hS,
    fun g hg Y => Finset.prod_congr rfl fun i _ => (hy i).marked g hg Y⟩

theorem const_mul (hy : M.Invariant y B s) {c : ℝ} (hc : |c| ≤ 1) : M.Invariant (fun Y => c * y Y) B (s + 1) :=
  hy.map (c * ·) (hy.estimates.const_mul hc)

theorem half_add (hy : M.Invariant y B s) (hz : M.Invariant z B s) : M.Invariant (fun Y => (y Y + z Y) / 2) B s :=
  hy.map₂ hz (fun a b => (a + b) / 2) (hy.estimates.half_add hz.estimates)

theorem half_sub (hy : M.Invariant y B s) (hz : M.Invariant z B s) : M.Invariant (fun Y => (y Y - z Y) / 2) B (s + 1) :=
  hy.map₂ hz (fun a b => (a - b) / 2) (hy.estimates.half_sub hz.estimates)

/-- The mean is wired into the circuit. -/
theorem center (hy : M.Invariant y B s) : M.Invariant (fun Y => (y Y - 𝔼 Z, y Z) / 2) B (s + 1) :=
  hy.half_sub (const (Law.abs_ex_le_const _ hy.abs_le) B hy.estimates.nonneg)

protected theorem threshold (hy : M.Invariant y B s) (hs : 1 ≤ s) (a : ℝ) (pos : 0 < δ) (small : δ ≤ 1) :
    M.Invariant (fun Y => threshold a δ (y Y)) B (1000 / δ ^ 3 * s) :=
  hy.map (threshold a δ) (hy.estimates.threshold hs a pos small)

theorem one_sub_threshold (hy : M.Invariant y B s) (hs : 1 ≤ s) (a : ℝ) (pos : 0 < δ) (small : δ ≤ 1) :
    M.Invariant (fun Y => 1 - threshold a δ (y Y)) B (1000 / δ ^ 3 * s) :=
  hy.map (1 - threshold a δ ·) (hy.estimates.one_sub_threshold hs a pos small)

/-! ## Operations on the argument -/

variable [M.Fits ρ] [M.Fits ι]

omit [DecidableEq ρ] [DecidableEq ι] in
theorem _root_.SearchToDecision.Machine.Estimates.translate (hy : M.Estimates y s) (R : Matrix ρ ι F) :
    M.Estimates (fun Y => y (Y + R)) (s + 1) := by
  classical
  simpa using hy.comp (.affine (1 : Matrix ρ ρ F) (1 : Matrix ι ι F) R)

omit [DecidableEq ρ] [DecidableEq ι] in
theorem _root_.SearchToDecision.Machine.Estimates.mul_right [Fintype τ] [M.Fits τ] (hy : M.Estimates y s)
    (R : Matrix τ ι F) : M.Estimates (fun Y : Matrix ρ τ F => y (Y * R)) (s + 1) := by
  classical
  simpa using hy.comp (.affine (1 : Matrix ρ ρ F) R 0)

protected theorem T (hy : M.Invariant y B s) (m : ℕ) : M.Invariant (T m y) B (s + 1) :=
  ⟨.ex _ fun _ => .ex _ fun _ => hy.estimates.translate _, hy.rows.T m, hy.marked.T m⟩

theorem monomial (hy : M.Invariant y B s) (g : MonomialMap F ι) :
    M.Invariant (fun Y => y (Y * g.matrix)) (B.image g.perm) (s + 1) :=
  ⟨hy.estimates.mul_right _, fun S Y hS => by simp only [Matrix.mul_assoc, hy.rows S _ hS], hy.marked.monomial g⟩

protected theorem sym (hy : M.Invariant y B s) (A : Finset ι) : M.Invariant (sym A y) A (s + 1) :=
  ⟨.ex _ fun _ => hy.estimates.mul_right _, fun S Y hS => Law.ex_congr _ fun g => (hy.monomial g.1).rows S Y hS,
    marked_sym A y⟩

end Machine.Invariant

end SearchToDecision
