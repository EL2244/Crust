import Shared.Probability.Basic
import Shared.Quantum.Queries.Degree

/-! # Polynomials in the table of a permutation -/

noncomputable section
namespace TwoWeak
open Equiv Shared.Quantum
variable {V : Type} {d e : ℕ} {f : Perm V → ℝ}

/-- A mixture of tests has values in `[0, 1]`. -/
theorem Shuffle.ex_mem_Icc {α : Type} (μ : Law α) {φ : α → ℝ} (range : ∀ a, φ a ∈ Set.Icc 0 1) : μ.ex φ ∈ Set.Icc 0 1 :=
  ⟨μ.const_le_ex fun a => (range a).1, μ.ex_le_const fun a => (range a).2⟩

/-- Multiplying by fixed permutations does not change the degree. -/
theorem Shuffle.degreeIn_mul_mul (degree : DegreeIn (fun π : Perm V => ⇑π) d f) (u w : Perm V) :
    DegreeIn (fun π : Perm V => ⇑π) d fun π => f (u * π * w) :=
  (degree.comp (table' := fun π : Perm V => ⇑π) (g := fun π => u * π * w) (m := 1) fun x =>
    ⟨{w x}, le_rfl, fun _ _ same => congrArg u (same (w x) (Finset.mem_singleton_self _))⟩).mono (Nat.mul_one d).le

variable [Fintype V] [DecidableEq V]

/-- Substituting polynomials of degree `e` for the indicators of `π x = y` multiplies the degree by `e`. -/
theorem Shuffle.degreeIn_substitute {Ω X : Type} {Y : X → Type} {table : Ω → ∀ x, Y x} {π : Ω → Perm V}
    (degree : DegreeIn (fun π : Perm V => ⇑π) d f) (each : ∀ x y, DegreeIn table e fun ω => if π ω x = y then (1 : ℝ) else 0) :
    DegreeIn table (d * e) fun ω => f (π ω) := by
  refine Submodule.span_induction (p := fun f _ => DegreeIn table (d * e) fun ω => f (π ω)) ?_ (.const 0)
    (fun _ _ _ _ h h' => h.add h') (fun c _ _ h => h.map (c * ·) (mul_add c)) degree.mem_span
  rintro _ ⟨S, π₀, small, rfl⟩
  refine ((DegreeIn.prod (s := S) (d := fun _ => e) fun x _ => each x (π₀ x)).mono
    (by simpa using Nat.mul_le_mul_right e small)).congr fun ω => ?_
  rw [Finset.prod_boole]
  congr

/-- To every function into `[0, 1]` of degree at most `d`, the random permutation `ν` looks uniform to within `δ`. -/
def FoolsDegree (d : ℕ) (δ : ℝ) (ν : Law (Perm V)) : Prop :=
  ∀ f : Perm V → ℝ, DegreeIn (fun π : Perm V => ⇑π) d f → (∀ π, f π ∈ Set.Icc 0 1) → |ν.ex f - (unif (Perm V)).ex f| ≤ δ

theorem FoolsDegree.mono {d d' : ℕ} {δ : ℝ} {ν : Law (Perm V)} (h : FoolsDegree d δ ν) (le : d' ≤ d) : FoolsDegree d' δ ν :=
  fun f degree => h f (degree.mono le)

end TwoWeak
