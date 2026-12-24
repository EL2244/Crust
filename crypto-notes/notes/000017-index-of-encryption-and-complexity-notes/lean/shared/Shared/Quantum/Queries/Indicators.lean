import Shared.Quantum.Queries.Degree
import Shared.Algebra.MvPolynomial.Functions

/-! # A function of low degree is a polynomial

Its variables are the indicators of the events "the entry at `x` is `y`", or for a table of bits, the bits themselves. -/

noncomputable section
namespace Shared.Quantum
open Finset
variable {Ω X σ R : Type} {Y : X → Type} [CommRing R] {table : Ω → ∀ x, Y x} {d : ℕ}

/-- It is enough that each indicator is affine in the quantities `v`. -/
theorem DegreeIn.hasDegreeLEIn [Finite Ω] [∀ x, DecidableEq (Y x)] {f : Ω → R} (h : DegreeIn table d f) {v : Ω → σ → R}
    (affine : ∀ x y, HasDegreeLEIn v (fun ω => if table ω x = y then 1 else 0) 1) : HasDegreeLEIn v f d := by
  refine (Submodule.span_le (p := lowDegreeIn v d)).2 ?_ h.mem_span
  rintro _ ⟨S, ω₀, hS, rfl⟩
  refine ((HasDegreeLEIn.prod (I := S) fun x _ => affine x (table ω₀ x)).mono (e := d) (by simpa using hS)).congr fun ω => ?_
  by_cases all : ∀ x ∈ S, table ω x = table ω₀ x
  · exact (prod_eq_one fun x hx => ite_eq_left (all x hx)).trans (ite_eq_left all).symm
  · rw [ite_eq_right all]
    obtain ⟨x, hx, ne⟩ := not_forall₂.1 all
    exact prod_eq_zero hx (ite_eq_right ne)

theorem DegreeIn.hasDegreeLEIn_indicators [Finite Ω] [∀ x, DecidableEq (Y x)] {f : Ω → R} (h : DegreeIn table d f) :
    HasDegreeLEIn (fun ω (p : Σ x, Y x) => if table ω p.1 = p.2 then 1 else 0) f d :=
  h.hasDegreeLEIn fun x y =>
    HasDegreeLEIn.coord (v := fun ω (p : Σ x, Y x) => if table ω p.1 = p.2 then (1 : R) else 0) ⟨x, y⟩

theorem DegreeIn.hasCubeDegreeLE [Finite X] {f : (X → Bool) → R} (h : DegreeIn (fun x : X → Bool => x) d f) :
    HasCubeDegreeLE f d := h.hasDegreeLEIn fun i b => by
  cases b
  · exact ((HasDegreeLEIn.const 1).sub (HasDegreeLEIn.coord i)).congr fun x => by cases e : x i <;> simp [cubePoint, e]
  · exact HasDegreeLEIn.coord (v := cubePoint) i

end Shared.Quantum
