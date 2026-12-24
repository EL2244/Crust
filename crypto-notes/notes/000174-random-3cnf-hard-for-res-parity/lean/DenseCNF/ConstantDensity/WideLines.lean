import DenseCNF.Spaces
import Shared.Algebra.MvPolynomial.Cube
import Shared.Algebra.MvPolynomial.Dimension
import Shared.ProofSystems.ParityResolution
/-!
# A polynomial that vanishes wherever a wide line is false

A line is false on an affine subspace, or nowhere. If this set has small codimension, then its indicator function has
low degree. If it has large codimension, then it takes few linear conditions to make a polynomial vanish on it.
-/
noncomputable section
namespace DenseCNF.Sparse
open ProofSystems Finset

/-- A multilinear polynomial modulo 2, as a function on the cube. -/
abbrev Poly (V : Type) := (V → Bool) → 𝔽₂

/-- The polynomials of degree at most `d`. -/
abbrev polys (V : Type) (d : ℕ) : Space (Poly V) := lowDegreeIn cubePoint d

variable {V : Type} {n : ℕ}

open Classical in
/-- The indicator function of the set on which `C` is false. -/
def falsity (C : LinearClause V) : Poly V := fun x => if C.Holds x then 0 else 1

/-- The restriction of a polynomial to the set on which `C` is false. -/
def restrictTo (C : LinearClause V) : Poly V →ₗ[𝔽₂] {x // ¬C.Holds x} → 𝔽₂ := LinearMap.funLeft 𝔽₂ 𝔽₂ Subtype.val

/-- The polynomials that vanish wherever `C` is false. -/
def vanishing (C : LinearClause V) : Space (Poly V) := LinearMap.ker (restrictTo C)

theorem mem_vanishing {C : LinearClause V} {f : Poly V} : f ∈ vanishing C ↔ ∀ x, ¬C.Holds x → f x = 0 :=
  funext_iff.trans Subtype.forall

/-- The number of independent linear equations that hold wherever `C` is false. A line that is never false has
codimension `n + 1`, so it counts as wide. -/
def codim (C : LinearClause V) : ℕ := dim (polys V 1 ⊓ vanishing C)

/-! ## Narrow lines -/

theorem degree_equation (vs : List V) (b : Bool) :
    HasCubeDegreeLE (fun x => if parity x vs = b then 1 else 0 : Poly V) 1 := by
  induction vs with
  | nil => exact HasDegreeLEIn.const (if false = b then 1 else 0)
  | cons v vs ih =>
    have add : ∀ u p b : Bool,
        ((if u then 1 else 0) + if p = b then 1 else 0 : 𝔽₂) = if (u ^^ p) = b then 1 else 0 := by decide
    exact (HasDegreeLEIn.add (hasCubeDegreeLE_bit v) ih).congr fun x => add (x v) (parity x vs) b

/-- The degree of a line is at most its codimension. -/
theorem degree_le_codim (C : LinearClause (Fin n)) : HasCubeDegreeLE (falsity C) (codim C) := by
  obtain ⟨g, -, spans⟩ := (polys (Fin n) 1 ⊓ vanishing C).exists_linearIndependent_span_eq (d := codim C) rfl
  have mem (i) : g i ∈ polys (Fin n) 1 ⊓ vanishing C := spans ▸ Submodule.subset_span ⟨i, rfl⟩
  have degree : HasCubeDegreeLE (fun x => ∏ i, (1 - g i x)) (∑ _i : Fin (codim C), 1) :=
    HasDegreeLEIn.prod fun i _ => (HasDegreeLEIn.const 1).sub (mem i).1
  refine (HasDegreeLEIn.mono degree (by simp)).congr fun x => ?_
  by_cases holds : C.Holds x
  · -- An equation of `C` holds at `x`. Its indicator is a combination of the `g i`, so one of them is 1 at `x`.
    have ⟨i, hi⟩ : ∃ i, g i x ≠ 0 := by
      by_contra! zero
      obtain ⟨e, he, hx⟩ := holds
      have all : polys (Fin n) 1 ⊓ vanishing C ≤ LinearMap.ker (LinearMap.proj x) :=
        spans ▸ Submodule.span_le.2 (Set.range_subset_iff.2 zero)
      simpa [hx] using all ⟨degree_equation e.1 e.2, mem_vanishing.2 fun y hy => ite_eq_right fun h => hy ⟨e, he, h⟩⟩
    rw [falsity, ite_eq_left holds]
    exact prod_eq_zero (mem_univ i) ((by decide : ∀ a : 𝔽₂, a ≠ 0 → 1 - a = 0) _ hi)
  · simp [falsity, holds, fun i => mem_vanishing.1 (mem i).2 x holds]

/-! ## Wide lines -/

/-- A polynomial of degree `d` in `k` quantities has at most `(k + d).choose d` coefficients. -/
theorem dim_lowDegreeIn_le {Ω : Type} [Finite Ω] {k : ℕ} (w : Ω → Fin k → 𝔽₂) (d : ℕ) :
    dim (lowDegreeIn w d) ≤ (k + d).choose d := by
  let values : MvPolynomial (Fin k) 𝔽₂ →ₗ[𝔽₂] Ω → 𝔽₂ := LinearMap.pi fun x => (MvPolynomial.aeval (w x)).toLinearMap
  calc dim (lowDegreeIn w d) ≤ dim ((MvPolynomial.restrictTotalDegree (Fin k) 𝔽₂ d).map values) :=
        dim_mono fun f ⟨p, hp, hf⟩ => ⟨p, (MvPolynomial.mem_restrictTotalDegree ..).2 hp, (funext hf).symm⟩
    _ ≤ _ := (Submodule.finrank_map_le _ _).trans_eq <| by
        rw [MvPolynomial.finrank_restrictTotalDegree, Fintype.card_fin]

/-- To vanish where a wide line is false, a polynomial of degree `d` must meet only `(n - r + d).choose d`
conditions. -/
theorem conditions_le {C : LinearClause (Fin n)} {r : ℕ} (wide : r < codim C) (d : ℕ) :
    dimOver (polys (Fin n) d) (vanishing C) ≤ (n - r + d).choose d := by
  have few : dimOver (polys (Fin n) 1) (vanishing C) ≤ n - r := by
    have affine : dim (polys (Fin n) 1) = 1 + n := finrank_lowDegreeIn_cubePoint.trans (by simp [sum_range_succ])
    have : _ + codim C = _ := dimOver_add_dim_inf (polys (Fin n) 1) (vanishing C)
    omega
  -- Where `C` is false, every variable is a linear combination of at most `n - r` coordinates `w i`.
  obtain ⟨w, -, spans⟩ := Submodule.exists_linearIndependent_span_eq _ (dim_map (restrictTo C) (polys (Fin n) 1))
  have linear : (polys (Fin n) 1).map (restrictTo C) ≤ lowDegreeIn (fun x i => w i x) 1 :=
    spans ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i => HasDegreeLEIn.coord (v := fun x i => w i x) i)
  have rewritten : (polys (Fin n) d).map (restrictTo C) ≤ lowDegreeIn (fun x i => w i x) d := by
    rintro _ ⟨f, hf, rfl⟩
    exact HasDegreeLEIn.comp_affine (g := Subtype.val) hf fun v => linear ⟨_, hasCubeDegreeLE_bit v, rfl⟩
  rw [vanishing, ← dim_map]
  exact ((dim_mono rewritten).trans (dim_lowDegreeIn_le _ d)).trans
    (Nat.choose_le_choose d (Nat.add_le_add_right few d))

/-- Any large enough space of polynomials of degree `d` has a nonzero member that vanishes wherever a wide line is
false. -/
theorem exists_multiplier {r d : ℕ} (lines : List (LinearClause (Fin n))) {N : Space (Poly (Fin n))}
    (low : N ≤ polys (Fin n) d) (large : lines.length * (n - r + d).choose d < dim N) :
    ∃ f ∈ N, f ≠ 0 ∧ ∀ C ∈ lines, r < codim C → f ∈ vanishing C := by
  induction lines generalizing N with
  | nil => simpa using Submodule.exists_mem_ne_zero_of_ne_bot (mt dim_eq_zero.2 (Nat.ne_zero_of_lt large))
  | cons C lines ih =>
    rw [List.length_cons, Nat.succ_mul] at large
    by_cases wide : r < codim C
    · have := (dimOver_mono low le_rfl).trans (conditions_le wide d)
      have := dimOver_add_dim_inf N (vanishing C)
      obtain ⟨f, hf, nonzero, rest⟩ := ih (N := N ⊓ vanishing C) (inf_le_of_left_le low) (by omega)
      exact ⟨f, hf.1, nonzero, List.forall_mem_cons.2 ⟨fun _ => hf.2, rest⟩⟩
    · obtain ⟨f, hf, nonzero, rest⟩ := ih low (by omega)
      exact ⟨f, hf, nonzero, List.forall_mem_cons.2 ⟨fun h => absurd h wide, rest⟩⟩

end DenseCNF.Sparse
